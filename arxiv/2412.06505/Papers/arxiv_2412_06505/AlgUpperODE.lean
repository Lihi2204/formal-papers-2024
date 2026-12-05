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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Algebraic-Acceleration Upper-Bound ODE Profile (`arXiv:2412.06505v1`, §3.1.1 & Appendix A.1)

This module formalizes the admissible parameter regime, the initial profile `v₀`, the negative
log-profile `φ₀`, the right-tail inverse `v₀⁻¹`, the characteristic ODE solution `w(t, x)`, and the
spatial level-set asymptotics and separation estimates in Section 3.1.1 and Appendix A.1 of Emeric
Bouin, Jérôme Coville, and Xi Zhang, *Acceleration or finite speed propagation in
integro-differential equations with logarithmic Allee effect* (`arXiv:2412.06505v1`).

## Main declarations

- `Papers.«arxiv-2412.06505».AlgUpper.IsAlgUpperAdmissible`: admissible parameter regime (`0 < α`,
  `0 < β < 1 / (α + 1)`, `0 < r ≤ ρ`, `0 < p`, `1 ≤ L`, `p ≤ β * (1 - β) * L ^ β`).
- `Papers.«arxiv-2412.06505».AlgUpper.cL`, `Papers.«arxiv-2412.06505».AlgUpper.v0`,
  `Papers.«arxiv-2412.06505».AlgUpper.phi0`, `Papers.«arxiv-2412.06505».AlgUpper.v0Inv`:
  normalization constant,
  initial profile, negative log-profile, and right-tail inverse from `(0, 1]` onto `[L, ∞)`.
- `Papers.«arxiv-2412.06505».AlgUpper.v0Inv_lower`,
  `Papers.«arxiv-2412.06505».AlgUpper.exists_v0Inv_bounds`,
  `Papers.«arxiv-2412.06505».AlgUpper.exists_v0Inv_gt_unexponentiated`,
  `Papers.«arxiv-2412.06505».AlgUpper.not_aiv0_unexponentiated`,
  `Papers.«arxiv-2412.06505».AlgUpper.v0'_comp_v0Inv_lower`,
  `Papers.«arxiv-2412.06505».AlgUpper.exists_v0'_comp_v0Inv_lower`: inverse and
  derivative-composition
  estimates for `v0`.
- `Papers.«arxiv-2412.06505».AlgUpper.tStar`, `Papers.«arxiv-2412.06505».AlgUpper.w`,
  `Papers.«arxiv-2412.06505».AlgUpper.xLevel`, `Papers.«arxiv-2412.06505».AlgUpper.w_xLevel_eq`,
  `Papers.«arxiv-2412.06505».AlgUpper.w_inner_pos`,
  `Papers.«arxiv-2412.06505».AlgUpper.one_sub_log_w_eq`,
  `Papers.«arxiv-2412.06505».AlgUpper.one_sub_log_w_pos`,
  `Papers.«arxiv-2412.06505».AlgUpper.xLevel_asymptotic`,
  `Papers.«arxiv-2412.06505».AlgUpper.strictAntiOn_xLevel`,
  `Papers.«arxiv-2412.06505».AlgUpper.xLevel_sub_lower`:
  ODE profile, level-set position, `t ^ (1 / (β * (α + 1)))` growth, and level separation.

## Source correspondence

- Section 3.1.1 (`lines 710–736`): `cL`, `v0` (`\label{v0x}`), `w`, `phi0`.
- Lemma 3.1 (`\label{apub2l}`, `lines 737–760`; proof in Appendix A.1, `lines 2949–2994`):
  `one_sub_log_v0_le_rpow` (`\eqref{1lv0}`), `hasDerivAt_v0` (`\label{av0'}`),
  `v0Inv_lower`, `exists_v0Inv_bounds`, `exists_v0Inv_gt_unexponentiated`,
  `not_aiv0_unexponentiated` (`\label{aiv0}`);
  `v0'_comp_v0Inv_lower`, `exists_v0'_comp_v0Inv_lower` (`\label{alubvv}`);
  `tStar`, `xLevel`, `w_xLevel_eq`, `xLevel_asymptotic` (`\label{Xte}`),
  `xLevel_sub_lower` (`\label{apdx}`).
- Lemma 3.2 well-definedness (`\label{lewxx}`, `line 3000`):
  `w_inner_pos`, `one_sub_log_w_eq`, `one_sub_log_w_pos`.

## Formalization notes

1. **Missing exponent `1 / β` on the upper bound in Lemma 3.1(i), eq. (11) (`\label{aiv0}`,
   `arXiv:2412.06505v1`, lines 741 and 2964)**: The compiled text writes
   `v_0^{-1}(y) ≤ ln (C_L / y) + (p / β + γ) ln ln (e^{L^β} / y)` without the outer `^{1 / β}`
   power. Since `v_0^{-1}(v_0(x)) = x` while the unexponentiated right-hand side grows as `O(x^β)`
   with `0 < β < 1`, the literal inequality fails as `y → 0⁺` for every `γ > 0`; see
   `exists_v0Inv_gt_unexponentiated` and `not_aiv0_unexponentiated` (`β = 1 / 2`, `p = 1`,
   `L = 10`). Raising the right-hand side to `1 / β` gives the sharp bound (`exists_v0Inv_bounds`).
2. **Cutoff threshold on `L` for `-φ_0'' ≥ 0` and log-convexity in Lemma 3.2 (`\label{lewxx}`,
   `arXiv:2412.06505v1`, lines 718, 3041, and 3055)**: Line 718 states
   `L ≥ max((p / β)^{1 / β}, 1, a)`, whereas lines 3041 and 3055 require
   `0 ≤ -φ_0''(x) = β(1 - β)x^{β - 2} - p x^{-2}` on `(L, ∞)`. At `L = (p / β)^{1 / β}` with
   `0 < α < 1`, `∂²_x (log w)(t^⋆, x_1(t^⋆))` can be negative when `p` is large; accordingly,
   `IsAlgUpperAdmissible` requires the sufficient cutoff `p ≤ β * (1 - β) * L ^ β`.
-/

@[expose] public section

namespace Papers.arxiv_2412_06505.AlgUpper

/-! ### Parameter Regime -/

/-- Admissible parameter regime `(α, β, r, ρ, p, L)` for the algebraic-acceleration upper-bound ODE
profile: `0 < α`, `0 < β < 1 / (α + 1)`, `0 < r ≤ ρ`, `0 < p`, `1 ≤ L`, and
`p ≤ β * (1 - β) * L ^ β` so that `-φ₀''(x) ≥ 0` on `(L, ∞)`. -/
def IsAlgUpperAdmissible (α β r ρ p L : ℝ) : Prop :=
  0 < α ∧ 0 < β ∧ β < 1 / (α + 1) ∧ 0 < r ∧ r ≤ ρ ∧ 0 < p ∧ 1 ≤ L ∧ p ≤ β * (1 - β) * L ^ β

theorem isAlgUpperAdmissible_def (α β r ρ p L : ℝ) :
    IsAlgUpperAdmissible α β r ρ p L ↔
      0 < α ∧ 0 < β ∧ β < 1 / (α + 1) ∧ 0 < r ∧ r ≤ ρ ∧ 0 < p ∧ 1 ≤ L ∧
        p ≤ β * (1 - β) * L ^ β :=
  Iff.rfl

@[simp, grind =]
theorem isAlgUpperAdmissible_iff (α β r ρ p L : ℝ) :
    IsAlgUpperAdmissible α β r ρ p L ↔
      0 < α ∧ 0 < β ∧ β < 1 / (α + 1) ∧ 0 < r ∧ r ≤ ρ ∧ 0 < p ∧ 1 ≤ L ∧
        p ≤ β * (1 - β) * L ^ β :=
  Iff.rfl

namespace IsAlgUpperAdmissible
variable {α β r ρ p L : ℝ}
theorem alpha_pos (h : IsAlgUpperAdmissible α β r ρ p L) : 0 < α := h.1
theorem beta_pos (h : IsAlgUpperAdmissible α β r ρ p L) : 0 < β := h.2.1
theorem beta_lt (h : IsAlgUpperAdmissible α β r ρ p L) : β < 1 / (α + 1) := h.2.2.1
theorem r_pos (h : IsAlgUpperAdmissible α β r ρ p L) : 0 < r := h.2.2.2.1
theorem r_le_rho (h : IsAlgUpperAdmissible α β r ρ p L) : r ≤ ρ := h.2.2.2.2.1
theorem p_pos (h : IsAlgUpperAdmissible α β r ρ p L) : 0 < p := h.2.2.2.2.2.1
theorem one_le_L (h : IsAlgUpperAdmissible α β r ρ p L) : 1 ≤ L := h.2.2.2.2.2.2.1
theorem p_le_beta_one_sub_beta_L (h : IsAlgUpperAdmissible α β r ρ p L) :
    p ≤ β * (1 - β) * L ^ β := h.2.2.2.2.2.2.2
theorem rho_pos (h : IsAlgUpperAdmissible α β r ρ p L) : 0 < ρ :=
  lt_of_lt_of_le h.r_pos h.r_le_rho
theorem L_pos (h : IsAlgUpperAdmissible α β r ρ p L) : 0 < L :=
  lt_of_lt_of_le zero_lt_one h.one_le_L
theorem beta_mul_add_one_lt_one (h : IsAlgUpperAdmissible α β r ρ p L) : β * (α + 1) < 1 :=
  (lt_div_iff₀ (by linarith [h.alpha_pos])).mp h.beta_lt
theorem beta_lt_one (h : IsAlgUpperAdmissible α β r ρ p L) : β < 1 := by
  have := mul_lt_mul_of_pos_left (show 1 < α + 1 by linarith [h.alpha_pos]) h.beta_pos
  linarith [h.beta_mul_add_one_lt_one]
theorem one_sub_beta_pos (h : IsAlgUpperAdmissible α β r ρ p L) : 0 < 1 - β :=
  sub_pos.mpr h.beta_lt_one
theorem p_lt_beta_L (h : IsAlgUpperAdmissible α β r ρ p L) : p < β * L ^ β := by
  have hLβ := Real.rpow_pos_of_pos h.L_pos β
  have : β * (1 - β) < β * 1 := mul_lt_mul_of_pos_left (by linarith [h.beta_pos]) h.beta_pos
  exact lt_of_le_of_lt h.p_le_beta_one_sub_beta_L (by nlinarith)
theorem p_le_beta_L (h : IsAlgUpperAdmissible α β r ρ p L) : p ≤ β * L ^ β :=
  le_of_lt h.p_lt_beta_L

/-- Equivalence of the polynomial-cutoff condition with `(p / (β * (1 - β))) ^ (1 / β) ≤ L`. -/
theorem rpow_threshold_le_L (h : IsAlgUpperAdmissible α β r ρ p L) :
    (p / (β * (1 - β))) ^ (1 / β) ≤ L := by
  have hden := mul_pos h.beta_pos h.one_sub_beta_pos
  have hdiv : p / (β * (1 - β)) ≤ L ^ β := (div_le_iff₀ hden).mpr (by
    simpa [mul_comm, mul_left_comm, mul_assoc] using h.p_le_beta_one_sub_beta_L)
  calc (p / (β * (1 - β))) ^ (1 / β)
      ≤ (L ^ β) ^ (1 / β) := Real.rpow_le_rpow (le_of_lt (div_pos h.p_pos hden)) hdiv
          (le_of_lt (one_div_pos.mpr h.beta_pos))
    _ = L := by
      rw [← Real.rpow_mul (le_of_lt h.L_pos), mul_one_div_cancel (ne_of_gt h.beta_pos),
        Real.rpow_one]
end IsAlgUpperAdmissible

/-- For any `(α, β, r, ρ, p)` with `0 < α`, `0 < β < 1 / (α + 1)`, `0 < r ≤ ρ`, `0 < p` and any
cutoff `a`, there exists `L ≥ a` satisfying `IsAlgUpperAdmissible α β r ρ p L`. -/
theorem exists_isAlgUpperAdmissible {α β r ρ p : ℝ} (hα : 0 < α) (hβ₀ : 0 < β)
    (hβ : β < 1 / (α + 1)) (hr : 0 < r) (hrρ : r ≤ ρ) (hp : 0 < p) (a : ℝ) :
    ∃ L ≥ a, IsAlgUpperAdmissible α β r ρ p L := by
  have hβ₁ : β < 1 := by
    have := (lt_div_iff₀ (by linarith)).mp hβ
    linarith [mul_lt_mul_of_pos_left (show 1 < α + 1 by linarith) hβ₀]
  have hden := mul_pos hβ₀ (sub_pos.mpr hβ₁)
  let L₀ : ℝ := (p / (β * (1 - β))) ^ (1 / β)
  refine ⟨max (max 1 a) L₀, le_trans (le_max_right 1 a) (le_max_left _ _),
    hα, hβ₀, hβ, hr, hrρ, hp, le_trans (le_max_left 1 a) (le_max_left _ _), ?_⟩
  have hdiv_pos := div_pos hp hden
  have hrpow : p / (β * (1 - β)) ≤ (max (max 1 a) L₀) ^ β := by
    calc p / (β * (1 - β)) = L₀ ^ β := by
          dsimp [L₀]; rw [← Real.rpow_mul (le_of_lt hdiv_pos),
            one_div_mul_cancel (ne_of_gt hβ₀), Real.rpow_one]
      _ ≤ (max (max 1 a) L₀) ^ β := Real.rpow_le_rpow
          (le_of_lt (Real.rpow_pos_of_pos hdiv_pos _)) (le_max_right _ _) (le_of_lt hβ₀)
  linarith [(div_le_iff₀ hden).mp hrpow]

/-- Concrete non-degenerate parameter witness in the admissible algebraic-acceleration regime. -/
theorem isAlgUpperAdmissible_example : IsAlgUpperAdmissible (1 / 2) (1 / 2) 1 1 1 25 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_⟩
  have h25 : (25 : ℝ) ^ (1 / 2 : ℝ) = 5 := by
    rw [show (25 : ℝ) = (5 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [h25]; norm_num

/-! ### Initial Profile `v0`, Negative Log-Profile `phi0`, and Inverse `v0Inv` -/

/-- Normalization constant `C_L = L ^ (-p) * exp (L ^ β)` ensuring `v0 β p L L = 1`. -/
noncomputable def cL (β p L : ℝ) : ℝ := L ^ (-p) * Real.exp (L ^ β)
theorem cL_def (β p L : ℝ) : cL β p L = L ^ (-p) * Real.exp (L ^ β) := rfl

/-- Positivity of the normalization constant `cL β p L` for `0 < L`. -/
theorem cL_pos {β p L : ℝ} (hL : 0 < L) : 0 < cL β p L :=
  mul_pos (Real.rpow_pos_of_pos hL (-p)) (Real.exp_pos _)

/-- Logarithm identity `log (cL β p L) = L ^ β - p * log L` for `0 < L`. -/
theorem log_cL {β p L : ℝ} (hL : 0 < L) : Real.log (cL β p L) = L ^ β - p * Real.log L := by
  rw [cL_def, Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hL (-p)))
    (ne_of_gt (Real.exp_pos _)), Real.log_rpow hL, Real.log_exp]; ring

/-- Initial profile `v₀(x)` equal to `1` for `x < L` and `cL β p L * x ^ p * exp (-x ^ β)` for
`x ≥ L`. -/
noncomputable def v0 (β p L x : ℝ) : ℝ :=
  if x < L then 1 else cL β p L * x ^ p * Real.exp (-x ^ β)

theorem v0_def (β p L x : ℝ) :
    v0 β p L x = if x < L then 1 else cL β p L * x ^ p * Real.exp (-x ^ β) := rfl
@[simp, grind =] theorem v0_of_lt {β p L x : ℝ} (hx : x < L) : v0 β p L x = 1 := by simp [v0, hx]
theorem v0_of_ge {β p L x : ℝ} (hx : L ≤ x) :
    v0 β p L x = cL β p L * x ^ p * Real.exp (-x ^ β) := by simp [v0, not_lt.mpr hx]

/-- Exponential representation of `v0 β p L x` for `0 < L ≤ x`. -/
theorem v0_eq_exp_of_ge {β p L x : ℝ} (hL : 0 < L) (hx : L ≤ x) :
    v0 β p L x = Real.exp (L ^ β - p * Real.log L + p * Real.log x - x ^ β) := by
  rw [v0_of_ge hx, cL_def, Real.rpow_def_of_pos hL, Real.rpow_def_of_pos (lt_of_lt_of_le hL hx),
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

@[simp, grind =] theorem v0_self {β p L : ℝ} (hL : 0 < L) : v0 β p L L = 1 := by
  rw [v0_eq_exp_of_ge hL le_rfl]; ring_nf; exact Real.exp_zero

theorem v0_eq_one_of_le {β p L x : ℝ} (hL : 0 < L) (hx : x ≤ L) : v0 β p L x = 1 := by
  rcases lt_or_eq_of_le hx with hlt | rfl; exacts [v0_of_lt hlt, v0_self hL]

/-- Strict positivity of `v0 β p L x` for `0 < L` and all `x : ℝ`. -/
theorem v0_pos {β p L : ℝ} (hL : 0 < L) (x : ℝ) : 0 < v0 β p L x := by
  by_cases hx : x < L
  · rw [v0_of_lt hx]; exact zero_lt_one
  · rw [v0_eq_exp_of_ge hL (not_lt.mp hx)]; exact Real.exp_pos _

/-- Continuity of `v0 β p L` across `ℝ` when `0 < L`. -/
theorem continuous_v0 {β p L : ℝ} (hL : 0 < L) : Continuous (v0 β p L) := by
  have hcont_rhs : ∀ x ≥ L, ContinuousAt (fun z ↦ cL β p L * z ^ p * Real.exp (-z ^ β)) x := by
    intro x hx; have hxpos : 0 < x := lt_of_lt_of_le hL hx
    exact (continuousAt_const.mul (Real.continuousAt_rpow_const x p (Or.inl (ne_of_gt hxpos)))).mul
      (ContinuousAt.rexp (ContinuousAt.neg
        (Real.continuousAt_rpow_const x β (Or.inl (ne_of_gt hxpos)))))
  rw [continuous_iff_continuousAt]; intro x
  rcases lt_trichotomy x L with hlt | h_eq_L | hgt
  · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [gt_mem_nhds hlt] with z hz using (v0_of_lt hz).symm
  · subst h_eq_L; refine continuousAt_iff_continuous_left_right.mpr ⟨?_, ?_⟩
    · exact continuousWithinAt_const.congr (fun z hz ↦ v0_eq_one_of_le hL hz) (v0_self hL)
    · exact (hcont_rhs x le_rfl).continuousWithinAt.congr (fun z hz ↦ v0_of_ge hz) (v0_of_ge le_rfl)
  · refine (hcont_rhs x (le_of_lt hgt)).congr ?_
    filter_upwards [lt_mem_nhds hgt] with z hz using (v0_of_ge (le_of_lt hz)).symm

/-- Negative log-profile `φ₀(x) = -log (v₀(x))`. -/
noncomputable def phi0 (β p L x : ℝ) : ℝ := -Real.log (v0 β p L x)
theorem phi0_def (β p L x : ℝ) : phi0 β p L x = -Real.log (v0 β p L x) := rfl
theorem phi0_of_ge {β p L x : ℝ} (hL : 0 < L) (hx : L ≤ x) :
    phi0 β p L x = x ^ β - p * Real.log x - Real.log (cL β p L) := by
  rw [phi0_def, v0_eq_exp_of_ge hL hx, Real.log_exp, log_cL hL]; ring
theorem one_add_phi0_eq (β p L x : ℝ) : 1 + phi0 β p L x = 1 - Real.log (v0 β p L x) := by
  rw [phi0_def]; ring

/-- First derivative `φ₀'(x) = β * x ^ (β - 1) - p * x ^ (-1)` for `0 < L < x`. -/
theorem hasDerivAt_phi0 {β p L x : ℝ} (hL : 0 < L) (hx : L < x) :
    HasDerivAt (phi0 β p L) (β * x ^ (β - 1) - p * x ^ (-1 : ℝ)) x := by
  have hxpos := lt_trans hL hx
  have hd := ((Real.hasDerivAt_rpow_const (p := β) (Or.inl (ne_of_gt hxpos))).sub
    ((Real.hasDerivAt_log (ne_of_gt hxpos)).const_mul p)).sub_const (Real.log (cL β p L))
  rw [Real.rpow_neg_one]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with z hz using phi0_of_ge hL (le_of_lt hz)

theorem deriv_phi0_eq {β p L x : ℝ} (hL : 0 < L) (hx : L < x) :
    deriv (phi0 β p L) x = β * x ^ (β - 1) - p * x ^ (-1 : ℝ) := (hasDerivAt_phi0 hL hx).deriv

/-- Second derivative `φ₀''(x) = -β * (1 - β) * x ^ (β - 2) + p * x ^ (-2)` for `0 < L < x`. -/
theorem hasDerivAt_deriv_phi0 {β p L x : ℝ} (hL : 0 < L) (hx : L < x) :
    HasDerivAt (deriv (phi0 β p L)) (-β * (1 - β) * x ^ (β - 2) + p * x ^ (-2 : ℝ)) x := by
  have hxpos := lt_trans hL hx
  have hd := ((Real.hasDerivAt_rpow_const (p := β - 1) (Or.inl (ne_of_gt hxpos))).const_mul β).sub
    ((Real.hasDerivAt_rpow_const (p := (-1 : ℝ)) (Or.inl (ne_of_gt hxpos))).const_mul p)
  rw [show β * ((β - 1) * x ^ (β - 1 - 1)) - p * ((-1 : ℝ) * x ^ ((-1 : ℝ) - 1)) =
      -β * (1 - β) * x ^ (β - 2) + p * x ^ (-2 : ℝ) by
    rw [show β - 1 - 1 = β - 2 by ring, show (-1 : ℝ) - 1 = -2 by ring]; ring] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with z hz using deriv_phi0_eq hL hz

/-- Factored first derivative of `v0` on `(L, ∞)` when `0 < L`. -/
theorem hasDerivAt_v0_mul {β p L x : ℝ} (hL : 0 < L) (hx : L < x) :
    HasDerivAt (v0 β p L) ((-β + p * x ^ (-β)) * x ^ (β - 1) * v0 β p L x) x := by
  have hxpos := lt_trans hL hx
  have h_ev : v0 β p L =ᶠ[nhds x] fun z ↦ Real.exp (-phi0 β p L z) := by
    filter_upwards [lt_mem_nhds hx] with z _; rw [phi0_def, neg_neg, Real.exp_log (v0_pos hL z)]
  refine ((hasDerivAt_phi0 (β := β) (p := p) hL hx).neg.exp.congr_of_eventuallyEq h_ev).congr_deriv
    ?_
  dsimp; rw [phi0_def, neg_neg, Real.exp_log (v0_pos hL x),
    show x ^ (-1 : ℝ) = x ^ (-β) * x ^ (β - 1) by rw [← Real.rpow_add hxpos]; ring_nf]; ring

/-- Explicit first derivative `v₀'(x) = cL * (-β + p * x ^ (-β)) * x ^ (p + β - 1) * exp (-x ^ β)`
for `0 < L < x`. -/
theorem hasDerivAt_v0 {β p L x : ℝ} (hL : 0 < L) (hx : L < x) :
    HasDerivAt (v0 β p L)
      (cL β p L * (-β + p * x ^ (-β)) * x ^ (p + β - 1) * Real.exp (-x ^ β)) x := by
  have hxpos := lt_trans hL hx
  refine (hasDerivAt_v0_mul (β := β) (p := p) hL hx).congr_deriv ?_
  rw [v0_of_ge (le_of_lt hx),
    show x ^ (p + β - 1) = x ^ (β - 1) * x ^ p by rw [← Real.rpow_add hxpos]; ring_nf]; ring

theorem deriv_v0_eq {β p L x : ℝ} (hL : 0 < L) (hx : L < x) :
    deriv (v0 β p L) x = (-β + p * x ^ (-β)) * x ^ (β - 1) * v0 β p L x :=
  (hasDerivAt_v0_mul hL hx).deriv

/-- Strict positivity of `deriv (phi0 β p L) x` for `0 < L < x` when `0 < β` and
`p ≤ β * L ^ β`. -/
theorem deriv_phi0_pos {β p L x : ℝ} (hβ : 0 < β) (hL : 0 < L) (hLp : p ≤ β * L ^ β)
    (hx : L < x) : 0 < deriv (phi0 β p L) x := by
  have hxpos := lt_trans hL hx; rw [deriv_phi0_eq hL hx]
  have hp_lt := lt_of_le_of_lt hLp
    (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (le_of_lt hL) hx hβ) hβ)
  have hmul := mul_lt_mul_of_pos_right hp_lt (Real.rpow_pos_of_pos hxpos (-1 : ℝ))
  rw [mul_assoc, ← Real.rpow_add hxpos, show β + (-1 : ℝ) = β - 1 by ring] at hmul; linarith

/-- Strict negativity of `deriv (v0 β p L) x` for `0 < L < x` when `0 < β` and
`p ≤ β * L ^ β`. -/
theorem deriv_v0_neg {β p L x : ℝ} (hβ : 0 < β) (hL : 0 < L) (hLp : p ≤ β * L ^ β)
    (hx : L < x) : deriv (v0 β p L) x < 0 := by
  have hxpos := lt_trans hL hx; rw [deriv_v0_eq hL hx]
  have hp_lt := lt_of_le_of_lt hLp
    (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (le_of_lt hL) hx hβ) hβ)
  have hmul := mul_lt_mul_of_pos_right hp_lt (Real.rpow_pos_of_pos hxpos (-β))
  rw [mul_assoc, ← Real.rpow_add hxpos, add_neg_cancel, Real.rpow_zero, mul_one] at hmul
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by linarith) (Real.rpow_pos_of_pos hxpos (β - 1))) (v0_pos hL x)

/-- Strict antitonicity of `v0 β p L` on `[L, ∞)` when `0 < β`, `0 < L`, and `p ≤ β * L ^ β`. -/
theorem strictAntiOn_v0 {β p L : ℝ} (hβ : 0 < β) (hL : 0 < L) (hLp : p ≤ β * L ^ β) :
    StrictAntiOn (v0 β p L) (Set.Ici L) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici L) (continuous_v0 hL).continuousOn fun x hx ↦ ?_
  rw [interior_Ici] at hx; exact deriv_v0_neg hβ hL hLp hx

/-- Strict monotonicity of `phi0 β p L` on `[L, ∞)` when `0 < β`, `0 < L`, and `p ≤ β * L ^ β`. -/
theorem strictMonoOn_phi0 {β p L : ℝ} (hβ : 0 < β) (hL : 0 < L) (hLp : p ≤ β * L ^ β) :
    StrictMonoOn (phi0 β p L) (Set.Ici L) := fun _ hx _ hy hxy ↦ by
  rw [phi0_def, phi0_def, neg_lt_neg_iff]
  exact Real.log_lt_log (v0_pos hL _) (strictAntiOn_v0 hβ hL hLp hx hy hxy)

/-- Global antitonicity of `v0 β p L` on `ℝ` when `0 < β`, `0 < L`, and `p ≤ β * L ^ β`. -/
theorem antitone_v0 {β p L : ℝ} (hβ : 0 < β) (hL : 0 < L) (hLp : p ≤ β * L ^ β) :
    Antitone (v0 β p L) := by
  intro x y hxy
  by_cases hy : y ≤ L
  · rw [v0_eq_one_of_le hL (le_trans hxy hy), v0_eq_one_of_le hL hy]
  · push Not at hy; by_cases hx : x ≤ L
    · rw [v0_eq_one_of_le hL hx, ← v0_self hL]
      exact le_of_lt (strictAntiOn_v0 hβ hL hLp (Set.mem_Ici.mpr le_rfl) (le_of_lt hy) hy)
    · push Not at hx
      exact (strictAntiOn_v0 hβ hL hLp).antitoneOn (le_of_lt hx) (le_of_lt hy) hxy

/-- Upper bound `v0 β p L x ≤ 1` for all `x : ℝ` when `0 < β`, `0 < L`, and `p ≤ β * L ^ β`. -/
theorem v0_le_one {β p L : ℝ} (hβ : 0 < β) (hL : 0 < L) (hLp : p ≤ β * L ^ β) (x : ℝ) :
    v0 β p L x ≤ 1 := by
  by_cases hx : x ≤ L
  · rw [v0_eq_one_of_le hL hx]
  · push Not at hx; rw [← v0_self (β := β) (p := p) hL]
    exact le_of_lt (strictAntiOn_v0 hβ hL hLp (Set.mem_Ici.mpr le_rfl) (le_of_lt hx) hx)

/-- Characterization `v0 β p L x < 1 ↔ L < x` when `0 < β`, `0 < L`, and `p ≤ β * L ^ β`. -/
theorem v0_lt_one_iff {β p L x : ℝ} (hβ : 0 < β) (hL : 0 < L) (hLp : p ≤ β * L ^ β) :
    v0 β p L x < 1 ↔ L < x :=
  ⟨fun hlt ↦ not_le.mp fun hle ↦ lt_irrefl 1 (v0_eq_one_of_le hL hle ▸ hlt),
   fun hgt ↦ v0_self (β := β) (p := p) hL ▸
     strictAntiOn_v0 hβ hL hLp (Set.mem_Ici.mpr le_rfl) (le_of_lt hgt) hgt⟩

/-- Decay `v0 β p L x → 0` as `x → +∞` when `0 < β` and `0 < L`. -/
theorem tendsto_v0_atTop {β p L : ℝ} (hβ : 0 < β) (hL : 0 < L) :
    Filter.Tendsto (v0 β p L) Filter.atTop (nhds 0) := by
  have hsub : Filter.Tendsto (fun u : ℝ ↦ cL β p L * (u ^ (p / β) * Real.exp (-u)))
      Filter.atTop (nhds 0) := by
    simpa [mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p / β) 1 zero_lt_one).const_mul (cL β p L)
  refine (hsub.comp (tendsto_rpow_atTop hβ)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop L] with x hx; dsimp [Function.comp]
  rw [v0_of_ge hx, ← Real.rpow_mul (le_of_lt (lt_of_lt_of_le hL hx)),
    mul_div_cancel₀ p (ne_of_gt hβ)]; ring

/-- `v0 β p L` restricts to a bijection from `[L, ∞)` onto `(0, 1]` when `0 < β`, `0 < L`, and
`p ≤ β * L ^ β`. -/
theorem bijOn_v0 {β p L : ℝ} (hβ : 0 < β) (hL : 0 < L) (hLp : p ≤ β * L ^ β) :
    Set.BijOn (v0 β p L) (Set.Ici L) (Set.Ioc 0 1) := by
  refine ⟨fun x _ ↦ ⟨v0_pos hL x, v0_le_one hβ hL hLp x⟩, (strictAntiOn_v0 hβ hL hLp).injOn, ?_⟩
  intro y hy; rcases eq_or_lt_of_le hy.2 with rfl | hylt
  · exact ⟨L, Set.mem_Ici.mpr le_rfl, v0_self hL⟩
  · rcases (((tendsto_v0_atTop hβ hL).eventually (gt_mem_nhds hy.1)).and
        (Filter.eventually_ge_atTop L)).exists with ⟨M, hMy, hML⟩
    have hmem : y ∈ Set.Icc (v0 β p L M) (v0 β p L L) := by
      rw [v0_self hL]; exact ⟨le_of_lt hMy, le_of_lt hylt⟩
    rcases intermediate_value_Icc' hML (continuous_v0 hL).continuousOn hmem with ⟨x, hx, hvx⟩
    exact ⟨x, hx.1, hvx⟩

/-- Right-tail inverse `v₀⁻¹` of `v0` on `[L, ∞)`. -/
noncomputable def v0Inv (β p L y : ℝ) : ℝ := Function.invFunOn (v0 β p L) (Set.Ici L) y
theorem v0Inv_def (β p L y : ℝ) :
    v0Inv β p L y = Function.invFunOn (v0 β p L) (Set.Ici L) y := rfl

/-- Membership `L ≤ v0Inv β p L y` and right-inverse identity `v0 (v0Inv y) = y` for
`y ∈ (0, 1]`. -/
theorem v0Inv_mem_and_apply {β p L y : ℝ} (hβ : 0 < β) (hL : 0 < L) (hLp : p ≤ β * L ^ β)
    (hy : y ∈ Set.Ioc (0 : ℝ) 1) : L ≤ v0Inv β p L y ∧ v0 β p L (v0Inv β p L y) = y :=
  Function.invFunOn_pos ((bijOn_v0 hβ hL hLp).surjOn hy)

theorem L_le_v0Inv {β p L y : ℝ} (hβ : 0 < β) (hL : 0 < L) (hLp : p ≤ β * L ^ β)
    (hy : y ∈ Set.Ioc (0 : ℝ) 1) : L ≤ v0Inv β p L y := (v0Inv_mem_and_apply hβ hL hLp hy).1

theorem v0_v0Inv {β p L y : ℝ} (hβ : 0 < β) (hL : 0 < L) (hLp : p ≤ β * L ^ β)
    (hy : y ∈ Set.Ioc (0 : ℝ) 1) : v0 β p L (v0Inv β p L y) = y :=
  (v0Inv_mem_and_apply hβ hL hLp hy).2

theorem v0Inv_v0 {β p L x : ℝ} (hβ : 0 < β) (hL : 0 < L) (hLp : p ≤ β * L ^ β)
    (hx : L ≤ x) : v0Inv β p L (v0 β p L x) = x := by
  have hy := (bijOn_v0 hβ hL hLp).mapsTo hx
  exact (strictAntiOn_v0 hβ hL hLp).injOn (L_le_v0Inv hβ hL hLp hy) hx (v0_v0Inv hβ hL hLp hy)

@[simp, grind =] theorem v0Inv_one {β p L : ℝ} (hβ : 0 < β) (hL : 0 < L) (hLp : p ≤ β * L ^ β) :
    v0Inv β p L 1 = L := by simpa [v0_self hL] using v0Inv_v0 hβ hL hLp le_rfl

theorem L_lt_v0Inv {β p L y : ℝ} (hβ : 0 < β) (hL : 0 < L) (hLp : p ≤ β * L ^ β)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) : L < v0Inv β p L y := by
  rw [← v0_lt_one_iff hβ hL hLp, v0_v0Inv hβ hL hLp ⟨hy.1, le_of_lt hy.2⟩]; exact hy.2

/-- Strict antitonicity of `v0Inv β p L` on `(0, 1]`. -/
theorem strictAntiOn_v0Inv {β p L : ℝ} (hβ : 0 < β) (hL : 0 < L) (hLp : p ≤ β * L ^ β) :
    StrictAntiOn (v0Inv β p L) (Set.Ioc (0 : ℝ) 1) := by
  intro y₁ hy₁ y₂ hy₂ hlt; by_contra hge; push Not at hge
  have hv := (strictAntiOn_v0 hβ hL hLp).antitoneOn
    (L_le_v0Inv hβ hL hLp hy₁) (L_le_v0Inv hβ hL hLp hy₂) hge
  rw [v0_v0Inv hβ hL hLp hy₁, v0_v0Inv hβ hL hLp hy₂] at hv
  exact not_lt_of_ge hv hlt

/-- Lower bound `1 ≤ 1 - log (v0 β p L z)` for all `z : ℝ` when `0 < β`, `0 < L`, and
`p ≤ β * L ^ β`. -/
theorem one_le_one_sub_log_v0 {β p L : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (hLp : p ≤ β * L ^ β) (z : ℝ) : 1 ≤ 1 - Real.log (v0 β p L z) := by
  linarith [Real.log_nonpos (le_of_lt (v0_pos hL z)) (v0_le_one hβ hL hLp z)]

/-- Strict positivity `0 < 1 + phi0 β p L z` for all `z : ℝ` when `0 < β`, `0 < L`, and
`p ≤ β * L ^ β`. -/
theorem one_add_phi0_pos {β p L : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (hLp : p ≤ β * L ^ β) (z : ℝ) : 0 < 1 + phi0 β p L z := by
  rw [one_add_phi0_eq]; linarith [one_le_one_sub_log_v0 hβ hL hLp z]

/-! ### Asymptotics of `v0Inv` and `(v0' ∘ v0Inv)` -/

/-- Upper bound `1 - log (v0 β p L x) ≤ x ^ β` for `1 ≤ L ≤ x` when `0 < β` and `0 < p`. -/
theorem one_sub_log_v0_le_rpow {β p L x : ℝ} (hβ : 0 < β) (hp : 0 < p) (hL₁ : 1 ≤ L)
    (hx : L ≤ x) : 1 - Real.log (v0 β p L x) ≤ x ^ β := by
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hL₁
  rw [← one_add_phi0_eq, phi0_of_ge hL hx, log_cL hL]
  linarith [Real.one_le_rpow hL₁ (le_of_lt hβ),
    mul_nonneg (le_of_lt hp) (sub_nonneg.mpr (Real.log_le_log hL hx))]

private lemma log_lt_self_of_pos {u : ℝ} (hu : 0 < u) : Real.log u < u :=
  lt_of_le_of_lt (Real.log_le_sub_one_of_pos hu) (by linarith)

private lemma log_exp_rpow_div_v0_eq {β p L x : ℝ} (hL : 0 < L) (hx : L ≤ x) :
    Real.log (Real.exp (L ^ β) / v0 β p L x) = x ^ β - p * Real.log (x / L) := by
  rw [v0_eq_exp_of_ge hL hx, ← Real.exp_sub, Real.log_exp,
    Real.log_div (ne_of_gt (lt_of_lt_of_le hL hx)) (ne_of_gt hL)]; ring

private lemma log_cL_div_v0_eq {β p L x : ℝ} (hL : 0 < L) (hx : L ≤ x) :
    Real.log (cL β p L / v0 β p L x) = x ^ β - p * Real.log x := by
  rw [Real.log_div (ne_of_gt (cL_pos hL)) (ne_of_gt (v0_pos hL x)), log_cL hL,
    v0_eq_exp_of_ge hL hx, Real.log_exp]; ring

private lemma rpow_sub_p_log_div_gt {β p L x : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (hLp : p ≤ β * L ^ β) (hx : L < x) : L ^ β < x ^ β - p * Real.log (x / L) := by
  have hlt := strictMonoOn_phi0 hβ hL hLp (Set.mem_Ici.mpr le_rfl) (le_of_lt hx) hx
  rw [phi0_of_ge hL le_rfl, phi0_of_ge hL (le_of_lt hx), log_cL hL] at hlt
  rw [Real.log_div (ne_of_gt (lt_trans hL hx)) (ne_of_gt hL)]; linarith

private lemma rpow_sub_p_log_div_ge_weighted {β p L x : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hL : 0 < L) (hLp : p ≤ β * (1 - β) * L ^ β) (hx : L ≤ x) :
    (1 - β ^ 2) * L ^ β + β ^ 2 * x ^ β ≤ x ^ β - p * Real.log (x / L) := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · rw [div_self (ne_of_gt hL), Real.log_one]; ring_nf; rfl
  · let q : ℝ → ℝ := fun z ↦ (1 - β ^ 2) * (z ^ β - L ^ β) - p * Real.log (z / L)
    have hcont : ContinuousOn q (Set.Icc L x) := fun z hz ↦ by
      have hzpos := lt_of_lt_of_le hL hz.1
      exact (continuousWithinAt_const.mul ((ContinuousAt.continuousWithinAt
        (Real.continuousAt_rpow_const z β (Or.inl (ne_of_gt hzpos)))).sub
        continuousWithinAt_const)).sub (continuousWithinAt_const.mul
          (ContinuousAt.comp (g := Real.log) (f := fun w ↦ w / L)
            (Real.continuousAt_log (ne_of_gt (div_pos hzpos hL)))
            (continuousAt_id.div_const L)).continuousWithinAt)
    have hderiv : ∀ z ∈ Set.Ioo L x,
        HasDerivAt q ((1 - β ^ 2) * (β * z ^ (β - 1)) - p * z⁻¹) z := fun z hz ↦ by
      have hzpos := lt_trans hL hz.1
      have hd1 := ((Real.hasDerivAt_rpow_const (p := β)
        (Or.inl (ne_of_gt hzpos))).sub_const (L ^ β)).const_mul (1 - β ^ 2)
      have hd2 := (Real.hasDerivAt_log (ne_of_gt (div_pos hzpos hL))).comp z
        ((hasDerivAt_id z).div_const L)
      rw [show (z / L)⁻¹ * (1 / L) = z⁻¹ by field_simp [ne_of_gt hL, ne_of_gt hzpos]] at hd2
      exact hd1.sub (hd2.const_mul p)
    have hmono : MonotoneOn q (Set.Icc L x) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc L x) hcont
        (fun z hz ↦ (hderiv z (by rwa [interior_Icc] at hz)).hasDerivWithinAt) fun z hz ↦ ?_
      rw [interior_Icc] at hz; have hzpos := lt_trans hL hz.1
      have hpz : p ≤ β * (1 - β ^ 2) * z ^ β := le_trans hLp
        (mul_le_mul (by nlinarith) (Real.rpow_le_rpow (le_of_lt hL) (le_of_lt hz.1)
          (le_of_lt hβ₀)) (le_of_lt (Real.rpow_pos_of_pos hL β))
          (mul_nonneg (le_of_lt hβ₀) (by nlinarith)))
      have hmul := mul_le_mul_of_nonneg_right hpz (inv_nonneg.mpr (le_of_lt hzpos))
      have hpow : z ^ β * z⁻¹ = z ^ (β - 1) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hzpos, show β + (-1 : ℝ) = β - 1 by ring]
      rw [mul_assoc (β * (1 - β ^ 2)), hpow] at hmul; linarith
    have hq0 := hmono (Set.left_mem_Icc.mpr (le_of_lt hlt))
      (Set.right_mem_Icc.mpr (le_of_lt hlt)) (le_of_lt hlt)
    simp only [q, div_self (ne_of_gt hL), Real.log_one, mul_zero, sub_self] at hq0; linarith

/-- Iterated-logarithm lower bound on `v0Inv β p L y` for `y ∈ (0, 1)` when `0 < β`, `0 < p`,
`1 ≤ L`, and `p ≤ β * L ^ β`. -/
theorem v0Inv_lower {β p L y : ℝ} (hβ : 0 < β) (hp : 0 < p) (hL₁ : 1 ≤ L)
    (hLp : p ≤ β * L ^ β) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    (Real.log (cL β p L / y) + p / β * Real.log (Real.log (Real.exp (L ^ β) / y))) ^ (1 / β) ≤
      v0Inv β p L y := by
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hL₁
  set x := v0Inv β p L y
  have hxL : L < x := L_lt_v0Inv hβ hL hLp hy
  have hxpos : 0 < x := lt_trans hL hxL
  have hy_eq : v0 β p L x = y := v0_v0Inv hβ hL hLp ⟨hy.1, le_of_lt hy.2⟩
  rw [← hy_eq, log_cL_div_v0_eq hL (le_of_lt hxL), log_exp_rpow_div_v0_eq hL (le_of_lt hxL)]
  have hgt : L ^ β < x ^ β - p * Real.log (x / L) := rpow_sub_p_log_div_gt hβ hL hLp hxL
  have hpos_inner : 0 < x ^ β - p * Real.log (x / L) :=
    lt_of_le_of_lt (by linarith [Real.one_le_rpow hL₁ (le_of_lt hβ)]) hgt
  have hlt_xβ : x ^ β - p * Real.log (x / L) < x ^ β := by
    linarith [mul_pos hp (Real.log_pos ((one_lt_div hL).mpr hxL))]
  have hpβ : 0 < p / β := div_pos hp hβ
  have hlog_xβ : Real.log (x ^ β) = β * Real.log x := Real.log_rpow hxpos β
  have hmul_lt : p / β * Real.log (x ^ β - p * Real.log (x / L)) < p * Real.log x := by
    calc p / β * Real.log (x ^ β - p * Real.log (x / L))
        < p / β * (β * Real.log x) :=
          mul_lt_mul_of_pos_left ((Real.log_lt_log hpos_inner hlt_xβ).trans_eq hlog_xβ) hpβ
      _ = p * Real.log x := by field_simp [ne_of_gt hβ]
  have hmul_gt : p * Real.log L < p / β * Real.log (x ^ β - p * Real.log (x / L)) := by
    have hlog_gt : β * Real.log L < Real.log (x ^ β - p * Real.log (x / L)) :=
      (Real.log_rpow hL β).symm.trans_lt (Real.log_lt_log (Real.rpow_pos_of_pos hL β) hgt)
    calc p * Real.log L = p / β * (β * Real.log L) := by field_simp [ne_of_gt hβ]
      _ < p / β * Real.log (x ^ β - p * Real.log (x / L)) := mul_lt_mul_of_pos_left hlog_gt hpβ
  have hsum_pos :
      0 < x ^ β - p * Real.log x + p / β * Real.log (x ^ β - p * Real.log (x / L)) := by
    have hsplit : x ^ β - p * Real.log (x / L) = x ^ β - p * Real.log x + p * Real.log L := by
      rw [Real.log_div (ne_of_gt hxpos) (ne_of_gt hL)]; ring
    linarith
  calc (x ^ β - p * Real.log x + p / β * Real.log (x ^ β - p * Real.log (x / L))) ^ (1 / β)
      ≤ (x ^ β) ^ (1 / β) := Real.rpow_le_rpow (le_of_lt hsum_pos) (by linarith)
          (le_of_lt (one_div_pos.mpr hβ))
    _ = x := by
      rw [← Real.rpow_mul (le_of_lt hxpos), mul_one_div_cancel (ne_of_gt hβ), Real.rpow_one]

/-- Sharp two-sided iterated-logarithm bounds on `v0Inv β p L y` on `(0, 1)` with outer exponent
`1 / β` when `0 < β < 1`, `0 < p`, `1 ≤ L`, and `p ≤ β * (1 - β) * L ^ β`. -/
theorem exists_v0Inv_bounds {β p L : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hp : 0 < p)
    (hL₁ : 1 ≤ L) (hLp : p ≤ β * (1 - β) * L ^ β) :
    ∃ γ > 0, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      (Real.log (cL β p L / y) + p / β * Real.log (Real.log (Real.exp (L ^ β) / y))) ^ (1 / β) ≤
        v0Inv β p L y ∧
      v0Inv β p L y ≤
        (Real.log (cL β p L / y) +
          (p / β + γ) * Real.log (Real.log (Real.exp (L ^ β) / y))) ^ (1 / β) := by
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hL₁
  have hLp_weak : p ≤ β * L ^ β := by nlinarith [Real.rpow_pos_of_pos hL β]
  refine ⟨p * (1 - β ^ 2) / β ^ 3, div_pos (mul_pos hp (by nlinarith)) (pow_pos hβ₀ 3),
    fun y hy ↦ ⟨v0Inv_lower hβ₀ hp hL₁ hLp_weak hy, ?_⟩⟩
  set x := v0Inv β p L y
  have hxL : L < x := L_lt_v0Inv hβ₀ hL hLp_weak hy
  have hxpos : 0 < x := lt_trans hL hxL
  have hy_eq : v0 β p L x = y := v0_v0Inv hβ₀ hL hLp_weak ⟨hy.1, le_of_lt hy.2⟩
  rw [← hy_eq, log_cL_div_v0_eq hL (le_of_lt hxL), log_exp_rpow_div_v0_eq hL (le_of_lt hxL)]
  have hw : (1 - β ^ 2) * L ^ β + β ^ 2 * x ^ β ≤ x ^ β - p * Real.log (x / L) :=
    rpow_sub_p_log_div_ge_weighted hβ₀ hβ₁ hL hLp (le_of_lt hxL)
  have hw_pos : 0 < (1 - β ^ 2) * L ^ β + β ^ 2 * x ^ β :=
    add_pos (mul_pos (by nlinarith) (Real.rpow_pos_of_pos hL β))
      (mul_pos (pow_pos hβ₀ 2) (Real.rpow_pos_of_pos hxpos β))
  have h1b2 : 0 ≤ 1 - β ^ 2 := by nlinarith
  have hconc : (1 - β ^ 2) • Real.log (L ^ β) + β ^ 2 • Real.log (x ^ β) ≤
      Real.log ((1 - β ^ 2) • L ^ β + β ^ 2 • x ^ β) :=
    strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr (Real.rpow_pos_of_pos hL β))
      (Set.mem_Ioi.mpr (Real.rpow_pos_of_pos hxpos β)) h1b2 (sq_nonneg β) (by ring)
  simp only [smul_eq_mul] at hconc
  have hlog_ge : β ^ 3 * Real.log x ≤ Real.log (x ^ β - p * Real.log (x / L)) := by
    have hLlog : 0 ≤ (1 - β ^ 2) * Real.log (L ^ β) :=
      mul_nonneg h1b2 (Real.log_nonneg (Real.one_le_rpow hL₁ (le_of_lt hβ₀)))
    have hxlog : β ^ 2 * Real.log (x ^ β) = β ^ 3 * Real.log x := by
      rw [Real.log_rpow hxpos β]; ring
    linarith [Real.log_le_log hw_pos hw]
  have hmul : p * Real.log x ≤
      (p / β + p * (1 - β ^ 2) / β ^ 3) * Real.log (x ^ β - p * Real.log (x / L)) := by
    rw [show p / β + p * (1 - β ^ 2) / β ^ 3 = p / β ^ 3 by field_simp [ne_of_gt hβ₀]; ring]
    calc p * Real.log x = p / β ^ 3 * (β ^ 3 * Real.log x) := by field_simp [ne_of_gt hβ₀]
      _ ≤ p / β ^ 3 * Real.log (x ^ β - p * Real.log (x / L)) :=
        mul_le_mul_of_nonneg_left hlog_ge (le_of_lt (div_pos hp (pow_pos hβ₀ 3)))
  calc x = (x ^ β) ^ (1 / β) := by
        rw [← Real.rpow_mul (le_of_lt hxpos), mul_one_div_cancel (ne_of_gt hβ₀), Real.rpow_one]
    _ ≤ (x ^ β - p * Real.log x + (p / β + p * (1 - β ^ 2) / β ^ 3) *
          Real.log (x ^ β - p * Real.log (x / L))) ^ (1 / β) :=
        Real.rpow_le_rpow (le_of_lt (Real.rpow_pos_of_pos hxpos β)) (by linarith)
          (le_of_lt (one_div_pos.mpr hβ₀))

/-- For any `0 < β < 1`, `0 < p`, `1 ≤ L`, `p ≤ β * L ^ β`, and `γ > 0`, there exists
`y ∈ (0, 1)` exceeding the unexponentiated iterated-logarithm expression. -/
theorem exists_v0Inv_gt_unexponentiated {β p L : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hp : 0 < p) (hL₁ : 1 ≤ L) (hLp : p ≤ β * L ^ β) {γ : ℝ} (hγ : 0 < γ) :
    ∃ y ∈ Set.Ioo (0 : ℝ) 1,
      Real.log (cL β p L / y) + (p / β + γ) * Real.log (Real.log (Real.exp (L ^ β) / y)) <
        v0Inv β p L y := by
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hL₁
  let M : ℝ := 1 + p / β + γ
  have hMpos : 0 < M := by dsimp [M]; linarith [div_pos hp hβ₀]
  let x : ℝ := max (L + 1) (M ^ (1 / (1 - β)) + 1)
  have hxL : L < x := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hx1 : 1 < x := lt_of_le_of_lt hL₁ hxL; have hxpos := lt_trans zero_lt_one hx1
  have h1b := sub_pos.mpr hβ₁
  have hMxβ : M * x ^ β < x := by
    have hpowM : M < x ^ (1 - β) := by
      calc M = (M ^ (1 / (1 - β))) ^ (1 - β) := by
            rw [← Real.rpow_mul (le_of_lt hMpos), one_div_mul_cancel (ne_of_gt h1b), Real.rpow_one]
        _ < x ^ (1 - β) := Real.rpow_lt_rpow (le_of_lt (Real.rpow_pos_of_pos hMpos _))
            (lt_of_lt_of_le (by linarith) (le_max_right _ _)) h1b
    calc M * x ^ β < x ^ (1 - β) * x ^ β :=
          mul_lt_mul_of_pos_right hpowM (Real.rpow_pos_of_pos hxpos β)
      _ = x := by rw [← Real.rpow_add hxpos, sub_add_cancel, Real.rpow_one]
  refine ⟨v0 β p L x, ⟨v0_pos hL x, (v0_lt_one_iff hβ₀ hL hLp).mpr hxL⟩, ?_⟩
  rw [v0Inv_v0 hβ₀ hL hLp (le_of_lt hxL), log_cL_div_v0_eq hL (le_of_lt hxL),
    log_exp_rpow_div_v0_eq hL (le_of_lt hxL)]
  have hlog1 : Real.log (x ^ β - p * Real.log (x / L)) < x ^ β :=
    (log_lt_self_of_pos (lt_trans (Real.rpow_pos_of_pos hL β)
      (rpow_sub_p_log_div_gt hβ₀ hL hLp hxL))).trans
      (by linarith [mul_pos hp (Real.log_pos ((one_lt_div hL).mpr hxL))])
  have hterm2 := mul_lt_mul_of_pos_left hlog1 (add_pos (div_pos hp hβ₀) hγ)
  have hsum : x ^ β - p * Real.log x + (p / β + γ) * Real.log (x ^ β - p * Real.log (x / L)) <
      M * x ^ β := by dsimp [M]; linarith [mul_pos hp (Real.log_pos hx1)]
  exact lt_trans hsum hMxβ

/-- Concrete witness at `β = 1 / 2`, `p = 1`, `L = 10` refuting the unexponentiated upper bound
for every `γ > 0`. -/
theorem not_aiv0_unexponentiated :
    ∀ γ > 0, ∃ y ∈ Set.Ioo (0 : ℝ) 1, ¬ (v0Inv (1 / 2) 1 10 y ≤
      Real.log (cL (1 / 2) 1 10 / y) +
        (1 / (1 / 2 : ℝ) + γ) * Real.log (Real.log (Real.exp ((10 : ℝ) ^ (1 / 2 : ℝ)) / y))) := by
  intro γ hγ
  have hLp : (1 : ℝ) ≤ (1 / 2 : ℝ) * (10 : ℝ) ^ (1 / 2 : ℝ) := by
    have h4 : (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith [Real.rpow_le_rpow (z := (1 / 2 : ℝ)) (x := 4) (y := 10)
      (by norm_num) (by norm_num) (by norm_num)]
  rcases exists_v0Inv_gt_unexponentiated (β := 1 / 2) (p := 1) (L := 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hLp hγ with ⟨y, hy, hlt⟩
  exact ⟨y, hy, not_le_of_gt hlt⟩

/-- Explicit derivative-composition lower bound
`-β * |log y| ^ ((β - 1) / β) * y ≤ deriv (v0 β p L) (v0Inv β p L y)` for `y ∈ (0, 1)` when
`0 < β < 1`, `0 < p`, `1 ≤ L`, and `p ≤ β * L ^ β`. -/
theorem v0'_comp_v0Inv_lower {β p L y : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hp : 0 < p)
    (hL₁ : 1 ≤ L) (hLp : p ≤ β * L ^ β) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    -β * |Real.log y| ^ ((β - 1) / β) * y ≤ deriv (v0 β p L) (v0Inv β p L y) := by
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hL₁
  set x := v0Inv β p L y
  have hxL : L < x := L_lt_v0Inv hβ₀ hL hLp hy
  have hxpos : 0 < x := lt_trans hL hxL
  have hy_eq : v0 β p L x = y := v0_v0Inv hβ₀ hL hLp ⟨hy.1, le_of_lt hy.2⟩
  rw [deriv_v0_eq hL hxL, hy_eq]
  have hlog_neg := Real.log_neg hy.1 hy.2
  have habs_pos := abs_pos.mpr (ne_of_lt hlog_neg)
  have habs_lt : |Real.log y| < x ^ β := by
    have h1 := one_sub_log_v0_le_rpow hβ₀ hp hL₁ (le_of_lt hxL)
    rw [hy_eq] at h1; linarith [abs_of_neg hlog_neg]
  have hrpow1 : |Real.log y| ^ (1 / β) < x :=
    (Real.rpow_lt_rpow (le_of_lt habs_pos) habs_lt (one_div_pos.mpr hβ₀)).trans_eq
      (by rw [← Real.rpow_mul (le_of_lt hxpos), mul_one_div_cancel (ne_of_gt hβ₀), Real.rpow_one])
  have hrpow2 : x ^ (β - 1) ≤ |Real.log y| ^ ((β - 1) / β) := by
    have hle := le_of_lt (Real.rpow_lt_rpow_of_neg
      (Real.rpow_pos_of_pos habs_pos (1 / β)) hrpow1 (sub_neg.mpr hβ₁))
    rwa [← Real.rpow_mul (le_of_lt habs_pos), one_div_mul_eq_div] at hle
  have hstep1 := mul_le_mul_of_nonneg_right
    (by linarith [mul_nonneg (le_of_lt hp) (Real.rpow_nonneg (le_of_lt hxpos) (-β))] :
      -β ≤ -β + p * x ^ (-β)) (Real.rpow_nonneg (le_of_lt hxpos) (β - 1))
  have hstep2 : -β * |Real.log y| ^ ((β - 1) / β) ≤ -β * x ^ (β - 1) := by
    linarith [mul_le_mul_of_nonneg_left hrpow2 (le_of_lt hβ₀)]
  exact mul_le_mul_of_nonneg_right (le_trans hstep2 (by linarith)) (le_of_lt hy.1)

/-- Existential lower bound on `deriv (v0 β p L) (v0Inv β p L y)` over `y ∈ (0, 1)` when
`0 < β < 1`, `0 < p`, `1 ≤ L`, and `p ≤ β * L ^ β`. -/
theorem exists_v0'_comp_v0Inv_lower {β p L : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hp : 0 < p)
    (hL₁ : 1 ≤ L) (hLp : p ≤ β * L ^ β) :
    ∃ C > 0, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      -C * |Real.log y| ^ ((β - 1) / β) * y ≤ deriv (v0 β p L) (v0Inv β p L y) :=
  ⟨β, hβ₀, fun _ hy ↦ v0'_comp_v0Inv_lower hβ₀ hβ₁ hp hL₁ hLp hy⟩

/-! ### ODE Profile `w`, Starting Time `tStar`, and Level Sets `xLevel` -/

/-- Starting time `t^⋆ = 1 / (r * (α + 1))` of the algebraic upper-bound profile. -/
noncomputable def tStar (α r : ℝ) : ℝ := 1 / (r * (α + 1))
theorem tStar_def (α r : ℝ) : tStar α r = 1 / (r * (α + 1)) := rfl
theorem tStar_pos {α r : ℝ} (hα : 0 < α) (hr : 0 < r) : 0 < tStar α r :=
  one_div_pos.mpr (mul_pos hr (by linarith))

/-- Explicit solution `w(t, x)` to `∂_t w = ρ * w / (1 - log w) ^ α` with initial datum
`w(0, x) = v0 β p L x`. -/
noncomputable def w (α β ρ p L t x : ℝ) : ℝ :=
  Real.exp (1 - ((1 - Real.log (v0 β p L x)) ^ (α + 1) - ρ * (α + 1) * t) ^ (1 / (α + 1)))

theorem w_def (α β ρ p L t x : ℝ) :
    w α β ρ p L t x =
      Real.exp (1 - ((1 - Real.log (v0 β p L x)) ^ (α + 1) - ρ * (α + 1) * t) ^ (1 / (α + 1))) :=
  rfl
theorem w_pos (α β ρ p L t x : ℝ) : 0 < w α β ρ p L t x := Real.exp_pos _

@[simp, grind =]
theorem w_zero {α β ρ p L : ℝ} (hα : 0 < α) (hβ : 0 < β) (hL : 0 < L) (hLp : p ≤ β * L ^ β)
    (x : ℝ) : w α β ρ p L 0 x = v0 β p L x := by
  have h1log : 0 < 1 - Real.log (v0 β p L x) := by linarith [one_le_one_sub_log_v0 hβ hL hLp x]
  rw [w_def, mul_zero, sub_zero, ← Real.rpow_mul (le_of_lt h1log),
    mul_one_div_cancel (by linarith), Real.rpow_one, sub_sub_cancel, Real.exp_log (v0_pos hL x)]

/-- Spatial level-set position `x_Λ(t)` at height `Λ`. -/
noncomputable def xLevel (α β ρ p L Λ t : ℝ) : ℝ :=
  v0Inv β p L (Real.exp (1 - (ρ * (α + 1) * t + (1 - Real.log Λ) ^ (α + 1)) ^ (1 / (α + 1))))

theorem xLevel_def (α β ρ p L Λ t : ℝ) :
    xLevel α β ρ p L Λ t =
      v0Inv β p L (Real.exp (1 - (ρ * (α + 1) * t + (1 - Real.log Λ) ^ (α + 1)) ^ (1 / (α + 1)))) :=
  rfl

private lemma one_sub_log_two_pos : 0 < 1 - Real.log 2 := by
  have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (x := 1) one_ne_zero]
  linarith [(Real.log_lt_iff_lt_exp (by norm_num)).mpr h2]

private lemma one_sub_log_pos_of_le_two {Λ : ℝ} (hΛ₀ : 0 < Λ) (hΛ₂ : Λ ≤ 2) :
    0 < 1 - Real.log Λ := by linarith [Real.log_le_log hΛ₀ hΛ₂, one_sub_log_two_pos]

private lemma rho_mul_t_ge_one {α β r ρ p L t : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (ht : tStar α r ≤ t) : 1 ≤ ρ * (α + 1) * t := by
  have ha1 : 0 < α + 1 := by linarith [hP.alpha_pos]
  have hr_pos : 0 < r * (α + 1) := mul_pos hP.r_pos ha1
  calc (1 : ℝ) = r * (α + 1) * tStar α r := by
        rw [tStar_def, mul_one_div_cancel (ne_of_gt hr_pos)]
    _ ≤ ρ * (α + 1) * t := mul_le_mul
        (mul_le_mul_of_nonneg_right hP.r_le_rho (le_of_lt ha1)) ht
        (le_of_lt (tStar_pos hP.alpha_pos hP.r_pos))
        (mul_nonneg (le_of_lt hP.rho_pos) (le_of_lt ha1))

private lemma yLevel_mem_Ioo {α β r ρ p L Λ t : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (hΛ : Λ ∈ Set.Ioc (0 : ℝ) 2) (ht : tStar α r ≤ t) :
    Real.exp (1 - (ρ * (α + 1) * t + (1 - Real.log Λ) ^ (α + 1)) ^ (1 / (α + 1))) ∈
      Set.Ioo (0 : ℝ) 1 := by
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
  have h1 : 1 < ρ * (α + 1) * t + (1 - Real.log Λ) ^ (α + 1) := by
    linarith [rho_mul_t_ge_one hP ht,
      Real.rpow_pos_of_pos (one_sub_log_pos_of_le_two hΛ.1 hΛ.2) (α + 1)]
  have hrpow : 1 < (ρ * (α + 1) * t + (1 - Real.log Λ) ^ (α + 1)) ^ (1 / (α + 1)) := by
    simpa using Real.rpow_lt_rpow zero_le_one h1 (one_div_pos.mpr (by linarith [hP.alpha_pos]))
  linarith

theorem L_lt_xLevel {α β r ρ p L Λ t : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (hΛ : Λ ∈ Set.Ioc (0 : ℝ) 2) (ht : tStar α r ≤ t) : L < xLevel α β ρ p L Λ t :=
  L_lt_v0Inv hP.beta_pos hP.L_pos hP.p_le_beta_L (yLevel_mem_Ioo hP hΛ ht)

theorem L_le_xLevel {α β r ρ p L Λ t : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (hΛ : Λ ∈ Set.Ioc (0 : ℝ) 2) (ht : tStar α r ≤ t) : L ≤ xLevel α β ρ p L Λ t :=
  le_of_lt (L_lt_xLevel hP hΛ ht)

/-- Identity `(1 - log v₀(x_Λ(t))) ^ (α + 1) = ρ * (α + 1) * t + (1 - log Λ) ^ (α + 1)` for
`Λ ∈ (0, 2]` and `tStar α r ≤ t`. -/
theorem one_sub_log_v0_xLevel_rpow {α β r ρ p L Λ t : ℝ}
    (hP : IsAlgUpperAdmissible α β r ρ p L) (hΛ : Λ ∈ Set.Ioc (0 : ℝ) 2)
    (ht : tStar α r ≤ t) :
    (1 - Real.log (v0 β p L (xLevel α β ρ p L Λ t))) ^ (α + 1) =
      ρ * (α + 1) * t + (1 - Real.log Λ) ^ (α + 1) := by
  have hy := yLevel_mem_Ioo hP hΛ ht
  rw [xLevel_def, v0_v0Inv hP.beta_pos hP.L_pos hP.p_le_beta_L ⟨hy.1, le_of_lt hy.2⟩,
    Real.log_exp, sub_sub_cancel]
  have hbase : 0 < ρ * (α + 1) * t + (1 - Real.log Λ) ^ (α + 1) := by
    linarith [rho_mul_t_ge_one hP ht,
      Real.rpow_pos_of_pos (one_sub_log_pos_of_le_two hΛ.1 hΛ.2) (α + 1)]
  rw [← Real.rpow_mul (le_of_lt hbase), one_div_mul_cancel (by linarith [hP.alpha_pos]),
    Real.rpow_one]

/-- Level-set property `w(t, x_Λ(t)) = Λ` for `Λ ∈ (0, 2]` and `tStar α r ≤ t`. -/
theorem w_xLevel_eq {α β r ρ p L Λ t : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (hΛ : Λ ∈ Set.Ioc (0 : ℝ) 2) (ht : tStar α r ≤ t) :
    w α β ρ p L t (xLevel α β ρ p L Λ t) = Λ := by
  rw [w_def, one_sub_log_v0_xLevel_rpow hP hΛ ht, add_sub_cancel_left]
  rw [← Real.rpow_mul (le_of_lt (one_sub_log_pos_of_le_two hΛ.1 hΛ.2)),
    mul_one_div_cancel (by linarith [hP.alpha_pos]), Real.rpow_one, sub_sub_cancel,
    Real.exp_log hΛ.1]

/-- Strict positivity of `(1 - log v₀(x)) ^ (α + 1) - ρ * (α + 1) * t` for `Λ ∈ (0, 2]`,
`tStar α r ≤ t`, and `xLevel α β ρ p L Λ t ≤ x`. -/
theorem w_inner_pos {α β r ρ p L Λ t x : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (hΛ : Λ ∈ Set.Ioc (0 : ℝ) 2) (ht : tStar α r ≤ t) (hx : xLevel α β ρ p L Λ t ≤ x) :
    0 < (1 - Real.log (v0 β p L x)) ^ (α + 1) - ρ * (α + 1) * t := by
  have hlog_le := Real.log_le_log (v0_pos hP.L_pos x)
    (antitone_v0 hP.beta_pos hP.L_pos hP.p_le_beta_L hx)
  have h1_pos : 0 < 1 - Real.log (v0 β p L (xLevel α β ρ p L Λ t)) := by
    linarith [one_le_one_sub_log_v0 hP.beta_pos hP.L_pos hP.p_le_beta_L (xLevel α β ρ p L Λ t)]
  have hrpow := Real.rpow_le_rpow (le_of_lt h1_pos) (sub_le_sub_left hlog_le 1)
    (by linarith [hP.alpha_pos] : 0 ≤ α + 1)
  have hpow := Real.rpow_pos_of_pos (one_sub_log_pos_of_le_two hΛ.1 hΛ.2) (α + 1)
  linarith [one_sub_log_v0_xLevel_rpow hP hΛ ht]

/-- Radical identity for `1 - log (w α β ρ p L t x)`. -/
theorem one_sub_log_w_eq {α β ρ p L t x : ℝ} :
    1 - Real.log (w α β ρ p L t x) =
      ((1 - Real.log (v0 β p L x)) ^ (α + 1) - ρ * (α + 1) * t) ^ (1 / (α + 1)) := by
  rw [w_def, Real.log_exp, sub_sub_cancel]

/-- Strict positivity of `1 - log (w α β ρ p L t x)` for `Λ ∈ (0, 2]`, `tStar α r ≤ t`, and
`xLevel α β ρ p L Λ t ≤ x`. -/
theorem one_sub_log_w_pos {α β r ρ p L Λ t x : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (hΛ : Λ ∈ Set.Ioc (0 : ℝ) 2) (ht : tStar α r ≤ t) (hx : xLevel α β ρ p L Λ t ≤ x) :
    0 < 1 - Real.log (w α β ρ p L t x) := by
  rw [one_sub_log_w_eq]; exact Real.rpow_pos_of_pos (w_inner_pos hP hΛ ht hx) _

/-- Two-sided algebraic growth `c₁ * t ^ (1 / (β * (α + 1))) ≤ xLevel α β ρ p L Λ t ≤
c₂ * t ^ (1 / (β * (α + 1)))` for `Λ ∈ (0, 2]` and `t ≥ tStar α r`. -/
theorem xLevel_asymptotic {α β r ρ p L Λ : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (hΛ : Λ ∈ Set.Ioc (0 : ℝ) 2) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ t ≥ tStar α r,
      c₁ * t ^ (1 / (β * (α + 1))) ≤ xLevel α β ρ p L Λ t ∧
      xLevel α β ρ p L Λ t ≤ c₂ * t ^ (1 / (β * (α + 1))) := by
  rcases exists_v0Inv_bounds hP.beta_pos hP.beta_lt_one hP.p_pos hP.one_le_L
      hP.p_le_beta_one_sub_beta_L with ⟨γ, hγ, hInv⟩
  have ha1 : 0 < α + 1 := by linarith [hP.alpha_pos]
  have ht0_pos := tStar_pos hP.alpha_pos hP.r_pos
  have h1logΛ := one_sub_log_pos_of_le_two hΛ.1 hΛ.2
  let c₁ : ℝ := (ρ * (α + 1)) ^ (1 / (β * (α + 1)))
  let KΛ : ℝ := ρ * (α + 1) + (1 - Real.log Λ) ^ (α + 1) / tStar α r
  have hKΛ_pos : 0 < KΛ := add_pos (mul_pos hP.rho_pos ha1)
    (div_pos (Real.rpow_pos_of_pos h1logΛ _) ht0_pos)
  let M_const : ℝ := |Real.log (cL β p L) - 1| + (p / β + γ) * (L ^ β + 1)
  let A_up : ℝ := (1 + p / β + γ) * KΛ ^ (1 / (α + 1)) + M_const / (tStar α r) ^ (1 / (α + 1))
  have hcoef_pos := add_pos (div_pos hP.p_pos hP.beta_pos) hγ
  have hM_nonneg : 0 ≤ M_const := add_nonneg (abs_nonneg _)
    (mul_nonneg (le_of_lt hcoef_pos) (by linarith [Real.rpow_pos_of_pos hP.L_pos β]))
  have hA_up_pos : 0 < A_up := add_pos_of_pos_of_nonneg
    (mul_pos (by linarith) (Real.rpow_pos_of_pos hKΛ_pos _))
    (div_nonneg hM_nonneg (le_of_lt (Real.rpow_pos_of_pos ht0_pos _)))
  refine ⟨c₁, Real.rpow_pos_of_pos (mul_pos hP.rho_pos ha1) _,
    A_up ^ (1 / β), Real.rpow_pos_of_pos hA_up_pos _, fun t ht ↦ ⟨?_, ?_⟩⟩
  · have ht_pos := lt_of_lt_of_le ht0_pos ht
    have hxL := L_le_xLevel hP hΛ ht
    have hxpos := lt_of_lt_of_le hP.L_pos hxL
    have hρa1 : 0 ≤ ρ * (α + 1) * t :=
      mul_nonneg (mul_nonneg (le_of_lt hP.rho_pos) (le_of_lt ha1)) (le_of_lt ht_pos)
    have h1log_nonneg : 0 ≤ 1 - Real.log (v0 β p L (xLevel α β ρ p L Λ t)) := by
      linarith [one_le_one_sub_log_v0 hP.beta_pos hP.L_pos hP.p_le_beta_L
        (xLevel α β ρ p L Λ t)]
    have h2 : (ρ * (α + 1) * t) ^ (1 / (α + 1)) ≤
        1 - Real.log (v0 β p L (xLevel α β ρ p L Λ t)) := by
      have hbase_le : ρ * (α + 1) * t ≤
          (1 - Real.log (v0 β p L (xLevel α β ρ p L Λ t))) ^ (α + 1) := by
        rw [one_sub_log_v0_xLevel_rpow hP hΛ ht]
        linarith [Real.rpow_pos_of_pos h1logΛ (α + 1)]
      calc (ρ * (α + 1) * t) ^ (1 / (α + 1))
          ≤ ((1 - Real.log (v0 β p L (xLevel α β ρ p L Λ t))) ^ (α + 1)) ^ (1 / (α + 1)) :=
            Real.rpow_le_rpow hρa1 hbase_le (le_of_lt (one_div_pos.mpr ha1))
        _ = 1 - Real.log (v0 β p L (xLevel α β ρ p L Λ t)) := by
            rw [← Real.rpow_mul h1log_nonneg, mul_one_div_cancel (ne_of_gt ha1), Real.rpow_one]
    calc c₁ * t ^ (1 / (β * (α + 1)))
        = ((ρ * (α + 1) * t) ^ (1 / (α + 1))) ^ (1 / β) := by
          dsimp [c₁]; rw [Real.mul_rpow (mul_nonneg (le_of_lt hP.rho_pos) (le_of_lt ha1))
            (le_of_lt ht_pos), Real.mul_rpow (Real.rpow_nonneg (mul_nonneg (le_of_lt hP.rho_pos)
            (le_of_lt ha1)) _) (Real.rpow_nonneg (le_of_lt ht_pos) _),
            ← Real.rpow_mul (mul_nonneg (le_of_lt hP.rho_pos) (le_of_lt ha1)),
            ← Real.rpow_mul (le_of_lt ht_pos),
            show 1 / (α + 1) * (1 / β) = 1 / (β * (α + 1)) by field_simp]
      _ ≤ ((xLevel α β ρ p L Λ t) ^ β) ^ (1 / β) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hρa1 _)
            (le_trans h2 (one_sub_log_v0_le_rpow hP.beta_pos hP.p_pos hP.one_le_L hxL))
            (le_of_lt (one_div_pos.mpr hP.beta_pos))
      _ = xLevel α β ρ p L Λ t := by
          rw [← Real.rpow_mul (le_of_lt hxpos), mul_one_div_cancel (ne_of_gt hP.beta_pos),
            Real.rpow_one]
  · have ht_pos := lt_of_lt_of_le ht0_pos ht
    set S := (ρ * (α + 1) * t + (1 - Real.log Λ) ^ (α + 1)) ^ (1 / (α + 1))
    set y := Real.exp (1 - S)
    have hy := yLevel_mem_Ioo hP hΛ ht
    have hS_pos : 0 < S := Real.rpow_pos_of_pos
      (add_pos (mul_pos (mul_pos hP.rho_pos ha1) ht_pos) (Real.rpow_pos_of_pos h1logΛ _)) _
    have hS_le : S ≤ (KΛ * t) ^ (1 / (α + 1)) := by
      refine Real.rpow_le_rpow (add_nonneg (mul_nonneg (mul_nonneg (le_of_lt hP.rho_pos)
        (le_of_lt ha1)) (le_of_lt ht_pos)) (Real.rpow_nonneg (le_of_lt h1logΛ) _)) ?_
        (le_of_lt (one_div_pos.mpr ha1))
      have hdiv_le : (1 - Real.log Λ) ^ (α + 1) ≤ (1 - Real.log Λ) ^ (α + 1) / tStar α r * t := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ht0_pos]
        exact mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg (le_of_lt h1logΛ) _)
      dsimp [KΛ]; linarith
    have hlog_cL_y : Real.log (cL β p L / y) = S + (Real.log (cL β p L) - 1) := by
      rw [Real.log_div (ne_of_gt (cL_pos hP.L_pos)) (ne_of_gt hy.1), Real.log_exp]; ring
    have hlog_exp_y : Real.log (Real.exp (L ^ β) / y) = L ^ β - 1 + S := by
      rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hy.1), Real.log_exp, Real.log_exp]
      ring
    have hLβ1 := Real.one_le_rpow hP.one_le_L (le_of_lt hP.beta_pos)
    have hlog2_le : Real.log (Real.log (Real.exp (L ^ β) / y)) ≤ L ^ β + 1 + S := by
      rw [hlog_exp_y]; linarith [log_lt_self_of_pos (show 0 < L ^ β - 1 + S by linarith)]
    have hRHS_base : Real.log (cL β p L / y) +
        (p / β + γ) * Real.log (Real.log (Real.exp (L ^ β) / y)) ≤ A_up * t ^ (1 / (α + 1)) := by
      rw [hlog_cL_y]
      have h1 : Real.log (cL β p L) - 1 ≤ |Real.log (cL β p L) - 1| := le_abs_self _
      have h2 := mul_le_mul_of_nonneg_left hlog2_le (le_of_lt hcoef_pos)
      have hSt : (KΛ * t) ^ (1 / (α + 1)) = KΛ ^ (1 / (α + 1)) * t ^ (1 / (α + 1)) :=
        Real.mul_rpow (le_of_lt hKΛ_pos) (le_of_lt ht_pos)
      have hM_le : M_const ≤ M_const / (tStar α r) ^ (1 / (α + 1)) * t ^ (1 / (α + 1)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos ht0_pos _)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (le_of_lt ht0_pos) ht (le_of_lt (one_div_pos.mpr ha1))) hM_nonneg
      have hcomb := mul_le_mul_of_nonneg_left (hS_le.trans_eq hSt)
        (by linarith : 0 ≤ 1 + p / β + γ)
      dsimp [A_up, M_const] at hM_le ⊢; linarith
    have hbase_pos : 0 < Real.log (cL β p L / y) +
        (p / β + γ) * Real.log (Real.log (Real.exp (L ^ β) / y)) := by
      set x := xLevel α β ρ p L Λ t
      have hxL : L < x := L_lt_xLevel hP hΛ ht
      have hxpos : 0 < x := lt_trans hP.L_pos hxL
      have hy_eq : v0 β p L x = y := v0_v0Inv hP.beta_pos hP.L_pos hP.p_le_beta_L
        ⟨hy.1, le_of_lt hy.2⟩
      rw [← hy_eq, log_cL_div_v0_eq hP.L_pos (le_of_lt hxL),
        log_exp_rpow_div_v0_eq hP.L_pos (le_of_lt hxL)]
      have hgt : L ^ β < x ^ β - p * Real.log (x / L) :=
        rpow_sub_p_log_div_gt hP.beta_pos hP.L_pos hP.p_le_beta_L hxL
      have hlog_gt := (Real.log_rpow hP.L_pos β).symm.trans_lt
        (Real.log_lt_log (Real.rpow_pos_of_pos hP.L_pos β) hgt)
      have hmul1 : p * Real.log L < p / β * Real.log (x ^ β - p * Real.log (x / L)) := by
        calc p * Real.log L = p / β * (β * Real.log L) := by field_simp [ne_of_gt hP.beta_pos]
          _ < p / β * Real.log (x ^ β - p * Real.log (x / L)) :=
            mul_lt_mul_of_pos_left hlog_gt (div_pos hP.p_pos hP.beta_pos)
      have hγ_nonneg := mul_nonneg (le_of_lt hγ) (le_of_lt (lt_of_le_of_lt
        (mul_nonneg (le_of_lt hP.beta_pos) (Real.log_nonneg hP.one_le_L)) hlog_gt))
      have hsplit : x ^ β - p * Real.log (x / L) = x ^ β - p * Real.log x + p * Real.log L := by
        rw [Real.log_div (ne_of_gt hxpos) (ne_of_gt hP.L_pos)]; ring
      have hpos_diff : 0 < x ^ β - p * Real.log (x / L) := by linarith
      linarith
    calc xLevel α β ρ p L Λ t
        ≤ (Real.log (cL β p L / y) +
            (p / β + γ) * Real.log (Real.log (Real.exp (L ^ β) / y))) ^ (1 / β) := (hInv y hy).2
      _ ≤ (A_up * t ^ (1 / (α + 1))) ^ (1 / β) :=
          Real.rpow_le_rpow (le_of_lt hbase_pos) hRHS_base (le_of_lt (one_div_pos.mpr hP.beta_pos))
      _ = A_up ^ (1 / β) * t ^ (1 / (β * (α + 1))) := by
          rw [Real.mul_rpow (le_of_lt hA_up_pos) (Real.rpow_nonneg (le_of_lt ht_pos) _),
            ← Real.rpow_mul (le_of_lt ht_pos),
            show 1 / (α + 1) * (1 / β) = 1 / (β * (α + 1)) by field_simp]

/-- Strict antitonicity of `Λ ↦ xLevel α β ρ p L Λ t` on `(0, 2]` for `t ≥ tStar α r`. -/
theorem strictAntiOn_xLevel {α β r ρ p L t : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (ht : tStar α r ≤ t) : StrictAntiOn (fun Λ ↦ xLevel α β ρ p L Λ t) (Set.Ioc (0 : ℝ) 2) := by
  intro Λ₁ hΛ₁ Λ₂ hΛ₂ hlt
  have ha1 : 0 < α + 1 := by linarith [hP.alpha_pos]
  have hy₁ := yLevel_mem_Ioo hP hΛ₁ ht
  have hy₂ := yLevel_mem_Ioo hP hΛ₂ ht
  have hlog_sub : 1 - Real.log Λ₂ < 1 - Real.log Λ₁ :=
    sub_lt_sub_left (Real.log_lt_log hΛ₁.1 hlt) 1
  have hrpow1 : (1 - Real.log Λ₂) ^ (α + 1) < (1 - Real.log Λ₁) ^ (α + 1) :=
    Real.rpow_lt_rpow (le_of_lt (one_sub_log_pos_of_le_two hΛ₂.1 hΛ₂.2)) hlog_sub ha1
  have hbase₂ : 0 < ρ * (α + 1) * t + (1 - Real.log Λ₂) ^ (α + 1) := by
    linarith [rho_mul_t_ge_one hP ht,
      Real.rpow_pos_of_pos (one_sub_log_pos_of_le_two hΛ₂.1 hΛ₂.2) (α + 1)]
  have hbase_lt : ρ * (α + 1) * t + (1 - Real.log Λ₂) ^ (α + 1) <
      ρ * (α + 1) * t + (1 - Real.log Λ₁) ^ (α + 1) := by linarith
  have hrpow2 := Real.rpow_lt_rpow (le_of_lt hbase₂) hbase_lt (one_div_pos.mpr ha1)
  exact strictAntiOn_v0Inv hP.beta_pos hP.L_pos hP.p_le_beta_L ⟨hy₁.1, le_of_lt hy₁.2⟩
    ⟨hy₂.1, le_of_lt hy₂.2⟩ (Real.exp_lt_exp.mpr (by linarith))

/-- Level-separation lower bound
`c * t ^ (1 / (β * (α + 1)) - 1) ≤ xLevel α β ρ p L Λ₁ t - xLevel α β ρ p L Λ₂ t` for
`0 < Λ₁ < Λ₂ ≤ 2` and `t ≥ tStar α r`. -/
theorem xLevel_sub_lower {α β r ρ p L Λ₁ Λ₂ : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (hΛ₁ : 0 < Λ₁) (hΛ₁₂ : Λ₁ < Λ₂) (hΛ₂ : Λ₂ ≤ 2) :
    ∃ c > 0, ∀ t ≥ tStar α r,
      c * t ^ (1 / (β * (α + 1)) - 1) ≤ xLevel α β ρ p L Λ₁ t - xLevel α β ρ p L Λ₂ t := by
  have ha1 : 0 < α + 1 := by linarith [hP.alpha_pos]
  have ht0_pos := tStar_pos hP.alpha_pos hP.r_pos
  have h1_mem : Λ₁ ∈ Set.Ioc (0 : ℝ) 2 := ⟨hΛ₁, le_trans (le_of_lt hΛ₁₂) hΛ₂⟩
  have h2_mem : Λ₂ ∈ Set.Ioc (0 : ℝ) 2 := ⟨lt_trans hΛ₁ hΛ₁₂, hΛ₂⟩
  rcases xLevel_asymptotic hP h2_mem with ⟨c₂, hc₂, _, _, hAsym₂⟩
  have h1log₁ := one_sub_log_pos_of_le_two h1_mem.1 h1_mem.2
  have h1log₂ := one_sub_log_pos_of_le_two h2_mem.1 h2_mem.2
  have hlog_sub : 1 - Real.log Λ₂ < 1 - Real.log Λ₁ :=
    sub_lt_sub_left (Real.log_lt_log hΛ₁ hΛ₁₂) 1
  let Δ : ℝ := (1 - Real.log Λ₁) ^ (α + 1) - (1 - Real.log Λ₂) ^ (α + 1)
  have hΔ_pos : 0 < Δ := sub_pos.mpr (Real.rpow_lt_rpow (le_of_lt h1log₂) hlog_sub ha1)
  let K₁ : ℝ := ρ * (α + 1) + (1 - Real.log Λ₁) ^ (α + 1) / tStar α r
  have hK₁_pos : 0 < K₁ := add_pos (mul_pos hP.rho_pos ha1)
    (div_pos (Real.rpow_pos_of_pos h1log₁ (α + 1)) ht0_pos)
  let c : ℝ := Δ / ((α + 1) * β * K₁ ^ (α / (α + 1)) * c₂ ^ (β - 1))
  refine ⟨c, div_pos hΔ_pos (mul_pos (mul_pos (mul_pos ha1 hP.beta_pos)
    (Real.rpow_pos_of_pos hK₁_pos _)) (Real.rpow_pos_of_pos hc₂ _)), fun t ht ↦ ?_⟩
  have ht_pos := lt_of_lt_of_le ht0_pos ht
  set x₁ := xLevel α β ρ p L Λ₁ t
  set x₂ := xLevel α β ρ p L Λ₂ t
  have hx₂L : L < x₂ := L_lt_xLevel hP h2_mem ht
  have hx₂₁ : x₂ < x₁ := strictAntiOn_xLevel hP ht h1_mem h2_mem hΛ₁₂
  let G : ℝ → ℝ := fun z ↦ (1 + phi0 β p L z) ^ (α + 1)
  have hG_diff : G x₁ - G x₂ = Δ := by
    dsimp [G, Δ]; rw [one_add_phi0_eq, one_add_phi0_eq,
      one_sub_log_v0_xLevel_rpow hP h1_mem ht, one_sub_log_v0_xLevel_rpow hP h2_mem ht]; ring
  have hG_deriv : ∀ z ∈ Set.Ioo x₂ x₁,
      HasDerivAt G ((α + 1) * (1 + phi0 β p L z) ^ α * deriv (phi0 β p L) z) z := fun z hz ↦ by
    have hzL := lt_trans hx₂L hz.1
    have hd1 : HasDerivAt (fun u ↦ 1 + phi0 β p L u) (deriv (phi0 β p L) z) z := by
      simpa [deriv_phi0_eq hP.L_pos hzL] using
        (hasDerivAt_phi0 (β := β) (p := p) hP.L_pos hzL).const_add 1
    simpa [G, add_sub_cancel_right, mul_comm, mul_left_comm, mul_assoc] using
      hd1.rpow_const (p := α + 1) (Or.inl (ne_of_gt
        (one_add_phi0_pos hP.beta_pos hP.L_pos hP.p_le_beta_L z)))
  have hG_cont : ContinuousOn G (Set.Icc x₂ x₁) := fun z _ ↦ by
    have hc_phi : ContinuousAt (fun u ↦ 1 + phi0 β p L u) z :=
      continuousAt_const.add ((ContinuousAt.comp (g := Real.log) (f := v0 β p L)
        (Real.continuousAt_log (ne_of_gt (v0_pos hP.L_pos z)))
        (continuous_v0 hP.L_pos).continuousAt).neg)
    exact (ContinuousAt.comp (g := fun w ↦ w ^ (α + 1)) (f := fun u ↦ 1 + phi0 β p L u)
      (Real.continuousAt_rpow_const _ (α + 1) (Or.inl (ne_of_gt
        (one_add_phi0_pos hP.beta_pos hP.L_pos hP.p_le_beta_L z)))) hc_phi).continuousWithinAt
  rcases exists_hasDerivAt_eq_slope G
      (fun z ↦ (α + 1) * (1 + phi0 β p L z) ^ α * deriv (phi0 β p L) z)
      hx₂₁ hG_cont hG_deriv with ⟨ξ, hξ, hslope⟩
  have hξL := lt_trans hx₂L hξ.1
  have h1phi_ξ : 1 + phi0 β p L ξ ≤ 1 + phi0 β p L x₁ := by
    linarith [(strictMonoOn_phi0 hP.beta_pos hP.L_pos hP.p_le_beta_L).monotoneOn
      (le_of_lt hξL) (le_of_lt (lt_trans hξL hξ.2)) (le_of_lt hξ.2)]
  have h1phi_x₁_le : 1 + phi0 β p L x₁ ≤ (K₁ * t) ^ (1 / (α + 1)) := by
    have hpow_eq : (1 + phi0 β p L x₁) ^ (α + 1) =
        ρ * (α + 1) * t + (1 - Real.log Λ₁) ^ (α + 1) := by
      rw [one_add_phi0_eq]; exact one_sub_log_v0_xLevel_rpow hP h1_mem ht
    have hle_Kt : ρ * (α + 1) * t + (1 - Real.log Λ₁) ^ (α + 1) ≤ K₁ * t := by
      have hdiv : (1 - Real.log Λ₁) ^ (α + 1) ≤ (1 - Real.log Λ₁) ^ (α + 1) / tStar α r * t := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ht0_pos]
        exact mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg (le_of_lt h1log₁) _)
      dsimp [K₁]; linarith
    calc 1 + phi0 β p L x₁
        = ((1 + phi0 β p L x₁) ^ (α + 1)) ^ (1 / (α + 1)) := by
          rw [← Real.rpow_mul (le_of_lt (one_add_phi0_pos hP.beta_pos hP.L_pos hP.p_le_beta_L x₁)),
            mul_one_div_cancel (ne_of_gt ha1), Real.rpow_one]
      _ ≤ (K₁ * t) ^ (1 / (α + 1)) := by
          rw [hpow_eq]; exact Real.rpow_le_rpow (add_nonneg (mul_nonneg (mul_nonneg
            (le_of_lt hP.rho_pos) (le_of_lt ha1)) (le_of_lt ht_pos))
            (Real.rpow_nonneg (le_of_lt h1log₁) _)) hle_Kt (le_of_lt (one_div_pos.mpr ha1))
  have hphi_pow_le : (1 + phi0 β p L ξ) ^ α ≤ K₁ ^ (α / (α + 1)) * t ^ (α / (α + 1)) := by
    calc (1 + phi0 β p L ξ) ^ α
        ≤ ((K₁ * t) ^ (1 / (α + 1))) ^ α := Real.rpow_le_rpow
          (le_of_lt (one_add_phi0_pos hP.beta_pos hP.L_pos hP.p_le_beta_L ξ))
          (le_trans h1phi_ξ h1phi_x₁_le) (le_of_lt hP.alpha_pos)
      _ = K₁ ^ (α / (α + 1)) * t ^ (α / (α + 1)) := by
          rw [← Real.rpow_mul (le_of_lt (mul_pos hK₁_pos ht_pos)), one_div_mul_eq_div,
            Real.mul_rpow (le_of_lt hK₁_pos) (le_of_lt ht_pos)]
  have hdphi_le : deriv (phi0 β p L) ξ ≤ β * c₂ ^ (β - 1) * t ^ ((β - 1) / (β * (α + 1))) := by
    rw [deriv_phi0_eq hP.L_pos hξL]
    have h2 : ξ ^ (β - 1) ≤ (c₂ * t ^ (1 / (β * (α + 1)))) ^ (β - 1) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hc₂ (Real.rpow_pos_of_pos ht_pos _))
        (le_trans (hAsym₂ t ht).1 (le_of_lt hξ.1)) (le_of_lt (sub_neg.mpr hP.beta_lt_one))
    have h3 : (c₂ * t ^ (1 / (β * (α + 1)))) ^ (β - 1) =
        c₂ ^ (β - 1) * t ^ ((β - 1) / (β * (α + 1))) := by
      rw [Real.mul_rpow (le_of_lt hc₂) (Real.rpow_nonneg (le_of_lt ht_pos) _),
        ← Real.rpow_mul (le_of_lt ht_pos), one_div_mul_eq_div]
    calc β * ξ ^ (β - 1) - p * ξ ^ (-1 : ℝ) ≤ β * ξ ^ (β - 1) := by
          linarith [mul_pos hP.p_pos (Real.rpow_pos_of_pos (lt_trans hP.L_pos hξL) (-1 : ℝ))]
      _ ≤ β * (c₂ ^ (β - 1) * t ^ ((β - 1) / (β * (α + 1)))) := by
          rw [← h3]; exact mul_le_mul_of_nonneg_left h2 (le_of_lt hP.beta_pos)
      _ = β * c₂ ^ (β - 1) * t ^ ((β - 1) / (β * (α + 1))) := by ring
  have hdG_le : (α + 1) * (1 + phi0 β p L ξ) ^ α * deriv (phi0 β p L) ξ ≤
      ((α + 1) * β * K₁ ^ (α / (α + 1)) * c₂ ^ (β - 1)) * t ^ (1 - 1 / (β * (α + 1))) := by
    have hmul := mul_le_mul hphi_pow_le hdphi_le
      (le_of_lt (deriv_phi0_pos hP.beta_pos hP.L_pos hP.p_le_beta_L hξL))
      (mul_nonneg (Real.rpow_nonneg (le_of_lt hK₁_pos) _) (Real.rpow_nonneg (le_of_lt ht_pos) _))
    have hexp_eq : α / (α + 1) + (β - 1) / (β * (α + 1)) = 1 - 1 / (β * (α + 1)) := by
      field_simp [ne_of_gt hP.beta_pos, ne_of_gt ha1]; ring
    calc (α + 1) * (1 + phi0 β p L ξ) ^ α * deriv (phi0 β p L) ξ
        = (α + 1) * ((1 + phi0 β p L ξ) ^ α * deriv (phi0 β p L) ξ) := by ring
      _ ≤ (α + 1) * ((K₁ ^ (α / (α + 1)) * t ^ (α / (α + 1))) *
            (β * c₂ ^ (β - 1) * t ^ ((β - 1) / (β * (α + 1))))) :=
          mul_le_mul_of_nonneg_left hmul (le_of_lt ha1)
      _ = ((α + 1) * β * K₁ ^ (α / (α + 1)) * c₂ ^ (β - 1)) *
            (t ^ (α / (α + 1)) * t ^ ((β - 1) / (β * (α + 1)))) := by ring
      _ = ((α + 1) * β * K₁ ^ (α / (α + 1)) * c₂ ^ (β - 1)) * t ^ (1 - 1 / (β * (α + 1))) := by
          rw [← Real.rpow_add ht_pos, hexp_eq]
  have hΔ_le : Δ ≤ (x₁ - x₂) *
      (((α + 1) * β * K₁ ^ (α / (α + 1)) * c₂ ^ (β - 1)) * t ^ (1 - 1 / (β * (α + 1)))) := by
    rw [show Δ = (x₁ - x₂) * ((α + 1) * (1 + phi0 β p L ξ) ^ α * deriv (phi0 β p L) ξ) by
      rw [← hG_diff, hslope, mul_div_cancel₀ _ (ne_of_gt (sub_pos.mpr hx₂₁))]]
    exact mul_le_mul_of_nonneg_left hdG_le (le_of_lt (sub_pos.mpr hx₂₁))
  have hden_pos :
      0 < ((α + 1) * β * K₁ ^ (α / (α + 1)) * c₂ ^ (β - 1)) * t ^ (1 - 1 / (β * (α + 1))) :=
    mul_pos (mul_pos (mul_pos (mul_pos ha1 hP.beta_pos)
      (Real.rpow_pos_of_pos hK₁_pos _)) (Real.rpow_pos_of_pos hc₂ _))
      (Real.rpow_pos_of_pos ht_pos _)
  refine le_of_eq_of_le ?_ ((div_le_iff₀ hden_pos).mpr hΔ_le)
  rw [div_mul_eq_div_div Δ _ (t ^ _), div_eq_mul_inv _ (t ^ _),
    ← Real.rpow_neg (le_of_lt ht_pos),
    show -(1 - 1 / (β * (α + 1))) = 1 / (β * (α + 1)) - 1 by ring]

end Papers.arxiv_2412_06505.AlgUpper

end
