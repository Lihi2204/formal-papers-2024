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

public import Papers.arxiv_2412_06505.ExpUpperODE

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2412_06505.Preliminaries

/-!
# Exponential Acceleration Upper-Bound Derivative, Convexity, and Shift Estimates

Formalizes the temporal and spatial derivatives, spatial convexity and log-convexity, uniform
derivative bounds, and multiplicative shift estimates for the exponential-acceleration upper-bound
ODE profile `ψ(t, x)` from Section 4.1.1 (lines 1807–1844) and Appendix B.1 (lines 3234–3387) of
`main-arxiv.tex` (`arXiv:2412.06505v1`).

## Main declarations

* `Papers.«arxiv-2412.06505».ExpUpper.hasDerivAt_psi_t`,
  `Papers.«arxiv-2412.06505».ExpUpper.deriv_psi_t`,
  `Papers.«arxiv-2412.06505».ExpUpper.not_exists_deriv_psi_t_ge_of_p_eq_zero`: exact temporal
  derivative of
  `ψ` and counterexample showing that strict positivity `0 < p` is required for `\eqref{naemt}`.
* `Papers.«arxiv-2412.06505».ExpUpper.hasDerivAt_psi_x`,
  `Papers.«arxiv-2412.06505».ExpUpper.deriv_psi_x`,
  `Papers.«arxiv-2412.06505».ExpUpper.hasDerivAt_deriv_log_psi`,
  `Papers.«arxiv-2412.06505».ExpUpper.deriv2_log_psi_nonneg`,
  `Papers.«arxiv-2412.06505».ExpUpper.hasDerivAt_psi_xx`,
  `Papers.«arxiv-2412.06505».ExpUpper.deriv2_psi_x`:
  first and second spatial derivatives of `ψ` and `ln ψ`.
* `Papers.«arxiv-2412.06505».ExpUpper.convexOn_psi_x`,
  `Papers.«arxiv-2412.06505».ExpUpper.logConvexOn_psi_x`,
  `Papers.«arxiv-2412.06505».ExpUpper.deriv_psi_t_ge`,
  `Papers.«arxiv-2412.06505».ExpUpper.deriv_psi_x_bounds`,
  `Papers.«arxiv-2412.06505».ExpUpper.deriv2_psi_x_bounds`,
  `Papers.«arxiv-2412.06505».ExpUpper.exists_psi_deriv_bounds`: spatial convexity, spatial
  log-convexity,
  and uniform bounds on `∂_t ψ`, `∂_x ψ`, and `∂_xx ψ`.
* `Papers.«arxiv-2412.06505».ExpUpper.tDag`,
  `Papers.«arxiv-2412.06505».ExpUpper.one_sub_log_psi_mul_one_sub_div_ge`,
  `Papers.«arxiv-2412.06505».ExpUpper.psi_mul_one_sub_div_le_exp_sq`,
  `Papers.«arxiv-2412.06505».ExpUpper.psi_mul_one_sub_div_le_exp`,
  `Papers.«arxiv-2412.06505».ExpUpper.exists_psi_shift_bounds`: threshold time `t†` and
  multiplicative shift
  bounds for `1 - ln ψ` and `ψ`.

## Source correspondence

* Lemma `\ref{esuble1}` (`lines 1807–1825`; proof in Appendix B.1, `lines 3235–3317`):
  `hasDerivAt_psi_t`, `deriv_psi_t`, `hasDerivAt_psi_x` (`\eqref{esubpsix}`),
  `hasDerivAt_psi_xx` (`\eqref{esubpsixx}`), `hasDerivAt_deriv_log_psi`,
  `deriv2_log_psi_nonneg`, `convexOn_psi_x`, `logConvexOn_psi_x`,
  `deriv_psi_t_ge` (`\eqref{naemt}`), `deriv_psi_x_bounds` (`\eqref{naemx}`),
  `deriv2_psi_x_bounds` (`\eqref{epubwxxe}`), `exists_psi_deriv_bounds`,
  `not_exists_deriv_psi_t_ge_of_p_eq_zero`.
* Lemma `\ref{lee2}` (`lines 1827–1843`; proof in Appendix B.1, `lines 3320–3386`):
  `tDag`, `one_sub_log_psi_mul_one_sub_div_ge`, `psi_mul_one_sub_div_le_exp_sq`,
  `psi_mul_one_sub_div_le_exp`, `exists_psi_shift_bounds`.

## Formalization Notes

1. Section 4.1.1 (line 1781) states `p ≥ 0` before `\label{epubpk}` fixes `p = 1/(α+1) > 0`. At
   `p = 0`, `1 + κ t^p` is constant so `\eqref{naemt}` fails for all `γ₁ > 0`
   (`not_exists_deriv_psi_t_ge_of_p_eq_zero`). Requiring `0 < p` establishes `\eqref{naemt}`.
2. `\label{lee2}` (line 1839 vs. lines 2017 and 3382): Appendix B.1 proves the sharper `z²`
   remainder inside the exponential (`psi_mul_one_sub_div_le_exp_sq`), implying the printed `z`
   bound on `0 < z < 1/2` (`psi_mul_one_sub_div_le_exp`).
-/

public section

namespace Papers.arxiv_2412_06505.ExpUpper

open Set Filter
open scoped Topology

/-! ### Section 1: Elementary analytic helpers -/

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

private lemma neg_log_one_sub_le_two_mul {z : ℝ} (hz0 : 0 ≤ z) (hzhalf : z ≤ 1 / 2) :
    -Real.log (1 - z) ≤ 2 * z := by
  have h1z_pos : 0 < 1 - z := by linarith
  rw [show -Real.log (1 - z) = Real.log (1 - z)⁻¹ by rw [Real.log_inv]]
  calc Real.log (1 - z)⁻¹ ≤ (1 - z)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1z_pos)
    _ = z / (1 - z) := by field_simp; ring
    _ ≤ 2 * z := (div_le_iff₀ h1z_pos).mpr (by nlinarith)

/-! ### Section 2: Temporal derivative of `ψ` and `p = 0` counterexample -/

/-- Exact partial derivative of `ψ` with respect to `t` for `t ≥ t⋆` and `x ≥ x_Λ(t)`
with `Λ ∈ (0, 2]`. -/
theorem hasDerivAt_psi_t {α r s p q κ L Λ t x : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (hΛ : Λ ∈ Ioc 0 2)
    (ht : tStar α r ≤ t) (hx : xLevel α r s p q κ L Λ t ≤ x) :
    HasDerivAt (fun τ ↦ psi α r s p q κ L τ x)
      (psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α *
        ((1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α *
          (p * κ * t ^ (p - 1) / (1 + κ * t ^ p)) + r)) t := by
  have hα := h.alpha_pos; have hr := h.r_pos; have hκ := h.kappa_pos
  have ht_pos : 0 < t := (tStar_pos hα hr).trans_le ht
  have hΛe := one_sub_log_pos_of_le_two hΛ.1 hΛ.2
  have hrad := psiRadicand_pos_of_xLevel_le h hΛ ht hx
  have hrad_pos : 0 < (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (α + 1) -
      r * (α + 1) * t := (Real.rpow_pos_of_pos hΛe _).trans_le hrad.2
  have hv_pos : 0 < v0 s q L x := v0_pos h.one_lt_L x
  have h1kt_pos : 0 < 1 + κ * t ^ p := by linarith [mul_pos hκ (Real.rpow_pos_of_pos ht_pos p)]
  have hd_1kt : HasDerivAt (fun τ ↦ 1 + κ * τ ^ p) (p * κ * t ^ (p - 1)) t := by
    refine ((((hasDerivAt_id t).rpow_const (p := p) (Or.inl ht_pos.ne')).const_mul κ).const_add
      1).congr_deriv ?_
    simp only [id_eq]; ring
  have hd_phi : HasDerivAt (fun τ ↦ 1 - Real.log ((1 + κ * τ ^ p) * v0 s q L x))
      (-(p * κ * t ^ (p - 1) / (1 + κ * t ^ p))) t := by
    refine ((hd_1kt.mul_const (v0 s q L x)).log
      (mul_v0_pos_of_xLevel_le h ht).ne' |>.const_sub 1).congr_deriv ?_
    have hv_ne : v0 s q L x ≠ 0 := hv_pos.ne'; have h1kt_ne : 1 + κ * t ^ p ≠ 0 := h1kt_pos.ne'
    field_simp
  have hd_rad : HasDerivAt
      (fun τ ↦ (1 - Real.log ((1 + κ * τ ^ p) * v0 s q L x)) ^ (α + 1) - r * (α + 1) * τ)
      (-((α + 1) * ((1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α *
        (p * κ * t ^ (p - 1) / (1 + κ * t ^ p)) + r))) t := by
    have hd_p := hd_phi.rpow_const (p := α + 1) (Or.inl hrad.1.ne')
    have hd_rt : HasDerivAt (fun τ ↦ r * (α + 1) * τ) (r * (α + 1)) t := by
      simpa using (hasDerivAt_id t).const_mul (r * (α + 1))
    refine (hd_p.sub hd_rt).congr_deriv ?_; simp only [add_sub_cancel_right]; ring
  have hd_sc : HasDerivAt
      (fun τ ↦ ((1 - Real.log ((1 + κ * τ ^ p) * v0 s q L x)) ^ (α + 1) -
        r * (α + 1) * τ) ^ (1 / (α + 1)))
      (-(1 - Real.log (psi α r s p q κ L t x)) ^ (-α) *
        ((1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α *
          (p * κ * t ^ (p - 1) / (1 + κ * t ^ p)) + r)) t := by
    refine (hd_rad.rpow_const (p := 1 / (α + 1)) (Or.inl hrad_pos.ne')).congr_deriv ?_
    have hα1 : α + 1 ≠ 0 := by linarith
    have hexp : 1 / (α + 1) - 1 = -α / (α + 1) := by field_simp; ring
    have hsc_pow : ((1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (α + 1) -
        r * (α + 1) * t) ^ (1 / (α + 1) - 1) =
        (1 - Real.log (psi α r s p q κ L t x)) ^ (-α) := by
      rw [one_sub_log_psi_eq, hexp, show -α / (α + 1) = (1 / (α + 1)) * (-α) by field_simp,
        Real.rpow_mul hrad_pos.le]
    rw [hsc_pow]; field_simp
  have hfn : (fun τ ↦ psi α r s p q κ L τ x) =
      fun τ ↦ Real.exp (1 - ((1 - Real.log ((1 + κ * τ ^ p) * v0 s q L x)) ^ (α + 1) -
        r * (α + 1) * τ) ^ (1 / (α + 1))) := by
    ext τ; exact psi_def α r s p q κ L τ x
  rw [hfn]
  refine ((hd_sc.const_sub 1).exp).congr_deriv ?_
  rw [← psi_def, Real.rpow_neg (by linarith [hΛe, one_sub_log_psi_ge_of_xLevel_le h hΛ ht hx])]
  ring

/-- Formula for `deriv (fun τ ↦ ψ(τ, x)) t` on `[t⋆, ∞) × [x_Λ(t), ∞)` with `Λ ∈ (0, 2]`. -/
theorem deriv_psi_t {α r s p q κ L Λ t x : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (hΛ : Λ ∈ Ioc 0 2)
    (ht : tStar α r ≤ t) (hx : xLevel α r s p q κ L Λ t ≤ x) :
    deriv (fun τ ↦ psi α r s p q κ L τ x) t =
      psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α *
        ((1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α *
          (p * κ * t ^ (p - 1) / (1 + κ * t ^ p)) + r) :=
  (hasDerivAt_psi_t h hΛ ht hx).deriv

/-- Counterexample at `p = 0`: for any admissible parameters `(α, r, s, q, κ, L)` and `Λ ∈ (0, 2]`,
`1 + κ t^0 = 1 + κ` is time-independent, so `∂_t ψ = r ψ / (1 - ln ψ)^α` and no positive constant
`γ₁ > 0` can satisfy `(γ₁ t^(-1 / (α + 1)) + r) ψ / (1 - ln ψ)^α ≤ ∂_t ψ` for large `t`. -/
theorem not_exists_deriv_psi_t_ge_of_p_eq_zero {α r s q κ L Λ : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (hq : 0 < q)
    (hκ : Real.exp 1 ≤ κ) (hL : Real.exp 2 ≤ L) (hqL : 2 * q ≤ s * Real.log L)
    (hΛ : Λ ∈ Ioc 0 2) :
    ¬∃ t₀ > tStar α r, ∃ γ₁ > 0, ∀ t ≥ t₀, ∀ x ≥ xLevel α r s 0 q κ L Λ t,
      (γ₁ * t ^ (-1 / (α + 1)) + r) *
          (psi α r s 0 q κ L t x / (1 - Real.log (psi α r s 0 q κ L t x)) ^ α) ≤
        deriv (fun τ ↦ psi α r s 0 q κ L τ x) t := by
  rintro ⟨t₀, ht₀, γ₁, hγ₁, hBound⟩
  have hκ_pos : 0 < κ := (Real.exp_pos 1).trans_le hκ
  have ht_pos : 0 < t₀ := (tStar_pos hα hr).trans ht₀
  have hΛe : 0 < 1 - Real.log Λ := one_sub_log_pos_of_le_two hΛ.1 hΛ.2
  have hα1_ne : α + 1 ≠ 0 := by linarith
  set x := xLevel α r s 0 q κ L Λ t₀
  set B := r * (α + 1) * t₀ + (1 - Real.log Λ) ^ (α + 1)
  have hB_gt1 : 1 < B := by
    dsimp [B]; linarith [one_le_r_mul_t hα hr ht₀.le, Real.rpow_pos_of_pos hΛe (α + 1)]
  set y := (1 + κ)⁻¹ * Real.exp (1 - B ^ (1 / (α + 1)))
  have hy_mem : y ∈ Ioo 0 1 := by
    have hrp : 1 < B ^ (1 / (α + 1)) := Real.one_lt_rpow hB_gt1 (div_pos one_pos (by linarith))
    have hexp : Real.exp (1 - B ^ (1 / (α + 1))) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    refine ⟨by dsimp [y]; positivity, ?_⟩
    calc (1 + κ)⁻¹ * Real.exp (1 - B ^ (1 / (α + 1)))
        < 1 * 1 := mul_lt_mul'' (inv_lt_one_of_one_lt₀ (by linarith)) hexp
          (by positivity) (Real.exp_pos _).le
      _ = 1 := one_mul 1
  have hvx : v0 s q L x = y := by
    dsimp [x, y, B]
    rw [xLevel_def, Real.rpow_zero, mul_one]
    exact v0_v0Inv hs hq hL hqL ⟨hy_mem.1, hy_mem.2.le⟩
  set C := (1 - Real.log ((1 + κ) * v0 s q L x)) ^ (α + 1)
  have hC_eq : C = B := by
    dsimp [C]; rw [hvx]; dsimp [y]
    have h1k_ne : 1 + κ ≠ 0 := by linarith
    rw [← mul_assoc, mul_inv_cancel₀ h1k_ne, one_mul, Real.log_exp, sub_sub_cancel,
      ← Real.rpow_mul (zero_lt_one.trans hB_gt1).le, one_div_mul_cancel hα1_ne, Real.rpow_one]
  have hrad_eq : C - r * (α + 1) * t₀ = (1 - Real.log Λ) ^ (α + 1) := by
    rw [hC_eq]; dsimp [B]; ring
  have hrad_pos : 0 < C - r * (α + 1) * t₀ := hrad_eq ▸ Real.rpow_pos_of_pos hΛe (α + 1)
  have hpsi_fn : (fun τ ↦ psi α r s 0 q κ L τ x) =
      fun τ ↦ Real.exp (1 - (C - r * (α + 1) * τ) ^ (1 / (α + 1))) := by
    ext τ; rw [psi_def, Real.rpow_zero, mul_one]
  have h1log_psi : 1 - Real.log (psi α r s 0 q κ L t₀ x) = 1 - Real.log Λ := by
    rw [one_sub_log_psi_eq, Real.rpow_zero, mul_one, show (1 - Real.log ((1 + κ) * v0 s q L x)) ^
      (α + 1) - r * (α + 1) * t₀ = (1 - Real.log Λ) ^ (α + 1) from hrad_eq,
      ← Real.rpow_mul hΛe.le, mul_one_div_cancel hα1_ne, Real.rpow_one]
  have hd_psi : HasDerivAt (fun τ ↦ psi α r s 0 q κ L τ x)
      (r * (psi α r s 0 q κ L t₀ x / (1 - Real.log (psi α r s 0 q κ L t₀ x)) ^ α)) t₀ := by
    rw [hpsi_fn]
    have hd_lin : HasDerivAt (fun τ ↦ C - r * (α + 1) * τ) (-(r * (α + 1))) t₀ := by
      simpa using ((hasDerivAt_id t₀).const_mul (r * (α + 1))).const_sub C
    have hd_sc := ((hd_lin.rpow_const (p := 1 / (α + 1)) (Or.inl hrad_pos.ne')).const_sub 1).exp
    refine hd_sc.congr_deriv ?_
    have hexp : 1 / (α + 1) - 1 = (1 / (α + 1)) * (-α) := by field_simp; ring
    have hpow : (C - r * (α + 1) * t₀) ^ (1 / (α + 1) - 1) =
        (1 - Real.log (psi α r s 0 q κ L t₀ x)) ^ (-α) := by
      rw [hrad_eq, h1log_psi, hexp, Real.rpow_mul (Real.rpow_pos_of_pos hΛe _).le,
        ← Real.rpow_mul hΛe.le, mul_one_div_cancel hα1_ne, Real.rpow_one]
    have hpsi_val : Real.exp (1 - (C - r * (α + 1) * t₀) ^ (1 / (α + 1))) =
        psi α r s 0 q κ L t₀ x := by
      simpa using (congr_fun hpsi_fn t₀).symm
    rw [hpsi_val, hpow, Real.rpow_neg (by linarith [h1log_psi])]
    field_simp
  have hspec := hBound t₀ le_rfl x le_rfl
  rw [hd_psi.deriv] at hspec
  have hfac_pos : 0 < psi α r s 0 q κ L t₀ x / (1 - Real.log (psi α r s 0 q κ L t₀ x)) ^ α := by
    rw [h1log_psi]; exact div_pos psi_pos_of_xLevel_le (Real.rpow_pos_of_pos hΛe α)
  have hterm_pos : 0 < γ₁ * t₀ ^ (-1 / (α + 1)) :=
    mul_pos hγ₁ (Real.rpow_pos_of_pos ht_pos _)
  nlinarith

/-! ### Section 3: First and second spatial derivatives, convexity, and log-convexity -/

private lemma hasDerivAt_one_sub_log_psi_x_of_pos {α r s p q κ L t x : ℝ}
    (hα : 0 < α) (hL1 : 1 < L) (h1kt : 0 < 1 + κ * t ^ p) (hx : L < x)
    (hP : 0 < 1 - Real.log ((1 + κ * t ^ p) * v0 s q L x))
    (hrad : 0 < (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (α + 1) - r * (α + 1) * t) :
    HasDerivAt (fun z ↦ 1 - Real.log (psi α r s p q κ L t z))
      (-(1 - Real.log (psi α r s p q κ L t x)) ^ (-α) *
        (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α *
        (deriv (v0 s q L) x / v0 s q L x)) x := by
  have hv_pos : 0 < v0 s q L x := v0_pos hL1 x
  have hd_v0 : HasDerivAt (v0 s q L) (deriv (v0 s q L) x) x :=
    (hasDerivAt_v0 hL1 hx).deriv ▸ hasDerivAt_v0 hL1 hx
  have hd_phi : HasDerivAt (fun z ↦ 1 - Real.log ((1 + κ * t ^ p) * v0 s q L z))
      (-(deriv (v0 s q L) x / v0 s q L x)) x := by
    have hd_log := (hd_v0.const_mul (1 + κ * t ^ p)).log (mul_pos h1kt hv_pos).ne'
    refine (hd_log.const_sub 1).congr_deriv ?_
    have h1kt_ne : 1 + κ * t ^ p ≠ 0 := h1kt.ne'; have hv_ne : v0 s q L x ≠ 0 := hv_pos.ne'
    field_simp
  have hd_rad : HasDerivAt
      (fun z ↦ (1 - Real.log ((1 + κ * t ^ p) * v0 s q L z)) ^ (α + 1) - r * (α + 1) * t)
      (-((α + 1) * (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α *
        (deriv (v0 s q L) x / v0 s q L x))) x := by
    refine ((hd_phi.rpow_const (p := α + 1) (Or.inl hP.ne')).sub_const _).congr_deriv ?_
    simp only [add_sub_cancel_right]; ring
  have hfn : (fun z ↦ 1 - Real.log (psi α r s p q κ L t z)) =
      fun z ↦ ((1 - Real.log ((1 + κ * t ^ p) * v0 s q L z)) ^ (α + 1) -
        r * (α + 1) * t) ^ (1 / (α + 1)) := by
    ext z; exact one_sub_log_psi_eq
  rw [hfn]
  refine (hd_rad.rpow_const (p := 1 / (α + 1)) (Or.inl hrad.ne')).congr_deriv ?_
  have hα1 : α + 1 ≠ 0 := by linarith
  have hexp : 1 / (α + 1) - 1 = (1 / (α + 1)) * (-α) := by field_simp; ring
  have hsc_pow : ((1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (α + 1) -
      r * (α + 1) * t) ^ (1 / (α + 1) - 1) =
      (1 - Real.log (psi α r s p q κ L t x)) ^ (-α) := by
    rw [one_sub_log_psi_eq, hexp, Real.rpow_mul hrad.le]
  rw [hsc_pow]; field_simp

private lemma hasDerivAt_psi_x_of_pos {α r s p q κ L t x : ℝ}
    (hα : 0 < α) (hL1 : 1 < L) (h1kt : 0 < 1 + κ * t ^ p) (hx : L < x)
    (hP : 0 < 1 - Real.log ((1 + κ * t ^ p) * v0 s q L x))
    (hrad : 0 < (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (α + 1) - r * (α + 1) * t) :
    HasDerivAt (fun z ↦ psi α r s p q κ L t z)
      (psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α *
        (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α *
        (deriv (v0 s q L) x / v0 s q L x)) x := by
  have hd_S := hasDerivAt_one_sub_log_psi_x_of_pos hα hL1 h1kt hx hP hrad (r := r)
  have hfn : (fun z ↦ psi α r s p q κ L t z) =
      fun z ↦ Real.exp (1 - (1 - Real.log (psi α r s p q κ L t z))) := by
    ext z; rw [one_sub_log_psi_eq, ← psi_def]
  have h1log_pos : 0 < 1 - Real.log (psi α r s p q κ L t x) := by
    rw [one_sub_log_psi_eq]; exact Real.rpow_pos_of_pos hrad _
  nth_rw 1 [hfn]
  refine ((hd_S.const_sub 1).exp).congr_deriv ?_
  rw [one_sub_log_psi_eq, ← psi_def, ← one_sub_log_psi_eq, Real.rpow_neg h1log_pos.le,
    div_eq_mul_inv]
  ring

/-- Exact first partial derivative of `ψ` with respect to `x` on `[t⋆, ∞) × [x_Λ(t), ∞)`
for `Λ ∈ (0, 2]`. -/
theorem hasDerivAt_psi_x {α r s p q κ L Λ t x : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (hΛ : Λ ∈ Ioc 0 2)
    (ht : tStar α r ≤ t) (hx : xLevel α r s p q κ L Λ t ≤ x) :
    HasDerivAt (fun z ↦ psi α r s p q κ L t z)
      (psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α *
        (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α *
        (deriv (v0 s q L) x / v0 s q L x)) x := by
  have ht_pos : 0 < t := (tStar_pos h.alpha_pos h.r_pos).trans_le ht
  have h1kt : 0 < 1 + κ * t ^ p := by
    linarith [mul_pos h.kappa_pos (Real.rpow_pos_of_pos ht_pos p)]
  have hrad := psiRadicand_pos_of_xLevel_le h hΛ ht hx
  have hΛe := one_sub_log_pos_of_le_two hΛ.1 hΛ.2
  exact hasDerivAt_psi_x_of_pos h.alpha_pos h.one_lt_L h1kt
    ((xLevel_gt_L h hΛ ht).trans_le hx) hrad.1 ((Real.rpow_pos_of_pos hΛe _).trans_le hrad.2)

/-- Formula for `deriv (fun z ↦ ψ(t, z)) x` on `[t⋆, ∞) × [x_Λ(t), ∞)` with `Λ ∈ (0, 2]`. -/
theorem deriv_psi_x {α r s p q κ L Λ t x : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (hΛ : Λ ∈ Ioc 0 2)
    (ht : tStar α r ≤ t) (hx : xLevel α r s p q κ L Λ t ≤ x) :
    deriv (fun z ↦ psi α r s p q κ L t z) x =
      psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α *
        (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α *
        (deriv (v0 s q L) x / v0 s q L x) :=
  (hasDerivAt_psi_x h hΛ ht hx).deriv

private lemma eventually_psi_inner_pos {α r s p q κ L Λ t x : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (hΛ : Λ ∈ Ioc 0 2)
    (ht : tStar α r ≤ t) (hx : xLevel α r s p q κ L Λ t ≤ x) :
    ∀ᶠ z in 𝓝 x, L < z ∧ 0 < 1 - Real.log ((1 + κ * t ^ p) * v0 s q L z) ∧
      0 < (1 - Real.log ((1 + κ * t ^ p) * v0 s q L z)) ^ (α + 1) - r * (α + 1) * t := by
  have hxgt : L < x := (xLevel_gt_L h hΛ ht).trans_le hx
  have hrad := psiRadicand_pos_of_xLevel_le h hΛ ht hx
  have hΛe := one_sub_log_pos_of_le_two hΛ.1 hΛ.2
  have hrad_pos : 0 < (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (α + 1) -
      r * (α + 1) * t := (Real.rpow_pos_of_pos hΛe _).trans_le hrad.2
  have hc_mul : ContinuousAt (fun z ↦ (1 + κ * t ^ p) * v0 s q L z) x :=
    continuousAt_const.mul (continuous_v0 h.one_lt_L).continuousAt
  have hc_P : ContinuousAt (fun z ↦ 1 - Real.log ((1 + κ * t ^ p) * v0 s q L z)) x :=
    continuousAt_const.sub (ContinuousAt.comp (g := Real.log)
      (Real.continuousAt_log (mul_v0_pos_of_xLevel_le h ht).ne') hc_mul)
  have hc_rad : ContinuousAt
      (fun z ↦ (1 - Real.log ((1 + κ * t ^ p) * v0 s q L z)) ^ (α + 1) - r * (α + 1) * t) x :=
    (hc_P.rpow_const (Or.inl hrad.1.ne')).sub continuousAt_const
  exact Filter.inter_mem (Ioi_mem_nhds hxgt)
    (Filter.inter_mem (hc_P.eventually (Ioi_mem_nhds hrad.1))
      (hc_rad.eventually (Ioi_mem_nhds hrad_pos)))

private lemma hasDerivAt_deriv_v0_div_v0 {s q L x : ℝ} (hL : 1 < L) (hx : L < x) :
    HasDerivAt (fun z ↦ deriv (v0 s q L) z / v0 s q L z)
      ((2 * s - q / Real.log x - q / Real.log x ^ 2) / x ^ 2) x := by
  have hx1 : 1 < x := hL.trans hx; have hx0 : 0 < x := zero_lt_one.trans hx1
  have hlog : 0 < Real.log x := Real.log_pos hx1
  have hd_num : HasDerivAt (fun z ↦ -2 * s + q / Real.log z)
      (-(q * x⁻¹ / Real.log x ^ 2)) x := by
    have hd := (((Real.hasDerivAt_log hx0.ne').inv hlog.ne').const_mul q).const_add (-2 * s)
    refine hd.congr_deriv ?_; ring
  have hd_rhs : HasDerivAt (fun z ↦ (-2 * s + q / Real.log z) / z)
      ((2 * s - q / Real.log x - q / Real.log x ^ 2) / x ^ 2) x := by
    refine (hd_num.div (hasDerivAt_id x) hx0.ne').congr_deriv ?_
    have hx_ne : x ≠ 0 := hx0.ne'; have hlog_ne : Real.log x ≠ 0 := hlog.ne'
    simp only [id_eq]; field_simp; ring
  refine hd_rhs.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with z hz using deriv_v0_div_v0 hL hz

/-- Exact second spatial derivative of `ln ψ(t, ·)` on `[x_Λ(t), ∞)` for `Λ ∈ (0, 2]` and
`t ≥ t⋆`. -/
theorem hasDerivAt_deriv_log_psi {α r s p q κ L Λ t x : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (hΛ : Λ ∈ Ioc 0 2)
    (ht : tStar α r ≤ t) (hx : xLevel α r s p q κ L Λ t ≤ x) :
    HasDerivAt (deriv (fun z ↦ Real.log (psi α r s p q κ L t z)))
      ((1 - Real.log (psi α r s p q κ L t x)) ^ (-α) *
        ((deriv (v0 s q L) x / v0 s q L x) ^ 2 *
          (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (2 * α) *
          (α * (1 - Real.log (psi α r s p q κ L t x)) ^ (-(α + 1)) -
            α * (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (-(α + 1))) +
          (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α *
            ((2 * s - q / Real.log x - q / Real.log x ^ 2) / x ^ 2))) x := by
  have hα := h.alpha_pos; have hL1 := h.one_lt_L
  have hxgt : L < x := (xLevel_gt_L h hΛ ht).trans_le hx
  have ht_pos : 0 < t := (tStar_pos hα h.r_pos).trans_le ht
  have h1kt : 0 < 1 + κ * t ^ p := by
    linarith [mul_pos h.kappa_pos (Real.rpow_pos_of_pos ht_pos p)]
  have hrad := psiRadicand_pos_of_xLevel_le h hΛ ht hx
  have hΛe := one_sub_log_pos_of_le_two hΛ.1 hΛ.2
  have hrad_pos : 0 < (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (α + 1) -
      r * (α + 1) * t := (Real.rpow_pos_of_pos hΛe _).trans_le hrad.2
  have h1log_pos : 0 < 1 - Real.log (psi α r s p q κ L t x) :=
    hΛe.trans_le (one_sub_log_psi_ge_of_xLevel_le h hΛ ht hx)
  have hd_S := hasDerivAt_one_sub_log_psi_x_of_pos hα hL1 h1kt hxgt hrad.1 hrad_pos (r := r)
  have hd_P : HasDerivAt (fun z ↦ 1 - Real.log ((1 + κ * t ^ p) * v0 s q L z))
      (-(deriv (v0 s q L) x / v0 s q L x)) x := by
    have hv_pos : 0 < v0 s q L x := v0_pos hL1 x
    have hd_v0 : HasDerivAt (v0 s q L) (deriv (v0 s q L) x) x :=
      (hasDerivAt_v0 hL1 hxgt).deriv ▸ hasDerivAt_v0 hL1 hxgt
    refine (((hd_v0.const_mul (1 + κ * t ^ p)).log
      (mul_pos h1kt hv_pos).ne').const_sub 1).congr_deriv ?_
    have h1kt_ne : 1 + κ * t ^ p ≠ 0 := h1kt.ne'; have hv_ne : v0 s q L x ≠ 0 := hv_pos.ne'
    field_simp
  have hd_Q := hasDerivAt_deriv_v0_div_v0 (s := s) (q := q) hL1 hxgt
  have hd_prod := ((hd_S.rpow_const (p := -α) (Or.inl h1log_pos.ne')).mul
    (hd_P.rpow_const (p := α) (Or.inl hrad.1.ne'))).mul hd_Q
  have h_ev : deriv (fun z ↦ Real.log (psi α r s p q κ L t z)) =ᶠ[𝓝 x]
      fun z ↦ (1 - Real.log (psi α r s p q κ L t z)) ^ (-α) *
        (1 - Real.log ((1 + κ * t ^ p) * v0 s q L z)) ^ α *
        (deriv (v0 s q L) z / v0 s q L z) := by
    filter_upwards [eventually_psi_inner_pos h hΛ ht hx] with z ⟨hzL, hzP, hzrad⟩
    have hd_Sz := hasDerivAt_one_sub_log_psi_x_of_pos hα hL1 h1kt hzL hzP hzrad (r := r)
    have hlog_fn : (fun u ↦ Real.log (psi α r s p q κ L t u)) =
        fun u ↦ 1 - (1 - Real.log (psi α r s p q κ L t u)) := by ext u; ring
    rw [hlog_fn, (hd_Sz.const_sub 1).deriv]; ring
  refine (hd_prod.congr_of_eventuallyEq h_ev).congr_deriv ?_
  set S := 1 - Real.log (psi α r s p q κ L t x)
  set P := 1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)
  set Q := deriv (v0 s q L) x / v0 s q L x
  set dQ := (2 * s - q / Real.log x - q / Real.log x ^ 2) / x ^ 2
  have hS_exp : S ^ (-α - 1) = S ^ (-(α + 1)) := by congr 1; ring
  have hP_sq : P ^ α * P ^ α = P ^ (2 * α) := by rw [← Real.rpow_add hrad.1]; congr 1; ring
  have hP_exp : P ^ (α - 1) = P ^ (2 * α) * P ^ (-(α + 1)) := by
    rw [← Real.rpow_add hrad.1]; congr 1; ring
  rw [hS_exp, hP_exp]
  calc ((-S ^ (-α) * P ^ α * Q * (-α) * S ^ (-(α + 1))) * P ^ α +
          S ^ (-α) * (-Q * α * (P ^ (2 * α) * P ^ (-(α + 1))))) * Q +
        S ^ (-α) * P ^ α * dQ
      = S ^ (-α) * (Q ^ 2 * (P ^ α * P ^ α) * (α * S ^ (-(α + 1))) -
          Q ^ 2 * P ^ (2 * α) * (α * P ^ (-(α + 1))) + P ^ α * dQ) := by ring
    _ = S ^ (-α) * (Q ^ 2 * P ^ (2 * α) * (α * S ^ (-(α + 1)) - α * P ^ (-(α + 1))) +
          P ^ α * dQ) := by rw [hP_sq]; ring

private lemma deriv_v0_div_v0_deriv_bounds {s q L x : ℝ} (hs : 0 < s) (hq : 0 < q)
    (hL : Real.exp 2 ≤ L) (hqL : 2 * q ≤ s * Real.log L) (hx : L ≤ x) :
    0 ≤ (2 * s - q / Real.log x - q / Real.log x ^ 2) / x ^ 2 ∧
      (2 * s - q / Real.log x - q / Real.log x ^ 2) / x ^ 2 ≤ 2 * s / x ^ 2 := by
  have hL0 : 0 < L := (Real.exp_pos 2).trans_le hL; have hx0 : 0 < x := hL0.trans_le hx
  have hlogL : 2 ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hL
  have hlogx : Real.log L ≤ Real.log x := Real.log_le_log hL0 hx
  have hlogx_ge2 : 2 ≤ Real.log x := hlogL.trans hlogx
  have hlogx_pos : 0 < Real.log x := two_pos.trans_le hlogx_ge2
  have hq1 : q / Real.log x ≤ s / 2 := by
    rw [div_le_div_iff₀ hlogx_pos two_pos]
    calc q * 2 = 2 * q := by ring
      _ ≤ s * Real.log L := hqL
      _ ≤ s * Real.log x := mul_le_mul_of_nonneg_left hlogx hs.le
  have hq2 : q / Real.log x ^ 2 ≤ s / 4 := by
    rw [sq, ← div_div]
    calc (q / Real.log x) / Real.log x ≤ (s / 2) / 2 :=
          div_le_div₀ (by positivity) hq1 two_pos hlogx_ge2
      _ = s / 4 := by ring
  refine ⟨div_nonneg (by linarith) (sq_nonneg x), div_le_div_of_nonneg_right ?_ (sq_nonneg x)⟩
  linarith [div_pos hq hlogx_pos, div_pos hq (sq_pos_of_pos hlogx_pos)]

/-- Non-negativity `0 ≤ ∂²_x (ln ψ)(t, x)` for `Λ ∈ (0, 2]`, `t ≥ t⋆`, and `x ≥ x_Λ(t)`. -/
theorem deriv2_log_psi_nonneg {α r s p q κ L Λ t x : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (hΛ : Λ ∈ Ioc 0 2)
    (ht : tStar α r ≤ t) (hx : xLevel α r s p q κ L Λ t ≤ x) :
    0 ≤ deriv (deriv (fun z ↦ Real.log (psi α r s p q κ L t z))) x := by
  rw [(hasDerivAt_deriv_log_psi h hΛ ht hx).deriv]
  have hxgt : L < x := (xLevel_gt_L h hΛ ht).trans_le hx
  have hrad := psiRadicand_pos_of_xLevel_le h hΛ ht hx
  have hΛe := one_sub_log_pos_of_le_two hΛ.1 hΛ.2
  have h1log_pos : 0 < 1 - Real.log (psi α r s p q κ L t x) :=
    hΛe.trans_le (one_sub_log_psi_ge_of_xLevel_le h hΛ ht hx)
  have hSP_le : 1 - Real.log (psi α r s p q κ L t x) ≤
      1 - Real.log ((1 + κ * t ^ p) * v0 s q L x) := by
    linarith [Real.log_le_log (mul_v0_pos_of_xLevel_le h ht) (psi_ge_mul_v0 h hΛ ht hx)]
  have hpow_le := Real.rpow_le_rpow_of_nonpos h1log_pos hSP_le
    (by linarith [h.alpha_pos] : -(α + 1) ≤ 0)
  have hdiff_nonneg : 0 ≤ α * (1 - Real.log (psi α r s p q κ L t x)) ^ (-(α + 1)) -
      α * (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (-(α + 1)) := by
    linarith [mul_le_mul_of_nonneg_left hpow_le h.alpha_pos.le]
  have hdQ_nonneg := (deriv_v0_div_v0_deriv_bounds h.s_pos h.q_pos h.exp_two_le_L h.two_mul_q_le
    hxgt.le).1
  refine mul_nonneg (Real.rpow_nonneg h1log_pos.le _) (add_nonneg ?_ ?_)
  · exact mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hrad.1.le _)) hdiff_nonneg
  · exact mul_nonneg (Real.rpow_nonneg hrad.1.le _) hdQ_nonneg

/-- Exact second partial derivative of `ψ` with respect to `x` on `[t⋆, ∞) × [x_Λ(t), ∞)`
for `Λ ∈ (0, 2]`. -/
theorem hasDerivAt_psi_xx {α r s p q κ L Λ t x : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (hΛ : Λ ∈ Ioc 0 2)
    (ht : tStar α r ≤ t) (hx : xLevel α r s p q κ L Λ t ≤ x) :
    HasDerivAt (deriv (fun z ↦ psi α r s p q κ L t z))
      (psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α *
        ((deriv (v0 s q L) x / v0 s q L x) ^ 2 *
          (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (2 * α) *
          ((1 - Real.log (psi α r s p q κ L t x)) ^ (-α) +
            α * (1 - Real.log (psi α r s p q κ L t x)) ^ (-(α + 1)) -
            α * (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (-(α + 1))) +
          (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α *
            ((2 * s - q / Real.log x - q / Real.log x ^ 2) / x ^ 2))) x := by
  have hα := h.alpha_pos; have hL1 := h.one_lt_L
  have hxgt : L < x := (xLevel_gt_L h hΛ ht).trans_le hx
  have ht_pos : 0 < t := (tStar_pos hα h.r_pos).trans_le ht
  have h1kt : 0 < 1 + κ * t ^ p := by
    linarith [mul_pos h.kappa_pos (Real.rpow_pos_of_pos ht_pos p)]
  have hrad := psiRadicand_pos_of_xLevel_le h hΛ ht hx
  have hΛe := one_sub_log_pos_of_le_two hΛ.1 hΛ.2
  have hrad_pos : 0 < (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (α + 1) -
      r * (α + 1) * t := (Real.rpow_pos_of_pos hΛe _).trans_le hrad.2
  have h1log_pos : 0 < 1 - Real.log (psi α r s p q κ L t x) :=
    hΛe.trans_le (one_sub_log_psi_ge_of_xLevel_le h hΛ ht hx)
  have hd_mul := (hasDerivAt_psi_x h hΛ ht hx).mul (hasDerivAt_deriv_log_psi h hΛ ht hx)
  have h_ev : deriv (fun z ↦ psi α r s p q κ L t z) =ᶠ[𝓝 x]
      (fun z ↦ psi α r s p q κ L t z) * deriv (fun u ↦ Real.log (psi α r s p q κ L t u)) := by
    filter_upwards [eventually_psi_inner_pos h hΛ ht hx] with z ⟨hzL, hzP, hzrad⟩
    have hd_psi := hasDerivAt_psi_x_of_pos hα hL1 h1kt hzL hzP hzrad (r := r)
    have hd_Sz := hasDerivAt_one_sub_log_psi_x_of_pos hα hL1 h1kt hzL hzP hzrad (r := r)
    have hlog_fn : (fun u ↦ Real.log (psi α r s p q κ L t u)) =
        fun u ↦ 1 - (1 - Real.log (psi α r s p q κ L t u)) := by ext u; ring
    have hz1log : 0 < 1 - Real.log (psi α r s p q κ L t z) := by
      rw [one_sub_log_psi_eq]; exact Real.rpow_pos_of_pos hzrad _
    dsimp; rw [hd_psi.deriv, hlog_fn, (hd_Sz.const_sub 1).deriv, Real.rpow_neg hz1log.le,
      div_eq_mul_inv]
    ring
  have hd_Sx := hasDerivAt_one_sub_log_psi_x_of_pos hα hL1 h1kt hxgt hrad.1 hrad_pos (r := r)
  have hdlog_at : deriv (fun u ↦ Real.log (psi α r s p q κ L t u)) x =
      (1 - Real.log (psi α r s p q κ L t x)) ^ (-α) *
        (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α *
        (deriv (v0 s q L) x / v0 s q L x) := by
    have hlog_fn : (fun u ↦ Real.log (psi α r s p q κ L t u)) =
        fun u ↦ 1 - (1 - Real.log (psi α r s p q κ L t u)) := by ext u; ring
    rw [hlog_fn, (hd_Sx.const_sub 1).deriv]; ring
  refine (hd_mul.congr_of_eventuallyEq h_ev).congr_deriv ?_
  rw [hdlog_at, Real.rpow_neg h1log_pos.le, div_eq_mul_inv]
  have hP_sq : (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α *
      (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α =
      (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (2 * α) := by
    rw [← Real.rpow_add hrad.1]; congr 1; ring
  set W := psi α r s p q κ L t x
  set iS := ((1 - Real.log W) ^ α)⁻¹
  set P := 1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)
  set Q := deriv (v0 s q L) x / v0 s q L x
  set dQ := (2 * s - q / Real.log x - q / Real.log x ^ 2) / x ^ 2
  calc W * iS * P ^ α * Q * (iS * P ^ α * Q) +
        W * (iS * (Q ^ 2 * P ^ (2 * α) *
          (α * (1 - Real.log W) ^ (-(α + 1)) - α * P ^ (-(α + 1))) + P ^ α * dQ))
      = W * iS * (Q ^ 2 * (P ^ α * P ^ α) * iS + Q ^ 2 * P ^ (2 * α) *
          (α * (1 - Real.log W) ^ (-(α + 1)) - α * P ^ (-(α + 1))) + P ^ α * dQ) := by ring
    _ = W * iS * (Q ^ 2 * P ^ (2 * α) *
          (iS + α * (1 - Real.log W) ^ (-(α + 1)) - α * P ^ (-(α + 1))) + P ^ α * dQ) := by
          rw [hP_sq]; ring

/-- Formula for `deriv (deriv (fun z ↦ ψ(t, z))) x` on `[t⋆, ∞) × [x_Λ(t), ∞)` with `Λ ∈ (0, 2]`. -/
theorem deriv2_psi_x {α r s p q κ L Λ t x : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (hΛ : Λ ∈ Ioc 0 2)
    (ht : tStar α r ≤ t) (hx : xLevel α r s p q κ L Λ t ≤ x) :
    deriv (deriv (fun z ↦ psi α r s p q κ L t z)) x =
      psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α *
        ((deriv (v0 s q L) x / v0 s q L x) ^ 2 *
          (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (2 * α) *
          ((1 - Real.log (psi α r s p q κ L t x)) ^ (-α) +
            α * (1 - Real.log (psi α r s p q κ L t x)) ^ (-(α + 1)) -
            α * (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (-(α + 1))) +
          (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α *
            ((2 * s - q / Real.log x - q / Real.log x ^ 2) / x ^ 2)) :=
  (hasDerivAt_psi_xx h hΛ ht hx).deriv

/-! ### Section 4: Uniform derivative bounds (`\eqref{naemt}`, `\eqref{naemx}`, `\eqref{epubwxxe}`),
convexity, and log-convexity -/

private lemma one_sub_log_mul_v0_le_mul_log {α r s p q κ L t x : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (ht : tStar α r ≤ t) (hx : L ≤ x) :
    1 - Real.log ((1 + κ * t ^ p) * v0 s q L x) ≤
      ((1 + |Real.log (cL s q L)|) / 2 + 2 * s) * Real.log x := by
  have ht_pos : 0 < t := (tStar_pos h.alpha_pos h.r_pos).trans_le ht
  have h1kt_ge1 : 1 ≤ 1 + κ * t ^ p := by
    linarith [mul_pos h.kappa_pos (Real.rpow_pos_of_pos ht_pos p)]
  have hv_pos : 0 < v0 s q L x := v0_pos h.one_lt_L x
  have hle_v0 : 1 - Real.log ((1 + κ * t ^ p) * v0 s q L x) ≤ 1 - Real.log (v0 s q L x) := by
    linarith [Real.log_le_log hv_pos (le_mul_of_one_le_left hv_pos.le h1kt_ge1)]
  have hx0 : 0 < x := h.L_pos.trans_le hx
  have hlogx_ge2 : 2 ≤ Real.log x := h.two_le_log_L.trans (Real.log_le_log h.L_pos hx)
  have hlogx_pos : 0 < Real.log x := two_pos.trans_le hlogx_ge2
  have hcL_pos : 0 < cL s q L := cL_pos h.one_lt_L
  have hlog_v0 : Real.log (v0 s q L x) =
      Real.log (cL s q L) + q * Real.log (Real.log x) - 2 * s * Real.log x := by
    rw [v0_of_ge hx,
      Real.log_div (mul_ne_zero hcL_pos.ne' (Real.rpow_pos_of_pos hlogx_pos q).ne')
        (Real.rpow_pos_of_pos hx0 (2 * s)).ne',
      Real.log_mul hcL_pos.ne' (Real.rpow_pos_of_pos hlogx_pos q).ne',
      Real.log_rpow hlogx_pos, Real.log_rpow hx0]
  have hq_nonneg : 0 ≤ q * Real.log (Real.log x) :=
    mul_nonneg h.q_pos.le (Real.log_nonneg (by linarith))
  have habs : -Real.log (cL s q L) ≤ |Real.log (cL s q L)| := neg_le_abs _
  have hconst_le : 1 + |Real.log (cL s q L)| ≤
      (1 + |Real.log (cL s q L)|) / 2 * Real.log x := by
    have hnonneg : 0 ≤ (1 + |Real.log (cL s q L)|) / 2 := by positivity
    calc 1 + |Real.log (cL s q L)| = (1 + |Real.log (cL s q L)|) / 2 * 2 := by ring
      _ ≤ (1 + |Real.log (cL s q L)|) / 2 * Real.log x :=
          mul_le_mul_of_nonneg_left hlogx_ge2 hnonneg
  calc 1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)
      ≤ 1 - Real.log (v0 s q L x) := hle_v0
    _ = 1 - Real.log (cL s q L) - q * Real.log (Real.log x) + 2 * s * Real.log x := by
        rw [hlog_v0]; ring
    _ ≤ 1 + |Real.log (cL s q L)| + 2 * s * Real.log x := by linarith
    _ ≤ (1 + |Real.log (cL s q L)|) / 2 * Real.log x + 2 * s * Real.log x := by linarith
    _ = ((1 + |Real.log (cL s q L)|) / 2 + 2 * s) * Real.log x := by ring

/-- Explicit `κ`-independent lower bound on `∂_t ψ` for `t ≥ max t⋆ 1` and `x ≥ x_Λ(t)`
with `Λ ∈ (0, 2]`. -/
theorem deriv_psi_t_ge {α r s p q κ L Λ t x : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (hΛ : Λ ∈ Ioc 0 2)
    (ht : max (tStar α r) 1 ≤ t) (hx : xLevel α r s p q κ L Λ t ≤ x) :
    ((p / 2 * (r * (α + 1)) ^ (α / (α + 1))) * t ^ (-1 / (α + 1)) + r) *
        (psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α) ≤
      deriv (fun τ ↦ psi α r s p q κ L τ x) t := by
  have htStar : tStar α r ≤ t := (le_max_left _ _).trans ht
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  have hα := h.alpha_pos; have hr := h.r_pos; have hp := h.p_pos
  have hΛe := one_sub_log_pos_of_le_two hΛ.1 hΛ.2
  rw [deriv_psi_t h hΛ htStar hx]
  have hrt_pos : 0 < r * (α + 1) * t := by positivity
  have hP_ge : (r * (α + 1) * t) ^ (1 / (α + 1)) ≤
      1 - Real.log ((1 + κ * t ^ p) * v0 s q L x) := by
    refine (Real.rpow_le_rpow hrt_pos.le ?_ (by positivity)).trans
      (one_sub_log_mul_v0_ge_of_xLevel_le h hΛ htStar hx)
    linarith [Real.rpow_pos_of_pos hΛe (α + 1)]
  have hPa_ge : (r * (α + 1)) ^ (α / (α + 1)) * t ^ (α / (α + 1)) ≤
      (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α := by
    calc (r * (α + 1)) ^ (α / (α + 1)) * t ^ (α / (α + 1))
        = ((r * (α + 1) * t) ^ (1 / (α + 1))) ^ α := by
          rw [← Real.mul_rpow (by positivity) ht_pos.le, ← Real.rpow_mul hrt_pos.le,
            one_div_mul_eq_div]
      _ ≤ (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α :=
          Real.rpow_le_rpow (by positivity) hP_ge hα.le
  have hkt_ge1 : 1 ≤ κ * t ^ p := by
    have htp : 1 ≤ t ^ p := Real.one_le_rpow ht1 hp.le
    have hk1 : 1 ≤ κ := (Real.one_lt_exp_iff.mpr one_pos).le.trans h.exp_one_le_kappa
    nlinarith
  have h1kt_pos : 0 < 1 + κ * t ^ p := by linarith
  have hfrac_ge : p / 2 * t ^ (-1 : ℝ) ≤ p * κ * t ^ (p - 1) / (1 + κ * t ^ p) := by
    have hden_le : 1 + κ * t ^ p ≤ 2 * (κ * t ^ p) := by linarith
    calc p / 2 * t ^ (-1 : ℝ)
        = p * κ * t ^ (p - 1) / (2 * (κ * t ^ p)) := by
          rw [Real.rpow_sub ht_pos p 1, Real.rpow_one, Real.rpow_neg_one]
          have : κ ≠ 0 := h.kappa_pos.ne'; have : t ≠ 0 := ht_pos.ne'
          have : t ^ p ≠ 0 := (Real.rpow_pos_of_pos ht_pos p).ne'
          field_simp
      _ ≤ p * κ * t ^ (p - 1) / (1 + κ * t ^ p) := by
          have := h.kappa_pos
          exact div_le_div_of_nonneg_left (by positivity) h1kt_pos hden_le
  have hprod_ge : (p / 2 * (r * (α + 1)) ^ (α / (α + 1))) * t ^ (-1 / (α + 1)) ≤
      (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α *
        (p * κ * t ^ (p - 1) / (1 + κ * t ^ p)) := by
    have hexp_comb : t ^ (α / (α + 1)) * t ^ (-1 : ℝ) = t ^ (-1 / (α + 1)) := by
      rw [← Real.rpow_add ht_pos]; congr 1; field_simp; ring
    calc (p / 2 * (r * (α + 1)) ^ (α / (α + 1))) * t ^ (-1 / (α + 1))
        = ((r * (α + 1)) ^ (α / (α + 1)) * t ^ (α / (α + 1))) * (p / 2 * t ^ (-1 : ℝ)) := by
          rw [← hexp_comb]; ring
      _ ≤ (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α *
            (p * κ * t ^ (p - 1) / (1 + κ * t ^ p)) :=
          mul_le_mul hPa_ge hfrac_ge (by positivity)
            (Real.rpow_nonneg (psiRadicand_pos_of_xLevel_le h hΛ htStar hx).1.le α)
  have hpref_nonneg : 0 ≤ psi α r s p q κ L t x /
      (1 - Real.log (psi α r s p q κ L t x)) ^ α :=
    div_nonneg psi_pos_of_xLevel_le.le
      (Real.rpow_nonneg (hΛe.trans_le (one_sub_log_psi_ge_of_xLevel_le h hΛ htStar hx)).le α)
  calc ((p / 2 * (r * (α + 1)) ^ (α / (α + 1))) * t ^ (-1 / (α + 1)) + r) *
        (psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α)
      ≤ ((1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α *
          (p * κ * t ^ (p - 1) / (1 + κ * t ^ p)) + r) *
          (psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α) :=
        mul_le_mul_of_nonneg_right (by linarith) hpref_nonneg
    _ = _ := by ring

/-- Explicit `κ`-independent two-sided bounds on `∂_x ψ` for `t ≥ t⋆` and `x ≥ x_Λ(t)`
with `Λ ∈ (0, 2]`. -/
theorem deriv_psi_x_bounds {α r s p q κ L Λ t x : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (hΛ : Λ ∈ Ioc 0 2)
    (ht : tStar α r ≤ t) (hx : xLevel α r s p q κ L Λ t ≤ x) :
    -((2 * s * ((1 + |Real.log (cL s q L)|) / 2 + 2 * s) ^ α) * (Real.log x ^ α / x) *
        (psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α)) ≤
      deriv (fun z ↦ psi α r s p q κ L t z) x ∧
    deriv (fun z ↦ psi α r s p q κ L t z) x ≤
      -((s * (r * (α + 1)) ^ (α / (α + 1))) * (t ^ (α / (α + 1)) / x) *
        (psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α)) := by
  rw [deriv_psi_x h hΛ ht hx]
  have hα := h.alpha_pos; have hs := h.s_pos; have hr := h.r_pos
  have hxgt : L < x := (xLevel_gt_L h hΛ ht).trans_le hx
  have hx0 : 0 < x := h.L_pos.trans hxgt
  have hlogx_pos : 0 < Real.log x := h.log_L_pos.trans_le (Real.log_le_log h.L_pos hxgt.le)
  have ht_pos : 0 < t := (tStar_pos hα hr).trans_le ht
  have hΛe := one_sub_log_pos_of_le_two hΛ.1 hΛ.2
  have hP_pos := (psiRadicand_pos_of_xLevel_le h hΛ ht hx).1
  have hQ_bounds := deriv_v0_div_v0_bounds hs h.q_pos h.exp_two_le_L h.two_mul_q_le hxgt
  have hpref_nonneg : 0 ≤ psi α r s p q κ L t x /
      (1 - Real.log (psi α r s p q κ L t x)) ^ α :=
    div_nonneg psi_pos_of_xLevel_le.le
      (Real.rpow_nonneg (hΛe.trans_le (one_sub_log_psi_ge_of_xLevel_le h hΛ ht hx)).le α)
  set M := (1 + |Real.log (cL s q L)|) / 2 + 2 * s
  have hM_pos : 0 < M := by dsimp [M]; positivity
  refine ⟨?_, ?_⟩
  · have hPa_le : (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α ≤
        M ^ α * Real.log x ^ α := by
      rw [← Real.mul_rpow hM_pos.le hlogx_pos.le]
      exact Real.rpow_le_rpow hP_pos.le (one_sub_log_mul_v0_le_mul_log h ht hxgt.le) hα.le
    have hnegQ_le : -(deriv (v0 s q L) x / v0 s q L x) ≤ 2 * s / x := by
      have h1 := hQ_bounds.1; rw [show -2 * s / x = -(2 * s / x) by ring] at h1; linarith
    have hnegQ_pos : 0 < -(deriv (v0 s q L) x / v0 s q L x) := by
      have : 0 < s / x := div_pos hs hx0
      have h2 := hQ_bounds.2; rw [show -s / x = -(s / x) by ring] at h2; linarith
    have hprod_le : (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α *
        (-(deriv (v0 s q L) x / v0 s q L x)) ≤
        (2 * s * M ^ α) * (Real.log x ^ α / x) := by
      calc (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α *
            (-(deriv (v0 s q L) x / v0 s q L x))
          ≤ (M ^ α * Real.log x ^ α) * (2 * s / x) :=
            mul_le_mul hPa_le hnegQ_le hnegQ_pos.le (by positivity)
        _ = (2 * s * M ^ α) * (Real.log x ^ α / x) := by ring
    have hm := mul_le_mul_of_nonneg_left hprod_le hpref_nonneg
    linarith [show psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α *
        ((1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α *
          (-(deriv (v0 s q L) x / v0 s q L x))) =
      -(psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α *
        (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α *
        (deriv (v0 s q L) x / v0 s q L x)) by ring,
      show psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α *
        ((2 * s * M ^ α) * (Real.log x ^ α / x)) =
      (2 * s * M ^ α) * (Real.log x ^ α / x) *
        (psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α) by ring]
  · have hrt_pos : 0 < r * (α + 1) * t := by positivity
    have hP_ge : (r * (α + 1) * t) ^ (1 / (α + 1)) ≤
        1 - Real.log ((1 + κ * t ^ p) * v0 s q L x) := by
      refine (Real.rpow_le_rpow hrt_pos.le ?_ (by positivity)).trans
        (one_sub_log_mul_v0_ge_of_xLevel_le h hΛ ht hx)
      linarith [Real.rpow_pos_of_pos hΛe (α + 1)]
    have hPa_ge : (r * (α + 1)) ^ (α / (α + 1)) * t ^ (α / (α + 1)) ≤
        (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α := by
      calc (r * (α + 1)) ^ (α / (α + 1)) * t ^ (α / (α + 1))
          = ((r * (α + 1) * t) ^ (1 / (α + 1))) ^ α := by
            rw [← Real.mul_rpow (by positivity) ht_pos.le, ← Real.rpow_mul hrt_pos.le,
              one_div_mul_eq_div]
        _ ≤ (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α :=
            Real.rpow_le_rpow (by positivity) hP_ge hα.le
    have hnegQ_ge : s / x ≤ -(deriv (v0 s q L) x / v0 s q L x) := by
      have h2 := hQ_bounds.2; rw [show -s / x = -(s / x) by ring] at h2; linarith
    have hprod_ge : (s * (r * (α + 1)) ^ (α / (α + 1))) * (t ^ (α / (α + 1)) / x) ≤
        (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α *
          (-(deriv (v0 s q L) x / v0 s q L x)) := by
      calc (s * (r * (α + 1)) ^ (α / (α + 1))) * (t ^ (α / (α + 1)) / x)
          = ((r * (α + 1)) ^ (α / (α + 1)) * t ^ (α / (α + 1))) * (s / x) := by ring
        _ ≤ (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α *
              (-(deriv (v0 s q L) x / v0 s q L x)) :=
            mul_le_mul hPa_ge hnegQ_ge (by positivity) (Real.rpow_nonneg hP_pos.le α)
    have hm := mul_le_mul_of_nonneg_left hprod_ge hpref_nonneg
    linarith [show psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α *
        ((1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α *
          (-(deriv (v0 s q L) x / v0 s q L x))) =
      -(psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α *
        (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α *
        (deriv (v0 s q L) x / v0 s q L x)) by ring,
      show psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α *
        ((s * (r * (α + 1)) ^ (α / (α + 1))) * (t ^ (α / (α + 1)) / x)) =
      (s * (r * (α + 1)) ^ (α / (α + 1))) * (t ^ (α / (α + 1)) / x) *
        (psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α) by ring]

private noncomputable def c0ExpUpper (α s q L : ℝ) : ℝ :=
  4 * s ^ 2 * ((1 + |Real.log (cL s q L)|) / 2 + 2 * s) ^ (2 * α) * (2 * α) ^ (2 * α) *
    ((1 + α) * (1 - Real.log 2) ^ (-(α + 1))) +
  2 * s * ((1 + |Real.log (cL s q L)|) / 2 + 2 * s) ^ α * α ^ α

private lemma c0ExpUpper_pos {α s : ℝ} (q L : ℝ) (hα : 0 < α) (hs : 0 < s) :
    0 < c0ExpUpper α s q L := by
  dsimp [c0ExpUpper]
  have hlog2 := one_sub_log_two_pos
  have hM : 0 < (1 + |Real.log (cL s q L)|) / 2 + 2 * s := by positivity
  positivity

/-- Explicit `κ`-independent two-sided bounds on `∂²_x ψ` for `t ≥ t⋆` and `x ≥ x_Λ(t)`
with `Λ ∈ (0, 2]`. -/
theorem deriv2_psi_x_bounds {α r s p q κ L Λ t x : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (hΛ : Λ ∈ Ioc 0 2)
    (ht : tStar α r ≤ t) (hx : xLevel α r s p q κ L Λ t ≤ x) :
    0 ≤ deriv (deriv (fun z ↦ psi α r s p q κ L t z)) x ∧
      deriv (deriv (fun z ↦ psi α r s p q κ L t z)) x ≤
        ((4 * s ^ 2 * ((1 + |Real.log (cL s q L)|) / 2 + 2 * s) ^ (2 * α) * (2 * α) ^ (2 * α) *
            ((1 + α) * (1 - Real.log 2) ^ (-(α + 1))) +
          2 * s * ((1 + |Real.log (cL s q L)|) / 2 + 2 * s) ^ α * α ^ α) / x) *
          (psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α) := by
  rw [deriv2_psi_x h hΛ ht hx]
  have hα := h.alpha_pos; have hs := h.s_pos
  have hxgt : L < x := (xLevel_gt_L h hΛ ht).trans_le hx
  have hx1 : 1 ≤ x := (h.one_lt_L.trans hxgt).le
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hlogx_pos : 0 < Real.log x := h.log_L_pos.trans_le (Real.log_le_log h.L_pos hxgt.le)
  have hP_pos := (psiRadicand_pos_of_xLevel_le h hΛ ht hx).1
  have hΛe := one_sub_log_pos_of_le_two hΛ.1 hΛ.2
  have hS_ge_Λ := one_sub_log_psi_ge_of_xLevel_le h hΛ ht hx
  have hS_ge_2 : 1 - Real.log 2 ≤ 1 - Real.log (psi α r s p q κ L t x) := by
    linarith [Real.log_le_log hΛ.1 hΛ.2, hS_ge_Λ]
  have hS_pos : 0 < 1 - Real.log (psi α r s p q κ L t x) := one_sub_log_two_pos.trans_le hS_ge_2
  have hSP_le : 1 - Real.log (psi α r s p q κ L t x) ≤
      1 - Real.log ((1 + κ * t ^ p) * v0 s q L x) := by
    linarith [Real.log_le_log (mul_v0_pos_of_xLevel_le h ht) (psi_ge_mul_v0 h hΛ ht hx)]
  have hdiff_nonneg : 0 ≤ α * (1 - Real.log (psi α r s p q κ L t x)) ^ (-(α + 1)) -
      α * (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (-(α + 1)) := by
    have hp := Real.rpow_le_rpow_of_nonpos hS_pos hSP_le (by linarith : -(α + 1) ≤ 0)
    linarith [mul_le_mul_of_nonneg_left hp hα.le]
  have hbr_nonneg : 0 ≤ (1 - Real.log (psi α r s p q κ L t x)) ^ (-α) +
      α * (1 - Real.log (psi α r s p q κ L t x)) ^ (-(α + 1)) -
      α * (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (-(α + 1)) := by
    have : 0 ≤ (1 - Real.log (psi α r s p q κ L t x)) ^ (-α) := Real.rpow_nonneg hS_pos.le _
    linarith
  have hdQ_bds := deriv_v0_div_v0_deriv_bounds hs h.q_pos h.exp_two_le_L h.two_mul_q_le hxgt.le
  have hpref_nonneg : 0 ≤ psi α r s p q κ L t x /
      (1 - Real.log (psi α r s p q κ L t x)) ^ α :=
    div_nonneg psi_pos_of_xLevel_le.le (Real.rpow_nonneg hS_pos.le α)
  refine ⟨mul_nonneg hpref_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hP_pos.le _)) hbr_nonneg)
    (mul_nonneg (Real.rpow_nonneg hP_pos.le _) hdQ_bds.1)), ?_⟩
  set M := (1 + |Real.log (cL s q L)|) / 2 + 2 * s
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hP_le : 1 - Real.log ((1 + κ * t ^ p) * v0 s q L x) ≤ M * Real.log x :=
    one_sub_log_mul_v0_le_mul_log h ht hxgt.le
  have hQ_bds := deriv_v0_div_v0_bounds hs h.q_pos h.exp_two_le_L h.two_mul_q_le hxgt
  have hQ_sq : (deriv (v0 s q L) x / v0 s q L x) ^ 2 ≤ 4 * s ^ 2 / x ^ 2 := by
    have hneg_pos : 0 < -(deriv (v0 s q L) x / v0 s q L x) := by
      have : 0 < s / x := div_pos hs hx0
      have h2 := hQ_bds.2; rw [show -s / x = -(s / x) by ring] at h2; linarith
    have hneg_le : -(deriv (v0 s q L) x / v0 s q L x) ≤ 2 * s / x := by
      have h1 := hQ_bds.1; rw [show -2 * s / x = -(2 * s / x) by ring] at h1; linarith
    calc (deriv (v0 s q L) x / v0 s q L x) ^ 2
        = (-(deriv (v0 s q L) x / v0 s q L x)) ^ 2 := by ring
      _ ≤ (2 * s / x) ^ 2 := pow_le_pow_left₀ hneg_pos.le hneg_le 2
      _ = 4 * s ^ 2 / x ^ 2 := by ring
  have hP2a : (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (2 * α) ≤
      M ^ (2 * α) * ((2 * α) ^ (2 * α) * x) := by
    calc (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (2 * α)
        ≤ (M * Real.log x) ^ (2 * α) := Real.rpow_le_rpow hP_pos.le hP_le (by positivity)
      _ = M ^ (2 * α) * Real.log x ^ (2 * α) := Real.mul_rpow hM_pos.le hlogx_pos.le
      _ ≤ M ^ (2 * α) * ((2 * α) ^ (2 * α) * x) :=
          mul_le_mul_of_nonneg_left
            ((div_le_iff₀ hx0).mp (rpow_log_div_self_le (by positivity) hx1)) (by positivity)
  have hPa : (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α ≤ M ^ α * (α ^ α * x) := by
    calc (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α
        ≤ (M * Real.log x) ^ α := Real.rpow_le_rpow hP_pos.le hP_le hα.le
      _ = M ^ α * Real.log x ^ α := Real.mul_rpow hM_pos.le hlogx_pos.le
      _ ≤ M ^ α * (α ^ α * x) :=
          mul_le_mul_of_nonneg_left
            ((div_le_iff₀ hx0).mp (rpow_log_div_self_le hα hx1)) (by positivity)
  have hbr_le : (1 - Real.log (psi α r s p q κ L t x)) ^ (-α) +
      α * (1 - Real.log (psi α r s p q κ L t x)) ^ (-(α + 1)) -
      α * (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (-(α + 1)) ≤
      (1 + α) * (1 - Real.log 2) ^ (-(α + 1)) := by
    have hlog2_lt1 : 1 - Real.log 2 ≤ 1 := by linarith [Real.log_pos one_lt_two]
    have hS1 : (1 - Real.log (psi α r s p q κ L t x)) ^ (-α) ≤
        (1 - Real.log 2) ^ (-(α + 1)) :=
      (Real.rpow_le_rpow_of_nonpos one_sub_log_two_pos hS_ge_2 (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_ge one_sub_log_two_pos hlog2_lt1 (by linarith))
    have hS2 := Real.rpow_le_rpow_of_nonpos one_sub_log_two_pos hS_ge_2
      (by linarith : -(α + 1) ≤ 0)
    have hP_nonneg : 0 ≤ α * (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (-(α + 1)) :=
      mul_nonneg hα.le (Real.rpow_nonneg hP_pos.le _)
    linarith [mul_le_mul_of_nonneg_left hS2 hα.le]
  have hterm1 : (deriv (v0 s q L) x / v0 s q L x) ^ 2 *
      (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (2 * α) *
      ((1 - Real.log (psi α r s p q κ L t x)) ^ (-α) +
        α * (1 - Real.log (psi α r s p q κ L t x)) ^ (-(α + 1)) -
        α * (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (-(α + 1))) ≤
      (4 * s ^ 2 * M ^ (2 * α) * (2 * α) ^ (2 * α) *
        ((1 + α) * (1 - Real.log 2) ^ (-(α + 1)))) / x := by
    have hm1 := mul_le_mul hQ_sq hP2a (Real.rpow_nonneg hP_pos.le _) (by positivity)
    have hm2 := mul_le_mul hm1 hbr_le hbr_nonneg (by positivity)
    refine hm2.trans_eq ?_
    have : x ≠ 0 := hx0.ne'
    field_simp
  have hterm2 : (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α *
      ((2 * s - q / Real.log x - q / Real.log x ^ 2) / x ^ 2) ≤
      (2 * s * M ^ α * α ^ α) / x := by
    have hm := mul_le_mul hPa hdQ_bds.2 hdQ_bds.1 (by positivity)
    refine hm.trans_eq ?_
    have : x ≠ 0 := hx0.ne'
    field_simp
  have hsum_le : (deriv (v0 s q L) x / v0 s q L x) ^ 2 *
      (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (2 * α) *
      ((1 - Real.log (psi α r s p q κ L t x)) ^ (-α) +
        α * (1 - Real.log (psi α r s p q κ L t x)) ^ (-(α + 1)) -
        α * (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (-(α + 1))) +
      (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α *
        ((2 * s - q / Real.log x - q / Real.log x ^ 2) / x ^ 2) ≤
      (4 * s ^ 2 * M ^ (2 * α) * (2 * α) ^ (2 * α) *
        ((1 + α) * (1 - Real.log 2) ^ (-(α + 1))) +
        2 * s * M ^ α * α ^ α) / x := by
    linarith [add_div (4 * s ^ 2 * M ^ (2 * α) * (2 * α) ^ (2 * α) *
      ((1 + α) * (1 - Real.log 2) ^ (-(α + 1)))) (2 * s * M ^ α * α ^ α) x]
  exact (mul_le_mul_of_nonneg_left hsum_le hpref_nonneg).trans_eq (mul_comm _ _)

/-- Uniform existential bounds on `∂_t ψ`, `∂_x ψ`, and `∂_xx ψ` on `[x_Λ(t), ∞)` for any
`Λ ∈ (0, 2]`. -/
theorem exists_psi_deriv_bounds {α r s p q κ L Λ : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (hΛ : Λ ∈ Ioc 0 2) :
    ∃ t₀ > tStar α r, ∃ γ₁ > 0, ∃ γ₂ > 0, ∃ C₀ > 0,
      (∀ t ≥ t₀, ∀ x ≥ xLevel α r s p q κ L Λ t,
        (γ₁ * t ^ (-1 / (α + 1)) + r) *
            (psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α) ≤
          deriv (fun τ ↦ psi α r s p q κ L τ x) t ∧
        -(γ₂⁻¹ * (Real.log x ^ α / x) *
            (psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α)) ≤
          deriv (fun z ↦ psi α r s p q κ L t z) x ∧
        deriv (fun z ↦ psi α r s p q κ L t z) x ≤
          -(γ₂ * (t ^ (α / (α + 1)) / x) *
            (psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α))) ∧
      (∀ t ≥ tStar α r, ∀ x ≥ xLevel α r s p q κ L Λ t,
        0 ≤ deriv (deriv (fun z ↦ psi α r s p q κ L t z)) x ∧
        deriv (deriv (fun z ↦ psi α r s p q κ L t z)) x ≤
          (C₀ / x) * (psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α)) := by
  have hα := h.alpha_pos; have hr := h.r_pos; have hs := h.s_pos; have hp := h.p_pos
  set t₀ := max (tStar α r + 1) 1
  have ht₀_gt : tStar α r < t₀ := lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  set γ₁ := p / 2 * (r * (α + 1)) ^ (α / (α + 1))
  have hγ₁_pos : 0 < γ₁ := by dsimp [γ₁]; positivity
  set c_hi := 2 * s * ((1 + |Real.log (cL s q L)|) / 2 + 2 * s) ^ α
  set c_lo := s * (r * (α + 1)) ^ (α / (α + 1))
  have hc_hi_pos : 0 < c_hi := by
    have : 0 < (1 + |Real.log (cL s q L)|) / 2 + 2 * s := by positivity
    dsimp [c_hi]; positivity
  have hc_lo_pos : 0 < c_lo := by dsimp [c_lo]; positivity
  set γ₂ := min c_lo c_hi⁻¹
  have hγ₂_pos : 0 < γ₂ := lt_min hc_lo_pos (inv_pos.mpr hc_hi_pos)
  refine ⟨t₀, ht₀_gt, γ₁, hγ₁_pos, γ₂, hγ₂_pos, c0ExpUpper α s q L, c0ExpUpper_pos q L hα hs,
    ⟨fun t ht x hx ↦ ?_, fun t ht x hx ↦ deriv2_psi_x_bounds h hΛ ht hx⟩⟩
  have ht_max : max (tStar α r) 1 ≤ t :=
    max_le (ht₀_gt.le.trans ht) ((le_max_right _ _).trans ht)
  have htStar : tStar α r ≤ t := ht₀_gt.le.trans ht
  have hxb := deriv_psi_x_bounds h hΛ htStar hx
  have hxgt : L < x := (xLevel_gt_L h hΛ htStar).trans_le hx
  have hx0 : 0 < x := h.L_pos.trans hxgt
  have hlogx_pos : 0 < Real.log x := h.log_L_pos.trans_le (Real.log_le_log h.L_pos hxgt.le)
  have ht_pos : 0 < t := (tStar_pos hα hr).trans_le htStar
  have hΛe := one_sub_log_pos_of_le_two hΛ.1 hΛ.2
  have hpref_nonneg : 0 ≤ psi α r s p q κ L t x /
      (1 - Real.log (psi α r s p q κ L t x)) ^ α :=
    div_nonneg psi_pos_of_xLevel_le.le
      (Real.rpow_nonneg (hΛe.trans_le (one_sub_log_psi_ge_of_xLevel_le h hΛ htStar hx)).le α)
  have hchi_le : c_hi ≤ γ₂⁻¹ := (le_inv_comm₀ hc_hi_pos hγ₂_pos).mpr (min_le_right _ _)
  have hclo_ge : γ₂ ≤ c_lo := min_le_left _ _
  refine ⟨deriv_psi_t_ge h hΛ ht_max hx, ?_, ?_⟩
  · have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hchi_le (div_nonneg (Real.rpow_nonneg hlogx_pos.le α) hx0.le))
      hpref_nonneg
    exact (neg_le_neg hm).trans hxb.1
  · have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hclo_ge
        (div_nonneg (Real.rpow_nonneg ht_pos.le (α / (α + 1))) hx0.le))
      hpref_nonneg
    exact hxb.2.trans (neg_le_neg hm)

/-- Spatial convexity of `x ↦ ψ(t, x)` on `[x_Λ(t), ∞)` for `Λ ∈ (0, 2]` and `t ≥ t⋆`. -/
theorem convexOn_psi_x {α r s p q κ L Λ t : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (hΛ : Λ ∈ Ioc 0 2) (ht : tStar α r ≤ t) :
    ConvexOn ℝ (Ici (xLevel α r s p q κ L Λ t)) (fun x ↦ psi α r s p q κ L t x) := by
  have hdiff : DifferentiableOn ℝ (fun x ↦ psi α r s p q κ L t x)
      (Ici (xLevel α r s p q κ L Λ t)) := fun x hx ↦
    (hasDerivAt_psi_x h hΛ ht hx).differentiableAt.differentiableWithinAt
  have hdiff2 : DifferentiableOn ℝ (deriv (fun x ↦ psi α r s p q κ L t x))
      (Ici (xLevel α r s p q κ L Λ t)) := fun x hx ↦
    (hasDerivAt_psi_xx h hΛ ht hx).differentiableAt.differentiableWithinAt
  refine convexOn_of_deriv2_nonneg (convex_Ici _) hdiff.continuousOn
    (hdiff.mono interior_subset) (hdiff2.mono interior_subset) fun x hx ↦ ?_
  simpa [Function.iterate_succ, Function.iterate_zero] using
    (deriv2_psi_x_bounds h hΛ ht (interior_subset hx)).1

/-- Spatial log-convexity of `x ↦ ψ(t, x)` (convexity of `x ↦ ln ψ(t, x)`) on `[x_Λ(t), ∞)`
for `Λ ∈ (0, 2]` and `t ≥ t⋆`. -/
theorem logConvexOn_psi_x {α r s p q κ L Λ t : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (hΛ : Λ ∈ Ioc 0 2) (ht : tStar α r ≤ t) :
    ConvexOn ℝ (Ici (xLevel α r s p q κ L Λ t)) (fun x ↦ Real.log (psi α r s p q κ L t x)) := by
  have hdiff : DifferentiableOn ℝ (fun x ↦ Real.log (psi α r s p q κ L t x))
      (Ici (xLevel α r s p q κ L Λ t)) := fun x hx ↦
    ((hasDerivAt_psi_x h hΛ ht hx).log psi_pos_of_xLevel_le.ne').differentiableAt
      |>.differentiableWithinAt
  have hdiff2 : DifferentiableOn ℝ (deriv (fun x ↦ Real.log (psi α r s p q κ L t x)))
      (Ici (xLevel α r s p q κ L Λ t)) := fun x hx ↦
    (hasDerivAt_deriv_log_psi h hΛ ht hx).differentiableAt.differentiableWithinAt
  refine convexOn_of_deriv2_nonneg (convex_Ici _) hdiff.continuousOn
    (hdiff.mono interior_subset) (hdiff2.mono interior_subset) fun x hx ↦ ?_
  simpa [Function.iterate_succ, Function.iterate_zero] using
    deriv2_log_psi_nonneg h hΛ ht (interior_subset hx)

/-! ### Section 5: Multiplicative shift estimates (`\label{lee2}`) -/

/-- Threshold time `t† = max(t⋆, (e / (κ C_L))^(1 / p))` above which
`1 - ln((1 + κ t^p) v₀(x)) ≤ 2s ln x` holds for all `x ≥ L`. -/
noncomputable def tDag (α r s p q κ L : ℝ) : ℝ :=
  max (tStar α r) ((Real.exp 1 / (κ * cL s q L)) ^ (1 / p))

theorem tDag_def (α r s p q κ L : ℝ) :
    tDag α r s p q κ L = max (tStar α r) ((Real.exp 1 / (κ * cL s q L)) ^ (1 / p)) := by rfl

/-- Comparison `t⋆ ≤ t†`. -/
theorem tStar_le_tDag {α r s p q κ L : ℝ} : tStar α r ≤ tDag α r s p q κ L := le_max_left _ _

private lemma one_sub_log_mul_v0_le_two_s_log_of_tDag {α r s p q κ L t x : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (ht : tDag α r s p q κ L ≤ t) (hx : L ≤ x) :
    1 - Real.log ((1 + κ * t ^ p) * v0 s q L x) ≤ 2 * s * Real.log x := by
  rw [tDag_def] at ht
  have ht_rpow : (Real.exp 1 / (κ * cL s q L)) ^ (1 / p) ≤ t := (le_max_right _ _).trans ht
  have hp := h.p_pos; have hκ := h.kappa_pos
  have hcL : 0 < cL s q L := cL_pos h.one_lt_L
  have hbase_pos : 0 < Real.exp 1 / (κ * cL s q L) := div_pos (Real.exp_pos 1) (mul_pos hκ hcL)
  have htp_ge : Real.exp 1 / (κ * cL s q L) ≤ t ^ p := by
    have hr := Real.rpow_le_rpow (Real.rpow_pos_of_pos hbase_pos _).le ht_rpow hp.le
    rwa [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hp.ne', Real.rpow_one] at hr
  have hprod_ge : Real.exp 1 ≤ (1 + κ * t ^ p) * cL s q L := by
    have hm := (div_le_iff₀ (mul_pos hκ hcL)).mp htp_ge
    nlinarith [hcL]
  have hx0 : 0 < x := h.L_pos.trans_le hx
  have hlogx_ge1 : 1 ≤ Real.log x :=
    (by norm_num : (1 : ℝ) ≤ 2).trans (h.two_le_log_L.trans (Real.log_le_log h.L_pos hx))
  have hlogq_ge1 : 1 ≤ Real.log x ^ q := Real.one_le_rpow hlogx_ge1 h.q_pos.le
  have hexp_le : Real.exp 1 / x ^ (2 * s) ≤ (1 + κ * t ^ p) * v0 s q L x := by
    rw [v0_of_ge hx, ← mul_div_assoc, ← mul_assoc]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hx0.le _)
    calc Real.exp 1 = Real.exp 1 * 1 := (mul_one _).symm
      _ ≤ ((1 + κ * t ^ p) * cL s q L) * Real.log x ^ q :=
          mul_le_mul hprod_ge hlogq_ge1 zero_le_one ((Real.exp_pos 1).le.trans hprod_ge)
  have hlog_ge := Real.log_le_log (div_pos (Real.exp_pos 1) (Real.rpow_pos_of_pos hx0 _)) hexp_le
  rw [Real.log_div (Real.exp_pos 1).ne' (Real.rpow_pos_of_pos hx0 _).ne',
    Real.log_exp, Real.log_rpow hx0] at hlog_ge
  linarith

private lemma one_sub_log_psi_ratio_weighted {α r s p q κ L t x z : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (ht : tStar α r ≤ t)
    (hx : xLevel α r s p q κ L 1 t + 1 ≤ x)
    (hz : z ∈ Ioo (1 / x) (min (1 / 2) ((x - xLevel α r s p q κ L 1 t) / x))) :
    1 - (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α /
        (1 - Real.log (psi α r s p q κ L t x)) ^ (α + 1) * (-2 * s * Real.log (1 - z)) -
      α * (α + 1) * ((1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (2 * α) /
        (1 - Real.log (psi α r s p q κ L t x)) ^ (2 * α + 2)) *
        (-2 * s * Real.log (1 - z)) ^ 2 ≤
      (1 - Real.log (psi α r s p q κ L t (x * (1 - z)))) /
        (1 - Real.log (psi α r s p q κ L t x)) := by
  have hα := h.alpha_pos; have hα1 : 0 < α + 1 := by linarith
  have h1_mem : (1 : ℝ) ∈ Ioc 0 2 := ⟨one_pos, one_le_two⟩
  set x₁ := xLevel α r s p q κ L 1 t
  have hx₁L : L < x₁ := xLevel_gt_L h h1_mem ht
  have hx₁_le : x₁ ≤ x := by linarith
  have hxL : L < x := hx₁L.trans_le hx₁_le
  have hx0 : 0 < x := h.L_pos.trans hxL
  have hz_pos : 0 < z := (one_div_pos.mpr hx0).trans hz.1
  have hz_half : z < 1 / 2 := hz.2.trans_le (min_le_left _ _)
  have hz_bound : z < (x - x₁) / x := hz.2.trans_le (min_le_right _ _)
  have h1z_pos : 0 < 1 - z := by linarith
  have hx1z_gt : x₁ < x * (1 - z) := by
    have := (lt_div_iff₀ hx0).mp hz_bound; nlinarith
  have hx1z_L : L < x * (1 - z) := hx₁L.trans hx1z_gt
  set P_x := 1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)
  set P_xz := 1 - Real.log ((1 + κ * t ^ p) * v0 s q L (x * (1 - z)))
  set S_x := 1 - Real.log (psi α r s p q κ L t x)
  set S_xz := 1 - Real.log (psi α r s p q κ L t (x * (1 - z)))
  have hPx_rad := psiRadicand_pos_of_xLevel_le h h1_mem ht hx₁_le
  have hPxz_rad := psiRadicand_pos_of_xLevel_le h h1_mem ht hx1z_gt.le
  have hPx_pos : 0 < P_x := hPx_rad.1
  have hPxz_pos : 0 < P_xz := hPxz_rad.1
  have hSx_ge1 : 1 ≤ S_x := by
    simpa [S_x, Real.log_one] using one_sub_log_psi_ge_of_xLevel_le h h1_mem ht hx₁_le
  have hSxz_ge1 : 1 ≤ S_xz := by
    simpa [S_xz, Real.log_one] using one_sub_log_psi_ge_of_xLevel_le h h1_mem ht hx1z_gt.le
  have hSx_pos : 0 < S_x := zero_lt_one.trans_le hSx_ge1
  have hSxz_pos : 0 < S_xz := zero_lt_one.trans_le hSxz_ge1
  have hPxz_le_Px : P_xz ≤ P_x := by
    have ht_pos : 0 < t := (tStar_pos hα h.r_pos).trans_le ht
    have h1kt : 0 < 1 + κ * t ^ p := by
      linarith [mul_pos h.kappa_pos (Real.rpow_pos_of_pos ht_pos p)]
    have hmul := mul_le_mul_of_nonneg_left
      (antitone_v0 h.s_pos h.q_pos h.exp_two_le_L h.two_mul_q_le (by nlinarith : x * (1 - z) ≤ x))
      h1kt.le
    dsimp [P_xz, P_x]; linarith [Real.log_le_log (mul_v0_pos_of_xLevel_le h ht) hmul]
  have hP_diff_le : P_x - P_xz ≤ -2 * s * Real.log (1 - z) := by
    have hlogx_pos : 0 < Real.log x := h.log_L_pos.trans_le (Real.log_le_log h.L_pos hxL.le)
    have hlogxz_pos : 0 < Real.log (x * (1 - z)) :=
      h.log_L_pos.trans_le (Real.log_le_log h.L_pos hx1z_L.le)
    have hlog_le : Real.log (x * (1 - z)) ^ q ≤ Real.log x ^ q :=
      Real.rpow_le_rpow hlogxz_pos.le
        (Real.log_le_log (mul_pos hx0 h1z_pos) (by nlinarith)) h.q_pos.le
    have hv_div : v0 s q L (x * (1 - z)) / v0 s q L x ≤ (1 - z) ^ (-2 * s) := by
      rw [v0_of_ge hx1z_L.le, v0_of_ge hxL.le, Real.mul_rpow hx0.le h1z_pos.le,
        show -2 * s = -(2 * s) by ring, Real.rpow_neg h1z_pos.le]
      have hcL_pos : 0 < cL s q L := cL_pos h.one_lt_L
      calc (cL s q L * Real.log (x * (1 - z)) ^ q / (x ^ (2 * s) * (1 - z) ^ (2 * s))) /
            (cL s q L * Real.log x ^ q / x ^ (2 * s))
          ≤ (cL s q L * Real.log x ^ q / (x ^ (2 * s) * (1 - z) ^ (2 * s))) /
              (cL s q L * Real.log x ^ q / x ^ (2 * s)) :=
            div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlog_le hcL_pos.le) (by positivity)) (by positivity)
        _ = ((1 - z) ^ (2 * s))⁻¹ := by
            have : cL s q L ≠ 0 := hcL_pos.ne'
            have : Real.log x ^ q ≠ 0 := (Real.rpow_pos_of_pos hlogx_pos q).ne'
            have : x ^ (2 * s) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
            have : (1 - z) ^ (2 * s) ≠ 0 := (Real.rpow_pos_of_pos h1z_pos _).ne'
            field_simp
    have hdiff_eq : P_x - P_xz = Real.log (v0 s q L (x * (1 - z)) / v0 s q L x) := by
      have ht_pos : 0 < t := (tStar_pos hα h.r_pos).trans_le ht
      have h1kt_ne : 1 + κ * t ^ p ≠ 0 := by
        have := mul_pos h.kappa_pos (Real.rpow_pos_of_pos ht_pos p); positivity
      have hvx_ne : v0 s q L x ≠ 0 := (v0_pos h.one_lt_L x).ne'
      have hvxz_ne : v0 s q L (x * (1 - z)) ≠ 0 := (v0_pos h.one_lt_L (x * (1 - z))).ne'
      dsimp [P_x, P_xz]
      rw [Real.log_mul h1kt_ne hvx_ne, Real.log_mul h1kt_ne hvxz_ne, Real.log_div hvxz_ne hvx_ne]
      ring
    rw [hdiff_eq]
    calc Real.log (v0 s q L (x * (1 - z)) / v0 s q L x)
        ≤ Real.log ((1 - z) ^ (-2 * s)) :=
          Real.log_le_log (div_pos (v0_pos h.one_lt_L _) (v0_pos h.one_lt_L _)) hv_div
      _ = -2 * s * Real.log (1 - z) := Real.log_rpow h1z_pos (-2 * s)
  have hSx_pow : S_x ^ (α + 1) = P_x ^ (α + 1) - r * (α + 1) * t := by
    dsimp [S_x, P_x]; rw [one_sub_log_psi_eq,
      ← Real.rpow_mul ((by simpa [Real.log_one] using hPx_rad.2 : (1 : ℝ) ≤ _).trans' zero_le_one),
      one_div_mul_cancel hα1.ne', Real.rpow_one]
  have hSxz_pow : S_xz ^ (α + 1) = P_xz ^ (α + 1) - r * (α + 1) * t := by
    dsimp [S_xz, P_xz]; rw [one_sub_log_psi_eq,
      ← Real.rpow_mul ((by simpa [Real.log_one] using hPxz_rad.2 : (1 : ℝ) ≤ _).trans' zero_le_one),
      one_div_mul_cancel hα1.ne', Real.rpow_one]
  set Y := (P_x ^ (α + 1) - P_xz ^ (α + 1)) / S_x ^ (α + 1)
  have hY_nonneg : 0 ≤ Y := div_nonneg
    (sub_nonneg.mpr (Real.rpow_le_rpow hPxz_pos.le hPxz_le_Px hα1.le))
    (Real.rpow_nonneg hSx_pos.le _)
  have h1Y_eq : 1 - Y = (S_xz / S_x) ^ (α + 1) := by
    dsimp [Y]; rw [one_sub_div (Real.rpow_pos_of_pos hSx_pos _).ne',
      Real.div_rpow hSxz_pos.le hSx_pos.le, hSx_pow, hSxz_pow]
    congr 1; ring
  have hY_le1 : Y ≤ 1 := by
    have : 0 ≤ 1 - Y := h1Y_eq ▸ Real.rpow_nonneg (div_nonneg hSxz_pos.le hSx_pos.le) _
    linarith
  have hratio_eq : S_xz / S_x = (1 - Y) ^ (1 / (α + 1)) := by
    rw [h1Y_eq, ← Real.rpow_mul (div_nonneg hSxz_pos.le hSx_pos.le),
      mul_one_div_cancel hα1.ne', Real.rpow_one]
  set u := (P_x - P_xz) / P_x
  have hu_le1 : u ≤ 1 := (div_le_one hPx_pos).mpr (by linarith)
  have hPxz_u : P_xz = P_x * (1 - u) := by
    have : P_x ≠ 0 := hPx_pos.ne'; dsimp [u]; field_simp; ring
  have hnum_le : P_x ^ (α + 1) - P_xz ^ (α + 1) ≤
      (α + 1) * P_x ^ α * (-2 * s * Real.log (1 - z)) := by
    have hbern : 1 - (1 - u) ^ (α + 1) ≤ (α + 1) * u := by
      linarith [Papers.arxiv_2412_06505.one_sub_rpow_ge_linear (p := α + 1) (by linarith) hu_le1]
    have h1u_pos : 0 < 1 - u := by
      have : P_x * (1 - u) = P_xz := hPxz_u.symm
      nlinarith
    calc P_x ^ (α + 1) - P_xz ^ (α + 1)
        = P_x ^ (α + 1) * (1 - (1 - u) ^ (α + 1)) := by
          rw [hPxz_u, Real.mul_rpow hPx_pos.le h1u_pos.le]; ring
      _ ≤ P_x ^ (α + 1) * ((α + 1) * u) :=
          mul_le_mul_of_nonneg_left hbern (Real.rpow_nonneg hPx_pos.le _)
      _ = (α + 1) * P_x ^ α * (P_x - P_xz) := by
          dsimp [u]; rw [Real.rpow_add_one hPx_pos.ne']
          have : P_x ≠ 0 := hPx_pos.ne'; field_simp
      _ ≤ (α + 1) * P_x ^ α * (-2 * s * Real.log (1 - z)) :=
          mul_le_mul_of_nonneg_left hP_diff_le (by positivity)
  set E := P_x ^ α / S_x ^ (α + 1) * (-2 * s * Real.log (1 - z))
  have hlog_neg : Real.log (1 - z) < 0 := Real.log_neg h1z_pos (by linarith)
  have hE_nonneg : 0 ≤ E :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg hPx_pos.le _) (Real.rpow_nonneg hSx_pos.le _))
      (by nlinarith [h.s_pos])
  have hY_le_E : Y ≤ (α + 1) * E := by
    dsimp [Y, E]
    calc (P_x ^ (α + 1) - P_xz ^ (α + 1)) / S_x ^ (α + 1)
        ≤ ((α + 1) * P_x ^ α * (-2 * s * Real.log (1 - z))) / S_x ^ (α + 1) :=
          div_le_div_of_nonneg_right hnum_le (Real.rpow_nonneg hSx_pos.le _)
      _ = (α + 1) * (P_x ^ α / S_x ^ (α + 1) * (-2 * s * Real.log (1 - z))) := by ring
  have hquad := Papers.arxiv_2412_06505.one_sub_rpow_ge_quad (n := 1 / (α + 1))
    (by positivity) ((div_le_one hα1).mpr (by linarith)) hY_nonneg hY_le1
  rw [show 1 - 1 / (α + 1) = α / (α + 1) by field_simp; ring] at hquad
  have h1_le : 1 / (α + 1) * Y ≤ E := by
    calc 1 / (α + 1) * Y ≤ 1 / (α + 1) * ((α + 1) * E) :=
          mul_le_mul_of_nonneg_left hY_le_E (by positivity)
      _ = E := by field_simp
  have h2_le : α / (α + 1) * Y ^ 2 ≤ α * (α + 1) * E ^ 2 := by
    calc α / (α + 1) * Y ^ 2 ≤ α / (α + 1) * ((α + 1) * E) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY_nonneg hY_le_E 2) (by positivity)
      _ = α * (α + 1) * E ^ 2 := by field_simp
  have hE_sq : E ^ 2 = (P_x ^ (2 * α) / S_x ^ (2 * α + 2)) * (-2 * s * Real.log (1 - z)) ^ 2 := by
    dsimp [E]; rw [mul_pow, div_pow, ← Real.rpow_natCast (P_x ^ α),
      ← Real.rpow_natCast (S_x ^ (α + 1)), ← Real.rpow_mul hPx_pos.le,
      ← Real.rpow_mul hSx_pos.le]
    push_cast; congr 1; congr 1 <;> congr 1 <;> ring
  rw [hE_sq, ← mul_assoc] at h2_le
  rw [hratio_eq]
  linarith

/-- Lower bound on `(1 - ln ψ(t, x(1 - z))) / (1 - ln ψ(t, x))` for `t ≥ t†`,
`x ≥ x₁(t) + 1`, and `z ∈ (1 / x, min(1 / 2, (x - x₁(t)) / x))`. -/
theorem one_sub_log_psi_mul_one_sub_div_ge {α r s p q κ L t x z : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (ht : tDag α r s p q κ L ≤ t)
    (hx : xLevel α r s p q κ L 1 t + 1 ≤ x)
    (hz : z ∈ Ioo (1 / x) (min (1 / 2) ((x - xLevel α r s p q κ L 1 t) / x))) :
    1 - 2 * (2 * s) ^ (α + 1) * Real.log x ^ α * z -
        cAlpha α s * Real.log x ^ (2 * α) * z ^ 2 ≤
      (1 - Real.log (psi α r s p q κ L t (x * (1 - z)))) /
        (1 - Real.log (psi α r s p q κ L t x)) := by
  have htStar : tStar α r ≤ t := tStar_le_tDag.trans ht
  have h1_mem : (1 : ℝ) ∈ Ioc 0 2 := ⟨one_pos, one_le_two⟩
  have hx₁_le : xLevel α r s p q κ L 1 t ≤ x := by linarith
  have hxL : L < x := (xLevel_gt_L h h1_mem htStar).trans_le hx₁_le
  have hx0 : 0 < x := h.L_pos.trans hxL
  have hlogx_pos : 0 < Real.log x := h.log_L_pos.trans_le (Real.log_le_log h.L_pos hxL.le)
  have hz_pos : 0 < z := (one_div_pos.mpr hx0).trans hz.1
  have hz_half : z ≤ 1 / 2 := (hz.2.trans_le (min_le_left _ _)).le
  have h1z_pos : 0 < 1 - z := by linarith
  have hw := one_sub_log_psi_ratio_weighted h htStar hx hz
  have hP_pos := (psiRadicand_pos_of_xLevel_le h h1_mem htStar hx₁_le).1
  have hP_le := one_sub_log_mul_v0_le_two_s_log_of_tDag h ht hxL.le
  have hSx_ge1 : 1 ≤ 1 - Real.log (psi α r s p q κ L t x) := by
    simpa [Real.log_one] using one_sub_log_psi_ge_of_xLevel_le h h1_mem htStar hx₁_le
  have h2s_pos : 0 < 2 * s := mul_pos two_pos h.s_pos
  have hlog1z_pos : 0 ≤ -Real.log (1 - z) :=
    neg_nonneg.mpr (Real.log_nonpos h1z_pos.le (by linarith))
  have h2slog_le : -2 * s * Real.log (1 - z) ≤ 2 * (2 * s) * z := by
    calc -2 * s * Real.log (1 - z) = (2 * s) * (-Real.log (1 - z)) := by ring
      _ ≤ (2 * s) * (2 * z) :=
          mul_le_mul_of_nonneg_left (neg_log_one_sub_le_two_mul hz_pos.le hz_half) h2s_pos.le
      _ = 2 * (2 * s) * z := by ring
  have h2slog_nonneg : 0 ≤ -2 * s * Real.log (1 - z) := by
    linarith [mul_nonneg h2s_pos.le hlog1z_pos]
  have ht1 : (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α /
        (1 - Real.log (psi α r s p q κ L t x)) ^ (α + 1) * (-2 * s * Real.log (1 - z)) ≤
      2 * (2 * s) ^ (α + 1) * Real.log x ^ α * z := by
    have hdiv_le : (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α /
        (1 - Real.log (psi α r s p q κ L t x)) ^ (α + 1) ≤
        (2 * s) ^ α * Real.log x ^ α := by
      refine (div_le_self (Real.rpow_nonneg hP_pos.le α)
        (Real.one_le_rpow hSx_ge1 (by linarith [h.alpha_pos]))).trans ?_
      rw [← Real.mul_rpow h2s_pos.le hlogx_pos.le]
      exact Real.rpow_le_rpow hP_pos.le hP_le h.alpha_pos.le
    calc (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α /
          (1 - Real.log (psi α r s p q κ L t x)) ^ (α + 1) * (-2 * s * Real.log (1 - z))
        ≤ ((2 * s) ^ α * Real.log x ^ α) * (2 * (2 * s) * z) :=
          mul_le_mul hdiv_le h2slog_le h2slog_nonneg (by positivity)
      _ = 2 * (2 * s) ^ (α + 1) * Real.log x ^ α * z := by
          rw [Real.rpow_add_one h2s_pos.ne']; ring
  have ht2 : α * (α + 1) * ((1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (2 * α) /
        (1 - Real.log (psi α r s p q κ L t x)) ^ (2 * α + 2)) *
        (-2 * s * Real.log (1 - z)) ^ 2 ≤
      cAlpha α s * Real.log x ^ (2 * α) * z ^ 2 := by
    have hdiv_le : (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (2 * α) /
        (1 - Real.log (psi α r s p q κ L t x)) ^ (2 * α + 2) ≤
        (2 * s) ^ (2 * α) * Real.log x ^ (2 * α) := by
      refine (div_le_self (Real.rpow_nonneg hP_pos.le _)
        (Real.one_le_rpow hSx_ge1 (by linarith [h.alpha_pos]))).trans ?_
      rw [← Real.mul_rpow h2s_pos.le hlogx_pos.le]
      exact Real.rpow_le_rpow hP_pos.le hP_le (by linarith [h.alpha_pos])
    have hsq_le : (-2 * s * Real.log (1 - z)) ^ 2 ≤ 4 * (2 * s) ^ (2 : ℝ) * z ^ 2 := by
      calc (-2 * s * Real.log (1 - z)) ^ 2 ≤ (2 * (2 * s) * z) ^ 2 :=
            pow_le_pow_left₀ h2slog_nonneg h2slog_le 2
        _ = 4 * (2 * s) ^ (2 : ℝ) * z ^ 2 := by rw [Real.rpow_two]; ring
    have hm := mul_le_mul hdiv_le hsq_le (sq_nonneg _) (by positivity)
    have hα_nonneg : 0 ≤ α * (α + 1) := by have := h.alpha_pos; positivity
    calc α * (α + 1) * ((1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (2 * α) /
          (1 - Real.log (psi α r s p q κ L t x)) ^ (2 * α + 2)) *
          (-2 * s * Real.log (1 - z)) ^ 2
        = α * (α + 1) * (((1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (2 * α) /
            (1 - Real.log (psi α r s p q κ L t x)) ^ (2 * α + 2)) *
            (-2 * s * Real.log (1 - z)) ^ 2) := by ring
      _ ≤ α * (α + 1) * (((2 * s) ^ (2 * α) * Real.log x ^ (2 * α)) *
            (4 * (2 * s) ^ (2 : ℝ) * z ^ 2)) := mul_le_mul_of_nonneg_left hm hα_nonneg
      _ = cAlpha α s * Real.log x ^ (2 * α) * z ^ 2 := by
          rw [cAlpha_def, Real.rpow_add h2s_pos (2 * α) 2]; ring
  linarith

/-- Sharper quadratic exponential upper bound on `ψ(t, x(1 - z)) / ψ(t, x)` for `t ≥ t†`,
`x ≥ x₁(t) + 1`, and `z ∈ (1 / x, min(1 / 2, (x - x₁(t)) / x))`. -/
theorem psi_mul_one_sub_div_le_exp_sq {α r s p q κ L t x z : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (ht : tDag α r s p q κ L ≤ t)
    (hx : xLevel α r s p q κ L 1 t + 1 ≤ x)
    (hz : z ∈ Ioo (1 / x) (min (1 / 2) ((x - xLevel α r s p q κ L 1 t) / x))) :
    psi α r s p q κ L t (x * (1 - z)) / psi α r s p q κ L t x ≤
      Real.exp (2 * (2 * s) ^ (α + 1) * Real.log x ^ α * z +
        cAlpha α s * Real.log x ^ (2 * α) * z ^ 2) := by
  have htStar : tStar α r ≤ t := tStar_le_tDag.trans ht
  have h1_mem : (1 : ℝ) ∈ Ioc 0 2 := ⟨one_pos, one_le_two⟩
  have hx₁_le : xLevel α r s p q κ L 1 t ≤ x := by linarith
  have hxL : L < x := (xLevel_gt_L h h1_mem htStar).trans_le hx₁_le
  have hx0 : 0 < x := h.L_pos.trans hxL
  have hlogx_pos : 0 < Real.log x := h.log_L_pos.trans_le (Real.log_le_log h.L_pos hxL.le)
  have hz_pos : 0 < z := (one_div_pos.mpr hx0).trans hz.1
  have hz_half : z ≤ 1 / 2 := (hz.2.trans_le (min_le_left _ _)).le
  have h1z_pos : 0 < 1 - z := by linarith
  set S_x := 1 - Real.log (psi α r s p q κ L t x)
  have hSx_ge1 : 1 ≤ S_x := by
    simpa [S_x, Real.log_one] using one_sub_log_psi_ge_of_xLevel_le h h1_mem htStar hx₁_le
  have hSx_pos : 0 < S_x := zero_lt_one.trans_le hSx_ge1
  have hw := one_sub_log_psi_ratio_weighted h htStar hx hz
  have hsub_le : 1 - (1 - Real.log (psi α r s p q κ L t (x * (1 - z)))) / S_x ≤
      (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α / S_x ^ (α + 1) *
        (-2 * s * Real.log (1 - z)) +
      α * (α + 1) * ((1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (2 * α) /
        S_x ^ (2 * α + 2)) * (-2 * s * Real.log (1 - z)) ^ 2 := by
    dsimp [S_x]; linarith
  have hmul_Sx := mul_le_mul_of_nonneg_left hsub_le hSx_pos.le
  have hlhs : S_x * (1 - (1 - Real.log (psi α r s p q κ L t (x * (1 - z)))) / S_x) =
      Real.log (psi α r s p q κ L t (x * (1 - z))) -
        Real.log (psi α r s p q κ L t x) := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hSx_pos.ne']; dsimp [S_x]; ring
  have hP_pos := (psiRadicand_pos_of_xLevel_le h h1_mem htStar hx₁_le).1
  have hP_le := one_sub_log_mul_v0_le_two_s_log_of_tDag h ht hxL.le
  have h2s_pos : 0 < 2 * s := mul_pos two_pos h.s_pos
  have h2slog_nonneg : 0 ≤ -2 * s * Real.log (1 - z) := by
    have := Real.log_nonpos h1z_pos.le (by linarith)
    nlinarith
  have h2slog_le : -2 * s * Real.log (1 - z) ≤ 2 * (2 * s) * z := by
    calc -2 * s * Real.log (1 - z) = (2 * s) * (-Real.log (1 - z)) := by ring
      _ ≤ (2 * s) * (2 * z) :=
          mul_le_mul_of_nonneg_left (neg_log_one_sub_le_two_mul hz_pos.le hz_half) h2s_pos.le
      _ = 2 * (2 * s) * z := by ring
  have hrhs1 : S_x * ((1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α / S_x ^ (α + 1) *
        (-2 * s * Real.log (1 - z))) ≤
      2 * (2 * s) ^ (α + 1) * Real.log x ^ α * z := by
    have hcancel : S_x * ((1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α / S_x ^ (α + 1) *
        (-2 * s * Real.log (1 - z))) =
        ((1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α / S_x ^ α) *
          (-2 * s * Real.log (1 - z)) := by
      rw [Real.rpow_add_one hSx_pos.ne']
      have : S_x ≠ 0 := hSx_pos.ne'
      have : S_x ^ α ≠ 0 := (Real.rpow_pos_of_pos hSx_pos α).ne'
      field_simp
    rw [hcancel]
    have hdiv_le : (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α / S_x ^ α ≤
        (2 * s) ^ α * Real.log x ^ α := by
      refine (div_le_self (Real.rpow_nonneg hP_pos.le α)
        (Real.one_le_rpow hSx_ge1 h.alpha_pos.le)).trans ?_
      rw [← Real.mul_rpow h2s_pos.le hlogx_pos.le]
      exact Real.rpow_le_rpow hP_pos.le hP_le h.alpha_pos.le
    calc ((1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ α / S_x ^ α) *
          (-2 * s * Real.log (1 - z))
        ≤ ((2 * s) ^ α * Real.log x ^ α) * (2 * (2 * s) * z) :=
          mul_le_mul hdiv_le h2slog_le h2slog_nonneg (by positivity)
      _ = 2 * (2 * s) ^ (α + 1) * Real.log x ^ α * z := by
          rw [Real.rpow_add_one h2s_pos.ne']; ring
  have hrhs2 : S_x * (α * (α + 1) * ((1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (2 * α) /
        S_x ^ (2 * α + 2)) * (-2 * s * Real.log (1 - z)) ^ 2) ≤
      cAlpha α s * Real.log x ^ (2 * α) * z ^ 2 := by
    have hcancel : S_x * (α * (α + 1) *
        ((1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (2 * α) / S_x ^ (2 * α + 2)) *
        (-2 * s * Real.log (1 - z)) ^ 2) =
        α * (α + 1) * (((1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (2 * α) /
          S_x ^ (2 * α + 1)) * (-2 * s * Real.log (1 - z)) ^ 2) := by
      rw [show (2 * α + 2 : ℝ) = (2 * α + 1) + 1 by ring, Real.rpow_add_one hSx_pos.ne']
      have : S_x ≠ 0 := hSx_pos.ne'
      have : S_x ^ (2 * α + 1) ≠ 0 := (Real.rpow_pos_of_pos hSx_pos (2 * α + 1)).ne'
      field_simp
    rw [hcancel]
    have hdiv_le : (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (2 * α) /
        S_x ^ (2 * α + 1) ≤ (2 * s) ^ (2 * α) * Real.log x ^ (2 * α) := by
      refine (div_le_self (Real.rpow_nonneg hP_pos.le _)
        (Real.one_le_rpow hSx_ge1 (by linarith [h.alpha_pos]))).trans ?_
      rw [← Real.mul_rpow h2s_pos.le hlogx_pos.le]
      exact Real.rpow_le_rpow hP_pos.le hP_le (by linarith [h.alpha_pos])
    have hsq_le : (-2 * s * Real.log (1 - z)) ^ 2 ≤ 4 * (2 * s) ^ (2 : ℝ) * z ^ 2 := by
      calc (-2 * s * Real.log (1 - z)) ^ 2 ≤ (2 * (2 * s) * z) ^ 2 :=
            pow_le_pow_left₀ h2slog_nonneg h2slog_le 2
        _ = 4 * (2 * s) ^ (2 : ℝ) * z ^ 2 := by rw [Real.rpow_two]; ring
    have hm := mul_le_mul hdiv_le hsq_le (sq_nonneg _) (by positivity)
    have hα_nonneg : 0 ≤ α * (α + 1) := by have := h.alpha_pos; positivity
    calc α * (α + 1) * (((1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (2 * α) /
          S_x ^ (2 * α + 1)) * (-2 * s * Real.log (1 - z)) ^ 2)
        ≤ α * (α + 1) * (((2 * s) ^ (2 * α) * Real.log x ^ (2 * α)) *
            (4 * (2 * s) ^ (2 : ℝ) * z ^ 2)) := mul_le_mul_of_nonneg_left hm hα_nonneg
      _ = cAlpha α s * Real.log x ^ (2 * α) * z ^ 2 := by
          rw [cAlpha_def, Real.rpow_add h2s_pos (2 * α) 2]; ring
  rw [mul_add] at hmul_Sx
  calc psi α r s p q κ L t (x * (1 - z)) / psi α r s p q κ L t x
      = Real.exp (Real.log (psi α r s p q κ L t (x * (1 - z))) -
          Real.log (psi α r s p q κ L t x)) := by
        rw [Real.exp_sub, Real.exp_log psi_pos_of_xLevel_le, Real.exp_log psi_pos_of_xLevel_le]
    _ ≤ Real.exp (2 * (2 * s) ^ (α + 1) * Real.log x ^ α * z +
          cAlpha α s * Real.log x ^ (2 * α) * z ^ 2) :=
        Real.exp_le_exp.mpr (by linarith)

/-- Linearized exponential upper bound on `ψ(t, x(1 - z)) / ψ(t, x)` for `t ≥ t†`,
`x ≥ x₁(t) + 1`, and `z ∈ (1 / x, min(1 / 2, (x - x₁(t)) / x))`. -/
theorem psi_mul_one_sub_div_le_exp {α r s p q κ L t x z : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (ht : tDag α r s p q κ L ≤ t)
    (hx : xLevel α r s p q κ L 1 t + 1 ≤ x)
    (hz : z ∈ Ioo (1 / x) (min (1 / 2) ((x - xLevel α r s p q κ L 1 t) / x))) :
    psi α r s p q κ L t (x * (1 - z)) / psi α r s p q κ L t x ≤
      Real.exp (2 * (2 * s) ^ (α + 1) * Real.log x ^ α * z +
        cAlpha α s * Real.log x ^ (2 * α) * z) := by
  have htStar : tStar α r ≤ t := tStar_le_tDag.trans ht
  have h1_mem : (1 : ℝ) ∈ Ioc 0 2 := ⟨one_pos, one_le_two⟩
  have hxL : L < x := (xLevel_gt_L h h1_mem htStar).trans_le (by linarith)
  have hx0 : 0 < x := h.L_pos.trans hxL
  have hlogx_pos : 0 < Real.log x := h.log_L_pos.trans_le (Real.log_le_log h.L_pos hxL.le)
  have hz_pos : 0 < z := (one_div_pos.mpr hx0).trans hz.1
  have hz_half : z < 1 / 2 := hz.2.trans_le (min_le_left _ _)
  have hsq_le : z ^ 2 ≤ z := by nlinarith
  have hc_nonneg : 0 ≤ cAlpha α s * Real.log x ^ (2 * α) :=
    mul_nonneg (cAlpha_pos h.alpha_pos h.s_pos).le (Real.rpow_nonneg hlogx_pos.le _)
  refine (psi_mul_one_sub_div_le_exp_sq h ht hx hz).trans (Real.exp_le_exp.mpr ?_)
  linarith [mul_le_mul_of_nonneg_left hsq_le hc_nonneg]

/-- Existential multiplicative shift bounds for `1 - ln ψ` and `ψ` on `[t†, ∞) × [x₁(t) + 1, ∞)`
and `z ∈ (1 / x, min(1 / 2, (x - x₁(t)) / x))`. -/
theorem exists_psi_shift_bounds {α r s p q κ L : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) :
    ∃ t₁ ≥ tStar α r, ∀ t ≥ t₁, ∀ x ≥ xLevel α r s p q κ L 1 t + 1,
      ∀ z ∈ Ioo (1 / x) (min (1 / 2) ((x - xLevel α r s p q κ L 1 t) / x)),
        1 - 2 * (2 * s) ^ (α + 1) * Real.log x ^ α * z -
            cAlpha α s * Real.log x ^ (2 * α) * z ^ 2 ≤
          (1 - Real.log (psi α r s p q κ L t (x * (1 - z)))) /
            (1 - Real.log (psi α r s p q κ L t x)) ∧
        psi α r s p q κ L t (x * (1 - z)) / psi α r s p q κ L t x ≤
          Real.exp (2 * (2 * s) ^ (α + 1) * Real.log x ^ α * z +
            cAlpha α s * Real.log x ^ (2 * α) * z ^ 2) ∧
        psi α r s p q κ L t (x * (1 - z)) / psi α r s p q κ L t x ≤
          Real.exp (2 * (2 * s) ^ (α + 1) * Real.log x ^ α * z +
            cAlpha α s * Real.log x ^ (2 * α) * z) :=
  ⟨tDag α r s p q κ L, tStar_le_tDag, fun _ ht _ hx _ hz ↦
    ⟨one_sub_log_psi_mul_one_sub_div_ge h ht hx hz,
      psi_mul_one_sub_div_le_exp_sq h ht hx hz,
      psi_mul_one_sub_div_le_exp h ht hx hz⟩⟩

end Papers.arxiv_2412_06505.ExpUpper

end
