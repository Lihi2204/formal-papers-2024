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

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2412_06505.AlgUpperODE

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Algebraic-Acceleration Upper-Bound Spatial Estimates (`arXiv:2412.06505v1`, §3.1.1 & Appendix A.1)

This module formalizes the time and spatial derivatives, convexity, log-convexity, second-derivative
bounds, and multiplicative-shift ratio estimates for the characteristic ODE profile `w(t, x)` used
to construct the algebraic-acceleration super-solution in Section 3.1.1 and Appendix A.1 of Emeric
Bouin, Jérôme Coville, and Xi Zhang, *Acceleration or finite speed propagation in
integro-differential equations with logarithmic Allee effect* (`arXiv:2412.06505v1`).

## Main declarations

- `Papers.«arxiv-2412.06505».AlgUpper.antitoneOn_w`, `Papers.«arxiv-2412.06505».AlgUpper.w_ge_v0`,
  `Papers.«arxiv-2412.06505».AlgUpper.hasDerivAt_w_t`,
  `Papers.«arxiv-2412.06505».AlgUpper.hasDerivAt_w_x`,
  `Papers.«arxiv-2412.06505».AlgUpper.hasDerivAt_deriv_log_w`,
  `Papers.«arxiv-2412.06505».AlgUpper.deriv2_log_w_nonneg`,
  `Papers.«arxiv-2412.06505».AlgUpper.hasDerivAt_w_xx`,
  `Papers.«arxiv-2412.06505».AlgUpper.c0Const`, `Papers.«arxiv-2412.06505».AlgUpper.w_xx_bounds`,
  `Papers.«arxiv-2412.06505».AlgUpper.exists_w_xx_bounds`,
  `Papers.«arxiv-2412.06505».AlgUpper.convexOn_w`,
  `Papers.«arxiv-2412.06505».AlgUpper.logConvexOn_w`: spatial monotonicity, ODE identity, first
  and second
  spatial derivatives, convexity, log-convexity, and uniform `∂²_x w` bounds on `[x_Λ(t), ∞)`.
- `Papers.«arxiv-2412.06505».AlgUpper.cAlphaBeta`,
  `Papers.«arxiv-2412.06505».AlgUpper.one_sub_log_w_ratio_ge_weighted`,
  `Papers.«arxiv-2412.06505».AlgUpper.one_sub_log_w_ratio_ge`,
  `Papers.«arxiv-2412.06505».AlgUpper.w_ratio_le_exp`,
  `Papers.«arxiv-2412.06505».AlgUpper.w_shift_ratio_bounds`: multiplicative-shift ratio bounds for
  `1 - log w` and `w` on `{z : 1 / x < z < 1 - x_1(t) / x}`.

## Source correspondence

- Lemma 3.2 (`\label{lewxx}`, `lines 774–789`; proof in Appendix A.1, `lines 2997–3058`):
  `antitoneOn_w`, `w_le_level`, `w_ge_v0` (`\eqref{apubwv0}`), `hasDerivAt_w_t`,
  `hasDerivAt_w_x` (`\label{wx0}`, `\label{wx}`), `hasDerivAt_deriv_log_w`, `deriv2_log_w_nonneg`,
  `hasDerivAt_w_xx` (`\label{wxx}`), `c0Const`, `w_xx_bounds`, `exists_w_xx_bounds`
  (`\label{apubwxxe}`), `convexOn_w`, `logConvexOn_w`.
- Lemma 3.3 (`\label{asuble1}`, `lines 792–805`; proof in Appendix A.1, `lines 3064–3125`):
  `cAlphaBeta`, `one_sub_log_w_ratio_ge_weighted`, `one_sub_log_w_ratio_ge`, `w_ratio_le_exp`,
  `w_shift_ratio_bounds`.

## Formalization Notes

- **Cutoff threshold on `L` for `-φ_0'' ≥ 0` and log-convexity in Lemma 3.2 (`\label{lewxx}`,
  `arXiv:2412.06505v1`, lines 718, 3041, and 3055)**: Line 718 states
  `L ≥ max((p / β)^{1 / β}, 1, a)`, whereas lines 3041 and 3055 require
  `0 ≤ -φ_0''(x) = β(1 - β)x^{β - 2} - p x^{-2}` on `(L, ∞)` to conclude non-negativity of
  `∂²_x (log w)` and `∂²_x w`. These estimates hold under the cutoff `p ≤ β * (1 - β) * L ^ β`
  encoded in `IsAlgUpperAdmissible`.
-/

@[expose] public section

namespace Papers.arxiv_2412_06505.AlgUpper

/-! ### ODE, Spatial Derivatives, Convexity, and Log-Convexity -/

private lemma one_sub_log_two_pos : 0 < 1 - Real.log 2 := by
  have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (x := 1) one_ne_zero]
  linarith [(Real.log_lt_iff_lt_exp (by norm_num)).mpr h2]

/-- Spatial antitonicity of `w(t, ·)` on `[x_Λ(t), ∞)` for `Λ ∈ (0, 2]` and `t ≥ tStar α r`. -/
theorem antitoneOn_w {α β r ρ p L Λ t : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (hΛ : Λ ∈ Set.Ioc (0 : ℝ) 2) (ht : tStar α r ≤ t) :
    AntitoneOn (fun x ↦ w α β ρ p L t x) (Set.Ici (xLevel α β ρ p L Λ t)) := by
  intro x₁ hx₁ x₂ _ hx
  have ha1 : 0 < α + 1 := by linarith [hP.alpha_pos]
  refine Real.exp_le_exp.mpr (sub_le_sub_left ?_ 1)
  have hlog_le := Real.log_le_log (v0_pos hP.L_pos x₂)
    (antitone_v0 hP.beta_pos hP.L_pos hP.p_le_beta_L hx)
  have h1log_nonneg : 0 ≤ 1 - Real.log (v0 β p L x₁) := by
    linarith [one_le_one_sub_log_v0 hP.beta_pos hP.L_pos hP.p_le_beta_L x₁]
  have hrpow1 := Real.rpow_le_rpow h1log_nonneg (sub_le_sub_left hlog_le 1) (le_of_lt ha1)
  exact Real.rpow_le_rpow (le_of_lt (w_inner_pos hP hΛ ht hx₁))
    (sub_le_sub_right hrpow1 _) (le_of_lt (one_div_pos.mpr ha1))

/-- Upper bound `w(t, x) ≤ Λ` on `[x_Λ(t), ∞)` for `Λ ∈ (0, 2]` and `t ≥ tStar α r`. -/
theorem w_le_level {α β r ρ p L Λ t x : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (hΛ : Λ ∈ Set.Ioc (0 : ℝ) 2) (ht : tStar α r ≤ t) (hx : xLevel α β ρ p L Λ t ≤ x) :
    w α β ρ p L t x ≤ Λ :=
  (antitoneOn_w hP hΛ ht (Set.mem_Ici.mpr le_rfl) hx hx).trans_eq (w_xLevel_eq hP hΛ ht)

/-- Lower bound `v₀(x) ≤ w(t, x)` for `Λ ∈ (0, 2]`, `t ≥ tStar α r`, and
`xLevel α β ρ p L Λ t ≤ x`. -/
theorem w_ge_v0 {α β r ρ p L Λ t x : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (hΛ : Λ ∈ Set.Ioc (0 : ℝ) 2) (ht : tStar α r ≤ t) (hx : xLevel α β ρ p L Λ t ≤ x) :
    v0 β p L x ≤ w α β ρ p L t x := by
  have ha1 : 0 < α + 1 := by linarith [hP.alpha_pos]
  have ht_pos := lt_of_lt_of_le (tStar_pos hP.alpha_pos hP.r_pos) ht
  have h1log_nonneg : 0 ≤ 1 - Real.log (v0 β p L x) := by
    linarith [one_le_one_sub_log_v0 hP.beta_pos hP.L_pos hP.p_le_beta_L x]
  have hrpow : ((1 - Real.log (v0 β p L x)) ^ (α + 1) - ρ * (α + 1) * t) ^ (1 / (α + 1)) ≤
      1 - Real.log (v0 β p L x) := by
    calc ((1 - Real.log (v0 β p L x)) ^ (α + 1) - ρ * (α + 1) * t) ^ (1 / (α + 1))
        ≤ ((1 - Real.log (v0 β p L x)) ^ (α + 1)) ^ (1 / (α + 1)) :=
          Real.rpow_le_rpow (le_of_lt (w_inner_pos hP hΛ ht hx))
            (by linarith [mul_pos (mul_pos hP.rho_pos ha1) ht_pos]) (le_of_lt (one_div_pos.mpr ha1))
      _ = 1 - Real.log (v0 β p L x) := by
          rw [← Real.rpow_mul h1log_nonneg, mul_one_div_cancel (ne_of_gt ha1), Real.rpow_one]
  calc v0 β p L x = Real.exp (Real.log (v0 β p L x)) := (Real.exp_log (v0_pos hP.L_pos x)).symm
    _ ≤ w α β ρ p L t x := by rw [w_def]; exact Real.exp_le_exp.mpr (by linarith)

/-- Time derivative `∂_t w = ρ * w / (1 - log w) ^ α` whenever `0 < α` and the inner radical is
strictly positive. -/
theorem hasDerivAt_w_t {α β ρ p L t x : ℝ} (hα : 0 < α)
    (hinner : 0 < (1 - Real.log (v0 β p L x)) ^ (α + 1) - ρ * (α + 1) * t) :
    HasDerivAt (fun s ↦ w α β ρ p L s x)
      (ρ * w α β ρ p L t x / (1 - Real.log (w α β ρ p L t x)) ^ α) t := by
  have ha1 : α + 1 ≠ 0 := by linarith
  set U : ℝ → ℝ := fun s ↦ (1 - Real.log (v0 β p L x)) ^ (α + 1) - ρ * (α + 1) * s
  have hdU : HasDerivAt U (-(ρ * (α + 1))) t := by
    simpa [U, mul_one] using ((hasDerivAt_id t).const_mul (ρ * (α + 1))).const_sub
      ((1 - Real.log (v0 β p L x)) ^ (α + 1))
  have hd_rad := (hdU.rpow_const (p := 1 / (α + 1)) (Or.inl (ne_of_gt hinner))).const_sub 1
  have h_ev : (fun s ↦ w α β ρ p L s x) =ᶠ[nhds t] fun s ↦ Real.exp (1 - U s ^ (1 / (α + 1))) :=
    Filter.Eventually.of_forall fun s ↦ w_def α β ρ p L s x
  refine (hd_rad.exp.congr_of_eventuallyEq h_ev.symm).congr_deriv ?_
  have hw_eq : Real.exp (1 - U t ^ (1 / (α + 1))) = w α β ρ p L t x := (w_def α β ρ p L t x).symm
  have hlog_eq : (1 - Real.log (w α β ρ p L t x)) ^ α = U t ^ (α / (α + 1)) := by
    rw [one_sub_log_w_eq, ← Real.rpow_mul (le_of_lt hinner), one_div_mul_eq_div]
  rw [hw_eq, hlog_eq, show 1 / (α + 1) - 1 = -(α / (α + 1)) by field_simp [ha1]; ring,
    Real.rpow_neg (le_of_lt hinner), div_eq_mul_inv]
  change w α β ρ p L t x * -(-(ρ * (α + 1)) * (1 / (α + 1)) * (U t ^ (α / (α + 1)))⁻¹) =
    ρ * w α β ρ p L t x * (U t ^ (α / (α + 1)))⁻¹
  rw [show -(ρ * (α + 1)) * (1 / (α + 1)) = -ρ by field_simp [ha1]]; ring

private lemma hasDerivAt_one_sub_log_w_x {α β ρ p L t x : ℝ} (hα : 0 < α) (hL : 0 < L)
    (hx : L < x) (hinner : 0 < (1 - Real.log (v0 β p L x)) ^ (α + 1) - ρ * (α + 1) * t)
    (h1phi : 0 < 1 + phi0 β p L x) :
    HasDerivAt (fun z ↦ 1 - Real.log (w α β ρ p L t z))
      ((1 - Real.log (w α β ρ p L t x)) ^ (-α) * deriv (phi0 β p L) x *
        (1 + phi0 β p L x) ^ α) x := by
  have ha1 : α + 1 ≠ 0 := by linarith
  have hd_phi : HasDerivAt (fun z ↦ 1 + phi0 β p L z) (deriv (phi0 β p L) x) x := by
    simpa [deriv_phi0_eq hL hx] using (hasDerivAt_phi0 (β := β) (p := p) hL hx).const_add 1
  have hU_eq : (1 + phi0 β p L x) ^ (α + 1) - ρ * (α + 1) * t =
      (1 - Real.log (v0 β p L x)) ^ (α + 1) - ρ * (α + 1) * t := by rw [one_add_phi0_eq]
  have hd_rad := ((hd_phi.rpow_const (p := α + 1) (Or.inl (ne_of_gt h1phi))).sub_const
    (ρ * (α + 1) * t)).rpow_const (p := 1 / (α + 1)) (Or.inl (ne_of_gt (hU_eq ▸ hinner)))
  have h_ev : (fun z ↦ 1 - Real.log (w α β ρ p L t z)) =ᶠ[nhds x]
      fun z ↦ ((1 + phi0 β p L z) ^ (α + 1) - ρ * (α + 1) * t) ^ (1 / (α + 1)) := by
    filter_upwards with z; rw [one_sub_log_w_eq, one_add_phi0_eq]
  refine (hd_rad.congr_of_eventuallyEq h_ev).congr_deriv ?_
  have hrw1 : (1 - Real.log (w α β ρ p L t x)) ^ (-α) =
      ((1 - Real.log (v0 β p L x)) ^ (α + 1) - ρ * (α + 1) * t) ^ (-(α / (α + 1))) := by
    rw [one_sub_log_w_eq, ← Real.rpow_mul (le_of_lt hinner)]; congr 1; field_simp [ha1]
  rw [hU_eq, show 1 / (α + 1) - 1 = -(α / (α + 1)) by field_simp [ha1]; ring,
    add_sub_cancel_right, hrw1]; field_simp [ha1]

private lemma hasDerivAt_w_x_of_inner {α β r ρ p L t x : ℝ}
    (hP : IsAlgUpperAdmissible α β r ρ p L) (hx : L < x)
    (hinner : 0 < (1 - Real.log (v0 β p L x)) ^ (α + 1) - ρ * (α + 1) * t) :
    HasDerivAt (fun z ↦ w α β ρ p L t z)
      (-(w α β ρ p L t x / (1 - Real.log (w α β ρ p L t x)) ^ α) *
        deriv (phi0 β p L) x * (1 + phi0 β p L x) ^ α) x := by
  have hd_exp := ((hasDerivAt_one_sub_log_w_x hP.alpha_pos hP.L_pos hx hinner
    (one_add_phi0_pos hP.beta_pos hP.L_pos hP.p_le_beta_L x)).const_sub 1).exp
  have h_ev : (fun z ↦ w α β ρ p L t z) =ᶠ[nhds x]
      fun z ↦ Real.exp (1 - (1 - Real.log (w α β ρ p L t z))) := by
    filter_upwards with z; rw [sub_sub_cancel, Real.exp_log (w_pos α β ρ p L t z)]
  have h1logw : 0 < 1 - Real.log (w α β ρ p L t x) := by
    rw [one_sub_log_w_eq]; exact Real.rpow_pos_of_pos hinner _
  refine (hd_exp.congr_of_eventuallyEq h_ev).congr_deriv ?_
  rw [sub_sub_cancel, Real.exp_log (w_pos α β ρ p L t x), Real.rpow_neg (le_of_lt h1logw),
    div_eq_mul_inv]; ring

/-- First spatial derivative `∂_x w = -(w / (1 - log w) ^ α) * φ₀' * (1 + φ₀) ^ α` for
`Λ ∈ (0, 2]`, `t ≥ tStar α r`, and `xLevel α β ρ p L Λ t ≤ x`. -/
theorem hasDerivAt_w_x {α β r ρ p L Λ t x : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (hΛ : Λ ∈ Set.Ioc (0 : ℝ) 2) (ht : tStar α r ≤ t) (hx : xLevel α β ρ p L Λ t ≤ x) :
    HasDerivAt (fun z ↦ w α β ρ p L t z)
      (-(w α β ρ p L t x / (1 - Real.log (w α β ρ p L t x)) ^ α) *
        deriv (phi0 β p L) x * (1 + phi0 β p L x) ^ α) x :=
  hasDerivAt_w_x_of_inner hP (lt_of_lt_of_le (L_lt_xLevel hP hΛ ht) hx) (w_inner_pos hP hΛ ht hx)

/-- Value of `deriv (fun z ↦ w α β ρ p L t z) x` on `[x_Λ(t), ∞)` for `Λ ∈ (0, 2]` and
`t ≥ tStar α r`. -/
theorem deriv_w_x_eq {α β r ρ p L Λ t x : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (hΛ : Λ ∈ Set.Ioc (0 : ℝ) 2) (ht : tStar α r ≤ t) (hx : xLevel α β ρ p L Λ t ≤ x) :
    deriv (fun z ↦ w α β ρ p L t z) x =
      -(w α β ρ p L t x / (1 - Real.log (w α β ρ p L t x)) ^ α) *
        deriv (phi0 β p L) x * (1 + phi0 β p L x) ^ α :=
  (hasDerivAt_w_x hP hΛ ht hx).deriv

private lemma continuousAt_w_inner {α β ρ p L t x : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (hLp : p ≤ β * L ^ β) :
    ContinuousAt (fun z ↦ (1 - Real.log (v0 β p L z)) ^ (α + 1) - ρ * (α + 1) * t) x := by
  have hvpos : 0 < v0 β p L x := v0_pos hL x
  have h1log : 0 < 1 - Real.log (v0 β p L x) := by
    linarith [one_le_one_sub_log_v0 hβ hL hLp x]
  have hc1 : ContinuousAt (fun z ↦ 1 - Real.log (v0 β p L z)) x :=
    continuousAt_const.sub (ContinuousAt.comp (g := Real.log) (f := v0 β p L)
      (Real.continuousAt_log (ne_of_gt hvpos)) (continuous_v0 hL).continuousAt)
  exact (ContinuousAt.comp (g := fun u ↦ u ^ (α + 1)) (f := fun z ↦ 1 - Real.log (v0 β p L z))
    (Real.continuousAt_rpow_const _ (α + 1) (Or.inl (ne_of_gt h1log))) hc1).sub
    continuousAt_const

private lemma hasDerivAt_deriv_log_w_of_inner {α β r ρ p L t x : ℝ}
    (hP : IsAlgUpperAdmissible α β r ρ p L) (hx : L < x)
    (hinner : 0 < (1 - Real.log (v0 β p L x)) ^ (α + 1) - ρ * (α + 1) * t) :
    HasDerivAt (deriv (fun z ↦ Real.log (w α β ρ p L t z)))
      ((1 - Real.log (w α β ρ p L t x)) ^ (-α) *
        (α * (deriv (phi0 β p L) x) ^ 2 * (1 + phi0 β p L x) ^ (2 * α) *
          ((1 - Real.log (w α β ρ p L t x)) ^ (-(α + 1)) -
            (1 + phi0 β p L x) ^ (-(α + 1))) -
          deriv (deriv (phi0 β p L)) x * (1 + phi0 β p L x) ^ α)) x := by
  have h1phi := one_add_phi0_pos hP.beta_pos hP.L_pos hP.p_le_beta_L x
  have h1logw : 0 < 1 - Real.log (w α β ρ p L t x) := by
    rw [one_sub_log_w_eq]; exact Real.rpow_pos_of_pos hinner _
  have h_ev_inner : ∀ᶠ z in nhds x,
      L < z ∧ 0 < (1 - Real.log (v0 β p L z)) ^ (α + 1) - ρ * (α + 1) * t :=
    (lt_mem_nhds hx).and ((continuousAt_w_inner hP.beta_pos hP.L_pos hP.p_le_beta_L).eventually
      (lt_mem_nhds hinner))
  have hd_S := hasDerivAt_one_sub_log_w_x hP.alpha_pos hP.L_pos hx hinner h1phi
  have hd_phi' : HasDerivAt (deriv (phi0 β p L)) (deriv (deriv (phi0 β p L)) x) x := by
    have hd2 := hasDerivAt_deriv_phi0 (β := β) (p := p) hP.L_pos hx; rwa [← hd2.deriv] at hd2
  have hd_1phi : HasDerivAt (fun z ↦ 1 + phi0 β p L z) (deriv (phi0 β p L) x) x := by
    simpa [deriv_phi0_eq hP.L_pos hx] using
      (hasDerivAt_phi0 (β := β) (p := p) hP.L_pos hx).const_add 1
  have hd_prod := (((hd_S.rpow_const (p := -α) (Or.inl (ne_of_gt h1logw))).mul hd_phi').mul
    (hd_1phi.rpow_const (p := α) (Or.inl (ne_of_gt h1phi)))).neg
  have h_deriv_log : deriv (fun z ↦ Real.log (w α β ρ p L t z)) =ᶠ[nhds x]
      -((fun y ↦ (1 - Real.log (w α β ρ p L t y)) ^ (-α)) *
        deriv (phi0 β p L) * fun y ↦ (1 + phi0 β p L y) ^ α) := by
    filter_upwards [h_ev_inner] with z ⟨hzL, hz_in⟩
    have hd_Sz := hasDerivAt_one_sub_log_w_x hP.alpha_pos hP.L_pos hzL hz_in
      (one_add_phi0_pos hP.beta_pos hP.L_pos hP.p_le_beta_L z)
    have h_eq_log : (fun u ↦ Real.log (w α β ρ p L t u)) =
        fun u ↦ 1 - (1 - Real.log (w α β ρ p L t u)) := by ext u; ring
    rw [h_eq_log, (hd_Sz.const_sub 1).deriv]; rfl
  refine (hd_prod.congr_of_eventuallyEq h_deriv_log).congr_deriv ?_
  dsimp only [Pi.mul_apply]
  set S := 1 - Real.log (w α β ρ p L t x); set P := 1 + phi0 β p L x
  set dP := deriv (phi0 β p L) x; set ddP := deriv (deriv (phi0 β p L)) x
  rw [show S ^ (-α - 1) = S ^ (-(α + 1)) by congr 1; ring,
    show P ^ (α - 1) = P ^ (2 * α) * P ^ (-(α + 1)) by rw [← Real.rpow_add h1phi]; congr 1; ring]
  have hP_sq : P ^ α * P ^ α = P ^ (2 * α) := by rw [← Real.rpow_add h1phi]; congr 1; ring
  calc -((S ^ (-α) * dP * P ^ α * -α * S ^ (-(α + 1)) * dP + S ^ (-α) * ddP) * P ^ α +
          S ^ (-α) * dP * (dP * α * (P ^ (2 * α) * P ^ (-(α + 1)))))
      = S ^ (-α) * (α * dP ^ 2 * (P ^ α * P ^ α) * S ^ (-(α + 1)) -
          α * dP ^ 2 * P ^ (2 * α) * P ^ (-(α + 1)) - ddP * P ^ α) := by ring
    _ = S ^ (-α) * (α * dP ^ 2 * P ^ (2 * α) * (S ^ (-(α + 1)) - P ^ (-(α + 1))) -
          ddP * P ^ α) := by rw [hP_sq]; ring

/-- Second spatial derivative of `log w(t, ·)` on `[x_Λ(t), ∞)` for `Λ ∈ (0, 2]` and
`t ≥ tStar α r`. -/
theorem hasDerivAt_deriv_log_w {α β r ρ p L Λ t x : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (hΛ : Λ ∈ Set.Ioc (0 : ℝ) 2) (ht : tStar α r ≤ t) (hx : xLevel α β ρ p L Λ t ≤ x) :
    HasDerivAt (deriv (fun z ↦ Real.log (w α β ρ p L t z)))
      ((1 - Real.log (w α β ρ p L t x)) ^ (-α) *
        (α * (deriv (phi0 β p L) x) ^ 2 * (1 + phi0 β p L x) ^ (2 * α) *
          ((1 - Real.log (w α β ρ p L t x)) ^ (-(α + 1)) -
            (1 + phi0 β p L x) ^ (-(α + 1))) -
          deriv (deriv (phi0 β p L)) x * (1 + phi0 β p L x) ^ α)) x :=
  hasDerivAt_deriv_log_w_of_inner hP (lt_of_lt_of_le (L_lt_xLevel hP hΛ ht) hx)
    (w_inner_pos hP hΛ ht hx)

/-- Non-negativity `0 ≤ ∂²_x (log w)(t, x)` for `Λ ∈ (0, 2]`, `t ≥ tStar α r`, and
`xLevel α β ρ p L Λ t ≤ x`. -/
theorem deriv2_log_w_nonneg {α β r ρ p L Λ t x : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (hΛ : Λ ∈ Set.Ioc (0 : ℝ) 2) (ht : tStar α r ≤ t) (hx : xLevel α β ρ p L Λ t ≤ x) :
    0 ≤ deriv (deriv (fun z ↦ Real.log (w α β ρ p L t z))) x := by
  rw [(hasDerivAt_deriv_log_w hP hΛ ht hx).deriv]
  have hxL := lt_of_lt_of_le (L_lt_xLevel hP hΛ ht) hx; have hxpos := lt_trans hP.L_pos hxL
  have h1logw := one_sub_log_w_pos hP hΛ ht hx
  have h1phi := one_add_phi0_pos hP.beta_pos hP.L_pos hP.p_le_beta_L x
  have hw_ge : 1 - Real.log (w α β ρ p L t x) ≤ 1 + phi0 β p L x := by
    rw [one_add_phi0_eq]; linarith [Real.log_le_log (v0_pos hP.L_pos x) (w_ge_v0 hP hΛ ht hx)]
  have ha1_nonpos : -(α + 1) ≤ 0 := by linarith [hP.alpha_pos]
  have hdiff_nonneg := sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos h1logw hw_ge ha1_nonpos)
  have hddphi_nonpos : deriv (deriv (phi0 β p L)) x ≤ 0 := by
    rw [(hasDerivAt_deriv_phi0 (β := β) (p := p) hP.L_pos hxL).deriv]
    have hpx := le_trans hP.p_le_beta_one_sub_beta_L
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_of_lt hP.L_pos) (le_of_lt hxL)
        (le_of_lt hP.beta_pos)) (mul_nonneg (le_of_lt hP.beta_pos) (le_of_lt hP.one_sub_beta_pos)))
    have hmul := mul_le_mul_of_nonneg_right hpx (Real.rpow_nonneg (le_of_lt hxpos) (-2 : ℝ))
    rw [mul_assoc (β * (1 - β)), ← Real.rpow_add hxpos, show β + (-2 : ℝ) = β - 2 by ring] at hmul
    linarith
  refine mul_nonneg (Real.rpow_nonneg (le_of_lt h1logw) _) ?_
  have ht1 := mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hP.alpha_pos)
    (sq_nonneg (deriv (phi0 β p L) x))) (Real.rpow_nonneg (le_of_lt h1phi) (2 * α))) hdiff_nonneg
  have ht2 := mul_nonneg (by linarith : 0 ≤ -deriv (deriv (phi0 β p L)) x)
    (Real.rpow_nonneg (le_of_lt h1phi) α)
  linarith

/-- Explicit second spatial derivative of `w(t, ·)` on `[x_Λ(t), ∞)` for `Λ ∈ (0, 2]` and
`t ≥ tStar α r`. -/
theorem hasDerivAt_w_xx {α β r ρ p L Λ t x : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (hΛ : Λ ∈ Set.Ioc (0 : ℝ) 2) (ht : tStar α r ≤ t) (hx : xLevel α β ρ p L Λ t ≤ x) :
    HasDerivAt (deriv (fun z ↦ w α β ρ p L t z))
      ((w α β ρ p L t x / (1 - Real.log (w α β ρ p L t x)) ^ α) *
        ((deriv (phi0 β p L) x) ^ 2 * (1 + phi0 β p L x) ^ (2 * α) *
          ((1 - Real.log (w α β ρ p L t x)) ^ (-α) +
            α * (1 - Real.log (w α β ρ p L t x)) ^ (-(α + 1)) -
            α * (1 + phi0 β p L x) ^ (-(α + 1))) -
          deriv (deriv (phi0 β p L)) x * (1 + phi0 β p L x) ^ α)) x := by
  have hxL := lt_of_lt_of_le (L_lt_xLevel hP hΛ ht) hx
  have hinner := w_inner_pos hP hΛ ht hx; have h1logw := one_sub_log_w_pos hP hΛ ht hx
  have h1phi := one_add_phi0_pos hP.beta_pos hP.L_pos hP.p_le_beta_L x
  have h_ev_inner : ∀ᶠ z in nhds x,
      L < z ∧ 0 < (1 - Real.log (v0 β p L z)) ^ (α + 1) - ρ * (α + 1) * t :=
    (lt_mem_nhds hxL).and ((continuousAt_w_inner hP.beta_pos hP.L_pos hP.p_le_beta_L).eventually
      (lt_mem_nhds hinner))
  have hd_mul := (hasDerivAt_w_x hP hΛ ht hx).mul (hasDerivAt_deriv_log_w hP hΛ ht hx)
  have h_ev_dw : deriv (fun z ↦ w α β ρ p L t z) =ᶠ[nhds x]
      (fun z ↦ w α β ρ p L t z) * deriv (fun u ↦ Real.log (w α β ρ p L t u)) := by
    filter_upwards [h_ev_inner] with z ⟨hzL, hz_in⟩
    have hd_w := hasDerivAt_w_x_of_inner hP hzL hz_in
    have hd_S := hasDerivAt_one_sub_log_w_x hP.alpha_pos hP.L_pos hzL hz_in
      (one_add_phi0_pos hP.beta_pos hP.L_pos hP.p_le_beta_L z)
    have h_eq_log : (fun u ↦ Real.log (w α β ρ p L t u)) =
        fun u ↦ 1 - (1 - Real.log (w α β ρ p L t u)) := by ext u; ring
    have hz1logw : 0 < 1 - Real.log (w α β ρ p L t z) := by
      rw [one_sub_log_w_eq]; exact Real.rpow_pos_of_pos hz_in _
    dsimp; rw [hd_w.deriv, h_eq_log, (hd_S.const_sub 1).deriv, Real.rpow_neg (le_of_lt hz1logw),
      div_eq_mul_inv]; ring
  have hd_S := hasDerivAt_one_sub_log_w_x hP.alpha_pos hP.L_pos hxL hinner h1phi
  have h_dlog_at : deriv (fun u ↦ Real.log (w α β ρ p L t u)) x =
      -((1 - Real.log (w α β ρ p L t x)) ^ (-α) * deriv (phi0 β p L) x *
        (1 + phi0 β p L x) ^ α) := by
    have h_eq_log : (fun u ↦ Real.log (w α β ρ p L t u)) =
        fun u ↦ 1 - (1 - Real.log (w α β ρ p L t u)) := by ext u; ring
    rw [h_eq_log, (hd_S.const_sub 1).deriv]
  refine (hd_mul.congr_of_eventuallyEq h_ev_dw).congr_deriv ?_
  rw [h_dlog_at, Real.rpow_neg (le_of_lt h1logw), div_eq_mul_inv]
  have hP1 : (1 + phi0 β p L x) ^ α * (1 + phi0 β p L x) ^ α =
      (1 + phi0 β p L x) ^ (2 * α) := by rw [← Real.rpow_add h1phi]; congr 1; ring
  set W := w α β ρ p L t x; set iS := ((1 - Real.log W) ^ α)⁻¹
  calc -(W * iS) * deriv (phi0 β p L) x * (1 + phi0 β p L x) ^ α *
          -(iS * deriv (phi0 β p L) x * (1 + phi0 β p L x) ^ α) +
        W * (iS * (α * (deriv (phi0 β p L) x) ^ 2 * (1 + phi0 β p L x) ^ (2 * α) *
          ((1 - Real.log W) ^ (-(α + 1)) - (1 + phi0 β p L x) ^ (-(α + 1))) -
          deriv (deriv (phi0 β p L)) x * (1 + phi0 β p L x) ^ α))
      = W * iS * ((deriv (phi0 β p L) x) ^ 2 *
          ((1 + phi0 β p L x) ^ α * (1 + phi0 β p L x) ^ α) * iS +
          α * (deriv (phi0 β p L) x) ^ 2 * (1 + phi0 β p L x) ^ (2 * α) *
            ((1 - Real.log W) ^ (-(α + 1)) - (1 + phi0 β p L x) ^ (-(α + 1))) -
          deriv (deriv (phi0 β p L)) x * (1 + phi0 β p L x) ^ α) := by ring
    _ = W * iS * ((deriv (phi0 β p L) x) ^ 2 * (1 + phi0 β p L x) ^ (2 * α) *
          (iS + α * (1 - Real.log W) ^ (-(α + 1)) - α * (1 + phi0 β p L x) ^ (-(α + 1))) -
          deriv (deriv (phi0 β p L)) x * (1 + phi0 β p L x) ^ α) := by rw [hP1]; ring

/-- Explicit uniform upper-bound constant
`𝒞₀ = (1 + α) * β ^ 2 * (1 - log 2) ^ (-(α + 1)) + β * (1 - β)` for `∂²_x w`. -/
noncomputable def c0Const (α β : ℝ) : ℝ :=
  (1 + α) * β ^ 2 * (1 - Real.log 2) ^ (-(α + 1)) + β * (1 - β)

theorem c0Const_def (α β : ℝ) :
    c0Const α β = (1 + α) * β ^ 2 * (1 - Real.log 2) ^ (-(α + 1)) + β * (1 - β) := rfl

/-- Strict positivity of `c0Const α β` when `0 < α` and `0 < β < 1`. -/
theorem c0Const_pos {α β : ℝ} (hα : 0 < α) (hβ₀ : 0 < β) (hβ₁ : β < 1) : 0 < c0Const α β := by
  rw [c0Const_def]
  exact add_pos (mul_pos (mul_pos (by linarith) (pow_pos hβ₀ 2))
    (Real.rpow_pos_of_pos one_sub_log_two_pos _)) (mul_pos hβ₀ (sub_pos.mpr hβ₁))

/-- Two-sided bound `0 ≤ ∂²_x w(t, x) ≤ c0Const α β * w(t, x) / (1 - log w(t, x)) ^ α` for
`Λ ∈ (0, 2]`, `t ≥ tStar α r`, and `xLevel α β ρ p L Λ t ≤ x`. -/
theorem w_xx_bounds {α β r ρ p L Λ t x : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (hΛ : Λ ∈ Set.Ioc (0 : ℝ) 2) (ht : tStar α r ≤ t) (hx : xLevel α β ρ p L Λ t ≤ x) :
    0 ≤ deriv (deriv (fun z ↦ w α β ρ p L t z)) x ∧
      deriv (deriv (fun z ↦ w α β ρ p L t z)) x ≤
        c0Const α β * w α β ρ p L t x / (1 - Real.log (w α β ρ p L t x)) ^ α := by
  have hxL := lt_of_lt_of_le (L_lt_xLevel hP hΛ ht) hx
  have hx1 := le_trans hP.one_le_L (le_of_lt hxL); have hxpos := lt_trans hP.L_pos hxL
  have h1logw := one_sub_log_w_pos hP hΛ ht hx
  have h1phi_pos := one_add_phi0_pos hP.beta_pos hP.L_pos hP.p_le_beta_L x
  have h1phi_le : 1 + phi0 β p L x ≤ x ^ β := by
    rw [one_add_phi0_eq]
    exact one_sub_log_v0_le_rpow hP.beta_pos hP.p_pos hP.one_le_L (le_of_lt hxL)
  rw [(hasDerivAt_w_xx hP hΛ ht hx).deriv]
  have h1logw_ge : 1 - Real.log 2 ≤ 1 - Real.log (w α β ρ p L t x) := by
    linarith [Real.log_le_log (w_pos α β ρ p L t x) (le_trans (w_le_level hP hΛ ht hx) hΛ.2)]
  have hw_ge_phi : 1 - Real.log (w α β ρ p L t x) ≤ 1 + phi0 β p L x := by
    rw [one_add_phi0_eq]; linarith [Real.log_le_log (v0_pos hP.L_pos x) (w_ge_v0 hP hΛ ht hx)]
  have ha1_nonpos : -(α + 1) ≤ 0 := by linarith [hP.alpha_pos]
  have hdiff_nonneg := sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos h1logw hw_ge_phi ha1_nonpos)
  have hddphi_bounds : 0 ≤ -deriv (deriv (phi0 β p L)) x ∧
      -deriv (deriv (phi0 β p L)) x ≤ β * (1 - β) * x ^ (β - 2) := by
    rw [(hasDerivAt_deriv_phi0 (β := β) (p := p) hP.L_pos hxL).deriv]
    have hpx := le_trans hP.p_le_beta_one_sub_beta_L
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_of_lt hP.L_pos) (le_of_lt hxL)
        (le_of_lt hP.beta_pos)) (mul_nonneg (le_of_lt hP.beta_pos) (le_of_lt hP.one_sub_beta_pos)))
    have hmul := mul_le_mul_of_nonneg_right hpx (Real.rpow_nonneg (le_of_lt hxpos) (-2 : ℝ))
    rw [mul_assoc (β * (1 - β)), ← Real.rpow_add hxpos, show β + (-2 : ℝ) = β - 2 by ring] at hmul
    exact ⟨by linarith, by linarith [mul_pos hP.p_pos (Real.rpow_pos_of_pos hxpos (-2 : ℝ))]⟩
  have hpref_nonneg := div_nonneg (le_of_lt (w_pos α β ρ p L t x))
    (Real.rpow_nonneg (le_of_lt h1logw) α)
  have hbr_nonneg : 0 ≤ (1 - Real.log (w α β ρ p L t x)) ^ (-α) +
      α * (1 - Real.log (w α β ρ p L t x)) ^ (-(α + 1)) -
      α * (1 + phi0 β p L x) ^ (-(α + 1)) := by
    rw [show (1 - Real.log (w α β ρ p L t x)) ^ (-α) +
        α * (1 - Real.log (w α β ρ p L t x)) ^ (-(α + 1)) -
        α * (1 + phi0 β p L x) ^ (-(α + 1)) =
        (1 - Real.log (w α β ρ p L t x)) ^ (-α) +
        α * ((1 - Real.log (w α β ρ p L t x)) ^ (-(α + 1)) -
          (1 + phi0 β p L x) ^ (-(α + 1))) by ring]
    exact add_nonneg (Real.rpow_nonneg (le_of_lt h1logw) _)
      (mul_nonneg (le_of_lt hP.alpha_pos) hdiff_nonneg)
  refine ⟨mul_nonneg hpref_nonneg ?_, ?_⟩
  · have ht1 := mul_nonneg (mul_nonneg (sq_nonneg (deriv (phi0 β p L) x))
      (Real.rpow_nonneg (le_of_lt h1phi_pos) (2 * α))) hbr_nonneg
    have ht2 := mul_nonneg hddphi_bounds.1 (Real.rpow_nonneg (le_of_lt h1phi_pos) α)
    linarith
  · have ha_nonpos : -α ≤ 0 := by linarith [hP.alpha_pos]
    have ha1_le_a : -(α + 1) ≤ -α := by linarith
    have hlog2_le_one : 1 - Real.log 2 ≤ 1 := by
      linarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
    have hbr_le : (1 - Real.log (w α β ρ p L t x)) ^ (-α) +
        α * (1 - Real.log (w α β ρ p L t x)) ^ (-(α + 1)) -
        α * (1 + phi0 β p L x) ^ (-(α + 1)) ≤ (1 + α) * (1 - Real.log 2) ^ (-(α + 1)) := by
      have hS_neg_a : (1 - Real.log (w α β ρ p L t x)) ^ (-α) ≤ (1 - Real.log 2) ^ (-(α + 1)) :=
        (Real.rpow_le_rpow_of_nonpos one_sub_log_two_pos h1logw_ge ha_nonpos).trans
          (Real.rpow_le_rpow_of_exponent_ge one_sub_log_two_pos hlog2_le_one ha1_le_a)
      have hS_neg_a1 :=
        Real.rpow_le_rpow_of_nonpos one_sub_log_two_pos h1logw_ge ha1_nonpos
      have hP_nonneg := mul_nonneg (le_of_lt hP.alpha_pos)
        (Real.rpow_nonneg (le_of_lt h1phi_pos) (-(α + 1)))
      linarith [mul_le_mul_of_nonneg_left hS_neg_a1 (le_of_lt hP.alpha_pos)]
    have hdphi_sq_le : (deriv (phi0 β p L) x) ^ 2 * (1 + phi0 β p L x) ^ (2 * α) ≤ β ^ 2 := by
      have hsq : (deriv (phi0 β p L) x) ^ 2 ≤ β ^ 2 * x ^ (2 * β - 2) := by
        have hd_ub : deriv (phi0 β p L) x ≤ β * x ^ (β - 1) := by
          rw [deriv_phi0_eq hP.L_pos hxL]
          linarith [mul_pos hP.p_pos (Real.rpow_pos_of_pos hxpos (-1 : ℝ))]
        calc (deriv (phi0 β p L) x) ^ 2 ≤ (β * x ^ (β - 1)) ^ 2 := pow_le_pow_left₀
              (le_of_lt (deriv_phi0_pos hP.beta_pos hP.L_pos hP.p_le_beta_L hxL)) hd_ub 2
          _ = β ^ 2 * (x ^ (β - 1)) ^ (2 : ℝ) := by norm_cast; ring
          _ = β ^ 2 * x ^ (2 * β - 2) := by rw [← Real.rpow_mul (le_of_lt hxpos)]; congr 2; ring
      have h2a_nonneg : 0 ≤ 2 * α := by linarith [hP.alpha_pos]
      have hphi_2a : (1 + phi0 β p L x) ^ (2 * α) ≤ x ^ (2 * α * β) := by
        calc (1 + phi0 β p L x) ^ (2 * α) ≤ (x ^ β) ^ (2 * α) :=
              Real.rpow_le_rpow (le_of_lt h1phi_pos) h1phi_le h2a_nonneg
          _ = x ^ (2 * α * β) := by rw [← Real.rpow_mul (le_of_lt hxpos)]; congr 1; ring
      have hmul := mul_le_mul hsq hphi_2a (Real.rpow_nonneg (le_of_lt h1phi_pos) _)
        (mul_nonneg (sq_nonneg β) (Real.rpow_nonneg (le_of_lt hxpos) _))
      have hexp1 : 2 * β - 2 + 2 * α * β ≤ 0 := by nlinarith [hP.beta_mul_add_one_lt_one]
      calc (deriv (phi0 β p L) x) ^ 2 * (1 + phi0 β p L x) ^ (2 * α)
          ≤ β ^ 2 * (x ^ (2 * β - 2) * x ^ (2 * α * β)) := by linarith
        _ = β ^ 2 * x ^ (2 * β - 2 + 2 * α * β) := by rw [← Real.rpow_add hxpos]
        _ ≤ β ^ 2 * x ^ (0 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 hexp1) (sq_nonneg β)
        _ = β ^ 2 := by rw [Real.rpow_zero, mul_one]
    have hterm2_le : -deriv (deriv (phi0 β p L)) x * (1 + phi0 β p L x) ^ α ≤ β * (1 - β) := by
      have hphi_a : (1 + phi0 β p L x) ^ α ≤ x ^ (α * β) := by
        calc (1 + phi0 β p L x) ^ α ≤ (x ^ β) ^ α :=
              Real.rpow_le_rpow (le_of_lt h1phi_pos) h1phi_le (le_of_lt hP.alpha_pos)
          _ = x ^ (α * β) := by rw [← Real.rpow_mul (le_of_lt hxpos)]; congr 1; ring
      have hmul := mul_le_mul hddphi_bounds.2 hphi_a (Real.rpow_nonneg (le_of_lt h1phi_pos) _)
        (mul_nonneg (mul_nonneg (le_of_lt hP.beta_pos) (le_of_lt hP.one_sub_beta_pos))
          (Real.rpow_nonneg (le_of_lt hxpos) _))
      have hexp2 : β - 2 + α * β ≤ 0 := by linarith [hP.beta_mul_add_one_lt_one]
      calc -deriv (deriv (phi0 β p L)) x * (1 + phi0 β p L x) ^ α
          ≤ β * (1 - β) * (x ^ (β - 2) * x ^ (α * β)) := by linarith
        _ = β * (1 - β) * x ^ (β - 2 + α * β) := by rw [← Real.rpow_add hxpos]
        _ ≤ β * (1 - β) * x ^ (0 : ℝ) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hx1 hexp2)
            (mul_nonneg (le_of_lt hP.beta_pos) (le_of_lt hP.one_sub_beta_pos))
        _ = β * (1 - β) := by rw [Real.rpow_zero, mul_one]
    have hm := mul_le_mul hdphi_sq_le hbr_le hbr_nonneg (sq_nonneg β)
    have hsum_le : (deriv (phi0 β p L) x) ^ 2 * (1 + phi0 β p L x) ^ (2 * α) *
        ((1 - Real.log (w α β ρ p L t x)) ^ (-α) +
          α * (1 - Real.log (w α β ρ p L t x)) ^ (-(α + 1)) -
          α * (1 + phi0 β p L x) ^ (-(α + 1))) -
        deriv (deriv (phi0 β p L)) x * (1 + phi0 β p L x) ^ α ≤ c0Const α β := by
      rw [c0Const_def]; linarith
    calc (w α β ρ p L t x / (1 - Real.log (w α β ρ p L t x)) ^ α) *
          ((deriv (phi0 β p L) x) ^ 2 * (1 + phi0 β p L x) ^ (2 * α) *
            ((1 - Real.log (w α β ρ p L t x)) ^ (-α) +
              α * (1 - Real.log (w α β ρ p L t x)) ^ (-(α + 1)) -
              α * (1 + phi0 β p L x) ^ (-(α + 1))) -
            deriv (deriv (phi0 β p L)) x * (1 + phi0 β p L x) ^ α)
        ≤ (w α β ρ p L t x / (1 - Real.log (w α β ρ p L t x)) ^ α) * c0Const α β :=
          mul_le_mul_of_nonneg_left hsum_le hpref_nonneg
      _ = c0Const α β * w α β ρ p L t x / (1 - Real.log (w α β ρ p L t x)) ^ α := by ring

/-- Existential uniform two-sided bound on `∂²_x w(t, x)` over `Λ ∈ (0, 2]`, `t ≥ tStar α r`, and
`x ≥ xLevel α β ρ p L Λ t`. -/
theorem exists_w_xx_bounds {α β r ρ p L : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L) :
    ∃ C₀ > 0, ∀ Λ ∈ Set.Ioc (0 : ℝ) 2, ∀ t ≥ tStar α r, ∀ x ≥ xLevel α β ρ p L Λ t,
      0 ≤ deriv (deriv (fun z ↦ w α β ρ p L t z)) x ∧
        deriv (deriv (fun z ↦ w α β ρ p L t z)) x ≤
          C₀ * w α β ρ p L t x / (1 - Real.log (w α β ρ p L t x)) ^ α :=
  ⟨c0Const α β, c0Const_pos hP.alpha_pos hP.beta_pos hP.beta_lt_one,
    fun _ hΛ _ ht _ hx ↦ w_xx_bounds hP hΛ ht hx⟩

/-- Spatial convexity of `w(t, ·)` on `[x_Λ(t), ∞)` for `Λ ∈ (0, 2]` and `t ≥ tStar α r`. -/
theorem convexOn_w {α β r ρ p L Λ t : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (hΛ : Λ ∈ Set.Ioc (0 : ℝ) 2) (ht : tStar α r ≤ t) :
    ConvexOn ℝ (Set.Ici (xLevel α β ρ p L Λ t)) (fun x ↦ w α β ρ p L t x) := by
  have hdiff : DifferentiableOn ℝ (fun x ↦ w α β ρ p L t x)
      (Set.Ici (xLevel α β ρ p L Λ t)) := fun x hx ↦
    (hasDerivAt_w_x hP hΛ ht hx).differentiableAt.differentiableWithinAt
  have hdiff2 : DifferentiableOn ℝ (deriv (fun x ↦ w α β ρ p L t x))
      (Set.Ici (xLevel α β ρ p L Λ t)) := fun x hx ↦
    (hasDerivAt_w_xx hP hΛ ht hx).differentiableAt.differentiableWithinAt
  refine convexOn_of_deriv2_nonneg (convex_Ici _) hdiff.continuousOn
    (hdiff.mono interior_subset) (hdiff2.mono interior_subset) fun x hx ↦ ?_
  simpa [Function.iterate_succ, Function.iterate_zero] using
    (w_xx_bounds hP hΛ ht (interior_subset hx)).1

/-- Spatial log-convexity of `w(t, ·)` on `[x_Λ(t), ∞)` for `Λ ∈ (0, 2]` and `t ≥ tStar α r`. -/
theorem logConvexOn_w {α β r ρ p L Λ t : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (hΛ : Λ ∈ Set.Ioc (0 : ℝ) 2) (ht : tStar α r ≤ t) :
    ConvexOn ℝ (Set.Ici (xLevel α β ρ p L Λ t)) (fun x ↦ Real.log (w α β ρ p L t x)) := by
  have hdiff : DifferentiableOn ℝ (fun x ↦ Real.log (w α β ρ p L t x))
      (Set.Ici (xLevel α β ρ p L Λ t)) := fun x hx ↦
    ((hasDerivAt_w_x hP hΛ ht hx).log (ne_of_gt (w_pos α β ρ p L t x))).differentiableAt
      |>.differentiableWithinAt
  have hdiff2 : DifferentiableOn ℝ (deriv (fun x ↦ Real.log (w α β ρ p L t x)))
      (Set.Ici (xLevel α β ρ p L Λ t)) := fun x hx ↦
    (hasDerivAt_deriv_log_w hP hΛ ht hx).differentiableAt.differentiableWithinAt
  refine convexOn_of_deriv2_nonneg (convex_Ici _) hdiff.continuousOn
    (hdiff.mono interior_subset) (hdiff2.mono interior_subset) fun x hx ↦ ?_
  simpa [Function.iterate_succ, Function.iterate_zero] using
    deriv2_log_w_nonneg hP hΛ ht (interior_subset hx)

/-! ### Multiplicative-Shift Ratio Estimates -/

/-- Quadratic coefficient `C_{α, β} = 1 - β + α * (α + 1)` in the multiplicative-shift ratio
estimates for `w`. -/
def cAlphaBeta (α β : ℝ) : ℝ := 1 - β + α * (α + 1)

theorem cAlphaBeta_def (α β : ℝ) : cAlphaBeta α β = 1 - β + α * (α + 1) := rfl

/-- Strict positivity of `cAlphaBeta α β` when `0 < α` and `β < 1`. -/
theorem cAlphaBeta_pos {α β : ℝ} (hα : 0 < α) (hβ₁ : β < 1) : 0 < cAlphaBeta α β := by
  rw [cAlphaBeta_def]; nlinarith

private lemma one_sub_rpow_ge_quad {n y : ℝ} (hn₀ : 0 < n) (hn₁ : n < 1)
    (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) : 1 - n * y - (1 - n) * y ^ 2 ≤ (1 - y) ^ n := by
  rcases eq_or_lt_of_le hy₀ with rfl | hy_pos; · simp
  rcases eq_or_lt_of_le hy₁ with rfl | hy_lt
  · rw [sub_self, Real.zero_rpow (ne_of_gt hn₀)]; ring_nf; rfl
  have h1y_pos : 0 < 1 - y := sub_pos.mpr hy_lt
  have h1ny_pos : 0 < 1 + (1 - n) * y := by nlinarith
  rw [show 1 - n * y - (1 - n) * y ^ 2 = (1 - y) * (1 + (1 - n) * y) by ring]
  have hlog1 : Real.log (1 - y) * (1 - n) ≤ -(1 - n) * y := by
    nlinarith [Real.log_le_sub_one_of_pos h1y_pos]
  have hlog2 : Real.log (1 + (1 - n) * y) ≤ (1 - n) * y := by
    linarith [Real.log_le_sub_one_of_pos h1ny_pos]
  have hprod_le : (1 - y) ^ (1 - n) * (1 + (1 - n) * y) ≤ 1 := by
    rw [Real.rpow_def_of_pos h1y_pos, ← Real.exp_log h1ny_pos, ← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by linarith)
  calc (1 - y) * (1 + (1 - n) * y)
      = (1 - y) ^ n * ((1 - y) ^ (1 - n) * (1 + (1 - n) * y)) := by
        rw [← mul_assoc, ← Real.rpow_add h1y_pos, add_sub_cancel, Real.rpow_one]
    _ ≤ (1 - y) ^ n * 1 :=
        mul_le_mul_of_nonneg_left hprod_le (Real.rpow_nonneg (le_of_lt h1y_pos) _)
    _ = (1 - y) ^ n := mul_one _

private lemma one_sub_rpow_le_quad {β z : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) : 1 - (1 - z) ^ β ≤ β * z + (1 - β) * z ^ 2 := by
  linarith [one_sub_rpow_ge_quad hβ₀ hβ₁ hz₀ hz₁]

private lemma one_sub_rpow_le_self {β z : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) : 1 - (1 - z) ^ β ≤ z := by
  nlinarith [one_sub_rpow_le_quad hβ₀ hβ₁ hz₀ hz₁, show z ^ 2 ≤ z by nlinarith]

private lemma one_sub_rpow_gt_one {r u : ℝ} (hr : 1 < r) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    1 - r * u ≤ (1 - u) ^ r := by
  rcases eq_or_lt_of_le hu₁ with rfl | hu_lt
  · rw [sub_self, Real.zero_rpow (by linarith)]; linarith
  · rcases eq_or_lt_of_le hu₀ with rfl | hu_pos; · simp
    let g : ℝ → ℝ := fun s ↦ (1 - s) ^ r - (1 - r * s)
    have hcont : ContinuousOn g (Set.Icc 0 u) := fun s hs ↦
      ((ContinuousAt.comp (g := fun w ↦ w ^ r) (f := fun v ↦ 1 - v)
        (Real.continuousAt_rpow_const _ r (Or.inl (ne_of_gt (by linarith [hs.2] : 0 < 1 - s))))
        (continuousAt_const.sub continuousAt_id)).sub
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))).continuousWithinAt
    have hderiv : ∀ s ∈ Set.Ioo 0 u, HasDerivAt g (-r * (1 - s) ^ (r - 1) + r) s := fun s hs ↦ by
      have hd1 := ((hasDerivAt_id s).const_sub 1).rpow_const (p := r)
        (Or.inl (ne_of_gt (by linarith [hs.2] : 0 < 1 - s)))
      refine (hd1.sub (((hasDerivAt_id s).const_mul r).const_sub 1)).congr_deriv ?_; dsimp; ring
    have hmono : MonotoneOn g (Set.Icc 0 u) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u) hcont
        (fun s hs ↦ (hderiv s (by rwa [interior_Icc] at hs)).hasDerivWithinAt) fun s hs ↦ ?_
      rw [interior_Icc] at hs
      have hle1 : (1 - s) ^ (r - 1) ≤ 1 ^ (r - 1) :=
        Real.rpow_le_rpow (by linarith [hs.2]) (by linarith [hs.1]) (by linarith)
      rw [Real.one_rpow] at hle1; nlinarith
    have hg0 := hmono (Set.left_mem_Icc.mpr (le_of_lt hu_pos))
      (Set.right_mem_Icc.mpr (le_of_lt hu_pos)) (le_of_lt hu_pos)
    simp only [g, sub_zero, Real.one_rpow, mul_zero, sub_self] at hg0; linarith

/-- Weighted lower bound on `(1 - log w(t, x * (1 - z))) / (1 - log w(t, x))` retaining powers of
`1 - log w(t, x)` in the denominators for `t ≥ tStar α r`, `xLevel α β ρ p L 1 t + 1 ≤ x`, and
`z ∈ (1 / x, 1 - xLevel α β ρ p L 1 t / x)`. -/
theorem one_sub_log_w_ratio_ge_weighted {α β r ρ p L t x z : ℝ}
    (hP : IsAlgUpperAdmissible α β r ρ p L) (ht : tStar α r ≤ t)
    (hx : xLevel α β ρ p L 1 t + 1 ≤ x)
    (hz : z ∈ Set.Ioo (1 / x) (1 - xLevel α β ρ p L 1 t / x)) :
    1 - β * x ^ (α * β + β) / (1 - Real.log (w α β ρ p L t x)) ^ (α + 1) * z -
        cAlphaBeta α β * (x ^ (2 * α * β + 2 * β) /
          (1 - Real.log (w α β ρ p L t x)) ^ (2 * α + 2)) * z ^ 2 ≤
      (1 - Real.log (w α β ρ p L t (x * (1 - z)))) / (1 - Real.log (w α β ρ p L t x)) := by
  have ha1 : 0 < α + 1 := by linarith [hP.alpha_pos]
  have ha1_gt_1 : 1 < α + 1 := by linarith [hP.alpha_pos]
  have h1_mem : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  set x₁ := xLevel α β ρ p L 1 t
  have hx₁_le_x : x₁ ≤ x := by linarith
  have hx₁L : L < x₁ := L_lt_xLevel hP h1_mem ht
  have hxL : L < x := by linarith
  have hxpos : 0 < x := lt_trans hP.L_pos hxL
  have hz_pos : 0 < z := lt_trans (one_div_pos.mpr hxpos) hz.1
  have hz_lt_1 : z < 1 := by linarith [hz.2, div_pos (lt_trans hP.L_pos hx₁L) hxpos]
  have hx1z_gt_x₁ : x₁ < x * (1 - z) := by
    have hlt : x₁ / x < 1 - z := by linarith [hz.2]
    rwa [div_lt_iff₀ hxpos, mul_comm] at hlt
  have hx1z_L : L < x * (1 - z) := lt_trans hx₁L hx1z_gt_x₁
  have h1logw : 0 < 1 - Real.log (w α β ρ p L t x) := one_sub_log_w_pos hP h1_mem ht hx₁_le_x
  set P_x := 1 - Real.log (v0 β p L x)
  set P_xz := 1 - Real.log (v0 β p L (x * (1 - z)))
  set S_x := 1 - Real.log (w α β ρ p L t x)
  have hPx_pos : 0 < P_x := lt_of_lt_of_le h1logw (by
    dsimp [P_x, S_x]
    linarith [Real.log_le_log (v0_pos hP.L_pos x) (w_ge_v0 hP h1_mem ht hx₁_le_x)])
  have hPxz_le_Px : P_xz ≤ P_x := by
    dsimp [P_xz, P_x]; linarith [Real.log_le_log (v0_pos hP.L_pos x)
      ((strictAntiOn_v0 hP.beta_pos hP.L_pos hP.p_le_beta_L).antitoneOn
        (le_of_lt hx1z_L) (le_of_lt hxL) (by nlinarith : x * (1 - z) ≤ x))]
  have hPxz_ge_Px1 : 1 - Real.log (v0 β p L x₁) ≤ P_xz := by
    dsimp [P_xz]; linarith [Real.log_le_log (v0_pos hP.L_pos (x * (1 - z)))
      ((strictAntiOn_v0 hP.beta_pos hP.L_pos hP.p_le_beta_L).antitoneOn
        (le_of_lt hx₁L) (le_of_lt hx1z_L) (le_of_lt hx1z_gt_x₁))]
  have hPx1_pos : 0 < 1 - Real.log (v0 β p L x₁) := by
    linarith [one_le_one_sub_log_v0 hP.beta_pos hP.L_pos hP.p_le_beta_L x₁]
  have hPxz_pos : 0 < P_xz := lt_of_lt_of_le hPx1_pos hPxz_ge_Px1
  set u := (P_x - P_xz) / P_x
  have hu_nonneg : 0 ≤ u := div_nonneg (by linarith) (le_of_lt hPx_pos)
  have hu_lt_1 : u < 1 := by dsimp [u]; rw [div_lt_one hPx_pos]; linarith
  have hP_diff_eq : P_x - P_xz = x ^ β * (1 - (1 - z) ^ β) + p * Real.log (1 - z) := by
    dsimp [P_x, P_xz]
    rw [← one_add_phi0_eq, ← one_add_phi0_eq, phi0_of_ge hP.L_pos (le_of_lt hxL),
      phi0_of_ge hP.L_pos (le_of_lt hx1z_L),
      Real.mul_rpow (le_of_lt hxpos) (le_of_lt (sub_pos.mpr hz_lt_1)),
      Real.log_mul (ne_of_gt hxpos) (ne_of_gt (sub_pos.mpr hz_lt_1))]; ring
  have hu_le : u ≤ x ^ β / P_x * (1 - (1 - z) ^ β) := by
    dsimp [u]; rw [hP_diff_eq]
    have hlog_neg := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hP.p_pos)
      (Real.log_nonpos (le_of_lt (sub_pos.mpr hz_lt_1)) (by linarith))
    calc (x ^ β * (1 - (1 - z) ^ β) + p * Real.log (1 - z)) / P_x
        ≤ (x ^ β * (1 - (1 - z) ^ β)) / P_x :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hPx_pos)
      _ = x ^ β / P_x * (1 - (1 - z) ^ β) := by ring
  set Y := (P_x ^ (α + 1) - P_xz ^ (α + 1)) / S_x ^ (α + 1)
  have hSx_pow_eq : S_x ^ (α + 1) = P_x ^ (α + 1) - ρ * (α + 1) * t := by
    dsimp [S_x, P_x]; rw [one_sub_log_w_eq,
      ← Real.rpow_mul (le_of_lt (w_inner_pos hP h1_mem ht hx₁_le_x)),
      one_div_mul_cancel (ne_of_gt ha1), Real.rpow_one]
  have hratio_eq : (1 - Real.log (w α β ρ p L t (x * (1 - z)))) / S_x =
      (1 - Y) ^ (1 / (α + 1)) := by
    have hnum_eq : (1 - Real.log (w α β ρ p L t (x * (1 - z)))) ^ (α + 1) =
        P_xz ^ (α + 1) - ρ * (α + 1) * t := by
      dsimp [P_xz]; rw [one_sub_log_w_eq,
        ← Real.rpow_mul (le_of_lt (w_inner_pos hP h1_mem ht (le_of_lt hx1z_gt_x₁))),
        one_div_mul_cancel (ne_of_gt ha1), Real.rpow_one]
    have h1Y_eq : 1 - Y = (P_xz ^ (α + 1) - ρ * (α + 1) * t) / S_x ^ (α + 1) := by
      dsimp [Y]; rw [one_sub_div (ne_of_gt (Real.rpow_pos_of_pos h1logw _)), hSx_pow_eq]
      congr 1; ring
    have hnum_pos := le_of_lt (one_sub_log_w_pos hP h1_mem ht (le_of_lt hx1z_gt_x₁))
    rw [h1Y_eq, ← hnum_eq, ← Real.div_rpow hnum_pos (le_of_lt h1logw),
      ← Real.rpow_mul (div_nonneg hnum_pos (le_of_lt h1logw)),
      mul_one_div_cancel (ne_of_gt ha1), Real.rpow_one]
  have hY_nonneg : 0 ≤ Y := div_nonneg
    (sub_nonneg.mpr (Real.rpow_le_rpow (le_of_lt hPxz_pos) hPxz_le_Px (le_of_lt ha1)))
    (Real.rpow_nonneg (le_of_lt h1logw) _)
  have hY_le_1 : Y ≤ 1 := by
    dsimp [Y]; rw [div_le_one (Real.rpow_pos_of_pos h1logw _), hSx_pow_eq]
    have hPx1_pow : (1 - Real.log (v0 β p L x₁)) ^ (α + 1) = ρ * (α + 1) * t + 1 := by
      simpa [Real.log_one] using one_sub_log_v0_xLevel_rpow hP h1_mem ht
    have hPxz_pow_ge : ρ * (α + 1) * t + 1 ≤ P_xz ^ (α + 1) := by
      rw [← hPx1_pow]; exact Real.rpow_le_rpow (le_of_lt hPx1_pos) hPxz_ge_Px1 (le_of_lt ha1)
    linarith
  have h1z_nonneg : 0 ≤ 1 - (1 - z) ^ β := by
    have h1 : (1 - z) ^ β ≤ 1 ^ β := Real.rpow_le_rpow (le_of_lt (sub_pos.mpr hz_lt_1))
      (by linarith) (le_of_lt hP.beta_pos)
    rw [Real.one_rpow] at h1; linarith
  set D := x ^ (α * β + β) / S_x ^ (α + 1)
  have hY_ub : Y ≤ (α + 1) * D * (1 - (1 - z) ^ β) := by
    have hPxz_eq : P_xz = P_x * (1 - u) := by dsimp [u]; field_simp [ne_of_gt hPx_pos]; ring
    have h1u_rpow : 1 - (1 - u) ^ (α + 1) ≤ (α + 1) * u := by
      linarith [one_sub_rpow_gt_one ha1_gt_1 hu_nonneg (le_of_lt hu_lt_1)]
    have hnum_le :
        P_x ^ (α + 1) - P_xz ^ (α + 1) ≤ (α + 1) * P_x ^ α * x ^ β * (1 - (1 - z) ^ β) := by
      rw [hPxz_eq, Real.mul_rpow (le_of_lt hPx_pos) (le_of_lt (sub_pos.mpr hu_lt_1)),
        show P_x ^ (α + 1) - P_x ^ (α + 1) * (1 - u) ^ (α + 1) =
          P_x ^ (α + 1) * (1 - (1 - u) ^ (α + 1)) by ring]
      calc P_x ^ (α + 1) * (1 - (1 - u) ^ (α + 1))
          ≤ P_x ^ (α + 1) * ((α + 1) * u) :=
            mul_le_mul_of_nonneg_left h1u_rpow (Real.rpow_nonneg (le_of_lt hPx_pos) _)
        _ ≤ P_x ^ (α + 1) * ((α + 1) * (x ^ β / P_x * (1 - (1 - z) ^ β))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_le (le_of_lt ha1))
              (Real.rpow_nonneg (le_of_lt hPx_pos) _)
        _ = (α + 1) * (P_x ^ (α + 1) / P_x) * x ^ β * (1 - (1 - z) ^ β) := by ring
        _ = (α + 1) * P_x ^ α * x ^ β * (1 - (1 - z) ^ β) := by
            rw [Real.rpow_add_one (ne_of_gt hPx_pos), mul_div_cancel_right₀ _ (ne_of_gt hPx_pos)]
    have hPxa_le : P_x ^ α * x ^ β ≤ x ^ (α * β + β) := by
      calc P_x ^ α * x ^ β ≤ (x ^ β) ^ α * x ^ β := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (le_of_lt hPx_pos)
              (one_sub_log_v0_le_rpow hP.beta_pos hP.p_pos hP.one_le_L (le_of_lt hxL))
              (le_of_lt hP.alpha_pos)) (Real.rpow_nonneg (le_of_lt hxpos) _)
        _ = x ^ (α * β + β) := by
            rw [← Real.rpow_mul (le_of_lt hxpos), ← Real.rpow_add hxpos]; congr 1; ring
    have hnum_le2 :
        P_x ^ (α + 1) - P_xz ^ (α + 1) ≤ (α + 1) * x ^ (α * β + β) * (1 - (1 - z) ^ β) := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hPxa_le (le_of_lt ha1)) h1z_nonneg
      linarith
    dsimp [Y, D]; calc (P_x ^ (α + 1) - P_xz ^ (α + 1)) / S_x ^ (α + 1)
        ≤ ((α + 1) * x ^ (α * β + β) * (1 - (1 - z) ^ β)) / S_x ^ (α + 1) :=
          div_le_div_of_nonneg_right hnum_le2 (Real.rpow_nonneg (le_of_lt h1logw) _)
      _ = (α + 1) * (x ^ (α * β + β) / S_x ^ (α + 1)) * (1 - (1 - z) ^ β) := by ring
  rw [hratio_eq]
  have hquadY := one_sub_rpow_ge_quad (one_div_pos.mpr ha1)
    ((div_lt_one ha1).mpr ha1_gt_1) hY_nonneg hY_le_1
  rw [show 1 - 1 / (α + 1) = α / (α + 1) by field_simp [ne_of_gt ha1]; ring] at hquadY
  have hD_pos :=
    div_pos (Real.rpow_pos_of_pos hxpos (α * β + β)) (Real.rpow_pos_of_pos h1logw (α + 1))
  have hD_ge_1 : 1 ≤ D := by
    have hSx_le_Px : S_x ≤ P_x := by
      dsimp [S_x, P_x]
      linarith [Real.log_le_log (v0_pos hP.L_pos x) (w_ge_v0 hP h1_mem ht hx₁_le_x)]
    have hSx_le_xβ := le_trans hSx_le_Px
      (one_sub_log_v0_le_rpow hP.beta_pos hP.p_pos hP.one_le_L (le_of_lt hxL))
    rw [one_le_div (Real.rpow_pos_of_pos h1logw _)]
    calc S_x ^ (α + 1)
        ≤ (x ^ β) ^ (α + 1) := Real.rpow_le_rpow (le_of_lt h1logw) hSx_le_xβ (le_of_lt ha1)
      _ = x ^ (α * β + β) := by rw [← Real.rpow_mul (le_of_lt hxpos)]; congr 1; ring
  have hterm1 : 1 / (α + 1) * Y ≤ D * β * z + (1 - β) * D * z ^ 2 := by
    calc 1 / (α + 1) * Y ≤ 1 / (α + 1) * ((α + 1) * D * (1 - (1 - z) ^ β)) :=
          mul_le_mul_of_nonneg_left hY_ub (le_of_lt (one_div_pos.mpr ha1))
      _ = D * (1 - (1 - z) ^ β) := by field_simp [ne_of_gt ha1]
      _ ≤ D * (β * z + (1 - β) * z ^ 2) := mul_le_mul_of_nonneg_left
          (one_sub_rpow_le_quad hP.beta_pos hP.beta_lt_one (le_of_lt hz_pos) (le_of_lt hz_lt_1))
          (le_of_lt hD_pos)
      _ = D * β * z + (1 - β) * D * z ^ 2 := by ring
  have hterm2 : α / (α + 1) * Y ^ 2 ≤ α * (α + 1) * D ^ 2 * z ^ 2 := by
    have hsq_z := pow_le_pow_left₀ h1z_nonneg
      (one_sub_rpow_le_self hP.beta_pos hP.beta_lt_one (le_of_lt hz_pos) (le_of_lt hz_lt_1)) 2
    calc α / (α + 1) * Y ^ 2
        ≤ α / (α + 1) * ((α + 1) * D * (1 - (1 - z) ^ β)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY_nonneg hY_ub 2)
            (le_of_lt (div_pos hP.alpha_pos ha1))
      _ = α * (α + 1) * D ^ 2 * (1 - (1 - z) ^ β) ^ 2 := by field_simp [ne_of_gt ha1]
      _ ≤ α * (α + 1) * D ^ 2 * z ^ 2 := mul_le_mul_of_nonneg_left hsq_z
          (mul_nonneg (mul_nonneg (le_of_lt hP.alpha_pos) (le_of_lt ha1)) (sq_nonneg D))
  have hD_le_Dsq : (1 - β) * D * z ^ 2 ≤ (1 - β) * D ^ 2 * z ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith)
      (le_of_lt hP.one_sub_beta_pos)) (sq_nonneg z)
  have hD_sq_eq : D ^ 2 = x ^ (2 * α * β + 2 * β) / S_x ^ (2 * α + 2) := by
    dsimp [D]; rw [div_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_natCast (S_x ^ _),
      ← Real.rpow_mul (le_of_lt hxpos), ← Real.rpow_mul (le_of_lt h1logw)]
    push_cast; congr 1 <;> congr 1 <;> ring
  have hcomb : 1 - β * x ^ (α * β + β) / S_x ^ (α + 1) * z -
      cAlphaBeta α β * (x ^ (2 * α * β + 2 * β) / S_x ^ (2 * α + 2)) * z ^ 2 =
      1 - D * β * z - (1 - β) * D ^ 2 * z ^ 2 - α * (α + 1) * D ^ 2 * z ^ 2 := by
    rw [← hD_sq_eq, cAlphaBeta_def]; dsimp [D]; ring
  linarith

/-- Lower bound on `(1 - log w(t, x * (1 - z))) / (1 - log w(t, x))` for `t ≥ tStar α r`,
`xLevel α β ρ p L 1 t + 1 ≤ x`, and `z ∈ (1 / x, 1 - xLevel α β ρ p L 1 t / x)`. -/
theorem one_sub_log_w_ratio_ge {α β r ρ p L t x z : ℝ}
    (hP : IsAlgUpperAdmissible α β r ρ p L) (ht : tStar α r ≤ t)
    (hx : xLevel α β ρ p L 1 t + 1 ≤ x)
    (hz : z ∈ Set.Ioo (1 / x) (1 - xLevel α β ρ p L 1 t / x)) :
    1 - β * x ^ (α * β + β) * z - cAlphaBeta α β * x ^ (2 * α * β + 2 * β) * z ^ 2 ≤
      (1 - Real.log (w α β ρ p L t (x * (1 - z)))) / (1 - Real.log (w α β ρ p L t x)) := by
  have h1_mem : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hx₁_le_x : xLevel α β ρ p L 1 t ≤ x := by linarith
  have hxpos : 0 < x := lt_trans hP.L_pos (lt_of_lt_of_le (L_lt_xLevel hP h1_mem ht) hx₁_le_x)
  have hz_pos : 0 < z := lt_trans (one_div_pos.mpr hxpos) hz.1
  have h1logw_ge_1 : 1 ≤ 1 - Real.log (w α β ρ p L t x) := by
    linarith [Real.log_nonpos (le_of_lt (w_pos α β ρ p L t x)) (w_le_level hP h1_mem ht hx₁_le_x)]
  have ha1_nonneg : 0 ≤ α + 1 := by linarith [hP.alpha_pos]
  have h2a2_nonneg : 0 ≤ 2 * α + 2 := by linarith [hP.alpha_pos]
  have hw_ratio := one_sub_log_w_ratio_ge_weighted hP ht hx hz
  have ht1 := mul_le_mul_of_nonneg_right (div_le_self (mul_nonneg (le_of_lt hP.beta_pos)
    (Real.rpow_nonneg (le_of_lt hxpos) (α * β + β)))
    (Real.one_le_rpow h1logw_ge_1 ha1_nonneg)) (le_of_lt hz_pos)
  have ht2 : cAlphaBeta α β * (x ^ (2 * α * β + 2 * β) /
        (1 - Real.log (w α β ρ p L t x)) ^ (2 * α + 2)) * z ^ 2 ≤
      cAlphaBeta α β * x ^ (2 * α * β + 2 * β) * z ^ 2 := by
    rw [mul_assoc, mul_assoc (cAlphaBeta α β)]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (cAlphaBeta_pos hP.alpha_pos hP.beta_lt_one))
    rw [div_mul_eq_mul_div]
    exact div_le_self (mul_nonneg (Real.rpow_nonneg (le_of_lt hxpos) _) (sq_nonneg z))
      (Real.one_le_rpow h1logw_ge_1 h2a2_nonneg)
  linarith

/-- Exponential upper bound on `w(t, x * (1 - z)) / w(t, x)` for `t ≥ tStar α r`,
`xLevel α β ρ p L 1 t + 1 ≤ x`, and `z ∈ (1 / x, 1 - xLevel α β ρ p L 1 t / x)`. -/
theorem w_ratio_le_exp {α β r ρ p L t x z : ℝ}
    (hP : IsAlgUpperAdmissible α β r ρ p L) (ht : tStar α r ≤ t)
    (hx : xLevel α β ρ p L 1 t + 1 ≤ x)
    (hz : z ∈ Set.Ioo (1 / x) (1 - xLevel α β ρ p L 1 t / x)) :
    w α β ρ p L t (x * (1 - z)) / w α β ρ p L t x ≤
      Real.exp (β * x ^ (α * β + β) * z + cAlphaBeta α β * x ^ (2 * α * β + 2 * β) * z ^ 2) := by
  have h1_mem : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hx₁_le_x : xLevel α β ρ p L 1 t ≤ x := by linarith
  have hxpos : 0 < x := lt_trans hP.L_pos (lt_of_lt_of_le (L_lt_xLevel hP h1_mem ht) hx₁_le_x)
  have hz_pos : 0 < z := lt_trans (one_div_pos.mpr hxpos) hz.1
  set S_x := 1 - Real.log (w α β ρ p L t x)
  have hSx_ge_1 : 1 ≤ S_x := by
    dsimp [S_x]
    linarith [Real.log_nonpos (le_of_lt (w_pos α β ρ p L t x)) (w_le_level hP h1_mem ht hx₁_le_x)]
  have hSx_pos := lt_of_lt_of_le zero_lt_one hSx_ge_1
  have hsub_le : 1 - (1 - Real.log (w α β ρ p L t (x * (1 - z)))) / S_x ≤
      β * x ^ (α * β + β) / S_x ^ (α + 1) * z +
        cAlphaBeta α β * (x ^ (2 * α * β + 2 * β) / S_x ^ (2 * α + 2)) * z ^ 2 := by
    linarith [one_sub_log_w_ratio_ge_weighted hP ht hx hz]
  have hmul_Sx := mul_le_mul_of_nonneg_left hsub_le (le_of_lt hSx_pos)
  have hlhs_eq : S_x * (1 - (1 - Real.log (w α β ρ p L t (x * (1 - z)))) / S_x) =
      Real.log (w α β ρ p L t (x * (1 - z))) - Real.log (w α β ρ p L t x) := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ (ne_of_gt hSx_pos)]; dsimp [S_x]; ring
  have h2a1_nonneg : 0 ≤ 2 * α + 1 := by linarith [hP.alpha_pos]
  have hrhs_le : S_x * (β * x ^ (α * β + β) / S_x ^ (α + 1) * z +
        cAlphaBeta α β * (x ^ (2 * α * β + 2 * β) / S_x ^ (2 * α + 2)) * z ^ 2) ≤
      β * x ^ (α * β + β) * z + cAlphaBeta α β * x ^ (2 * α * β + 2 * β) * z ^ 2 := by
    have h1 : S_x * (β * x ^ (α * β + β) / S_x ^ (α + 1) * z) =
        (β * x ^ (α * β + β) * z) / S_x ^ α := by
      rw [Real.rpow_add_one (ne_of_gt hSx_pos)]
      field_simp [ne_of_gt hSx_pos, ne_of_gt (Real.rpow_pos_of_pos hSx_pos α)]
    have h2 : S_x * (cAlphaBeta α β * (x ^ (2 * α * β + 2 * β) / S_x ^ (2 * α + 2)) * z ^ 2) =
        (cAlphaBeta α β * x ^ (2 * α * β + 2 * β) * z ^ 2) / S_x ^ (2 * α + 1) := by
      rw [show (2 * α + 2 : ℝ) = (2 * α + 1) + 1 by ring, Real.rpow_add_one (ne_of_gt hSx_pos)]
      field_simp [ne_of_gt hSx_pos, ne_of_gt (Real.rpow_pos_of_pos hSx_pos (2 * α + 1))]
    rw [mul_add, h1, h2]
    exact add_le_add (div_le_self (mul_nonneg (mul_nonneg (le_of_lt hP.beta_pos)
        (Real.rpow_nonneg (le_of_lt hxpos) _)) (le_of_lt hz_pos))
        (Real.one_le_rpow hSx_ge_1 (le_of_lt hP.alpha_pos)))
      (div_le_self (mul_nonneg (mul_nonneg (le_of_lt (cAlphaBeta_pos hP.alpha_pos hP.beta_lt_one))
        (Real.rpow_nonneg (le_of_lt hxpos) _)) (sq_nonneg z))
        (Real.one_le_rpow hSx_ge_1 h2a1_nonneg))
  calc w α β ρ p L t (x * (1 - z)) / w α β ρ p L t x
      = Real.exp (Real.log (w α β ρ p L t (x * (1 - z))) - Real.log (w α β ρ p L t x)) := by
        rw [Real.exp_sub, Real.exp_log (w_pos _ _ _ _ _ _ _), Real.exp_log (w_pos _ _ _ _ _ _ _)]
    _ ≤ Real.exp (β * x ^ (α * β + β) * z + cAlphaBeta α β * x ^ (2 * α * β + 2 * β) * z ^ 2) :=
        Real.exp_le_exp.mpr (by linarith)

/-- Combined multiplicative-shift ratio bounds for `w` and `1 - log w` for `t ≥ tStar α r`,
`xLevel α β ρ p L 1 t + 1 ≤ x`, and `z ∈ (1 / x, 1 - xLevel α β ρ p L 1 t / x)`. -/
theorem w_shift_ratio_bounds {α β r ρ p L t x z : ℝ}
    (hP : IsAlgUpperAdmissible α β r ρ p L) (ht : tStar α r ≤ t)
    (hx : xLevel α β ρ p L 1 t + 1 ≤ x)
    (hz : z ∈ Set.Ioo (1 / x) (1 - xLevel α β ρ p L 1 t / x)) :
    w α β ρ p L t (x * (1 - z)) / w α β ρ p L t x ≤
      Real.exp (β * x ^ (α * β + β) * z + cAlphaBeta α β * x ^ (2 * α * β + 2 * β) * z ^ 2) ∧
    1 - β * x ^ (α * β + β) * z - cAlphaBeta α β * x ^ (2 * α * β + 2 * β) * z ^ 2 ≤
      (1 - Real.log (w α β ρ p L t (x * (1 - z)))) / (1 - Real.log (w α β ρ p L t x)) :=
  ⟨w_ratio_le_exp hP ht hx hz, one_sub_log_w_ratio_ge hP ht hx hz⟩

/-! ### Disproof of `-φ₀'' ≥ 0` under the unrefined line-718 cutoff -/

/-- Counterexample showing that the line-718 cutoff `L ≥ max {(p / β)^{1 / β}, 1, a}` in
`main-arxiv.tex:718` (`arXiv:2412.06505v1`) is insufficient for the Appendix A.1 claim
`0 ≤ -φ₀''(x) (1 + φ₀(x))^α` (`\eqref{lewxxe2}`, line 3041): at `β = 1 / 2`, `p = 2`,
`L = (p / β)^{1 / β} = 16`, and `x = 25 > L`, we have `1 + φ₀(x) > 0` and `-φ₀''(x) < 0`. -/
theorem not_neg_phi0_second_deriv_nonneg_at_paper_cutoff {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ∃ (β p L x : ℝ),
      0 < β ∧ β < 1 / (α + 1) ∧
      0 < p ∧ 1 ≤ L ∧ (p / β) ^ (1 / β) ≤ L ∧ L < x ∧
      0 < 1 + phi0 β p L x ∧
      -(deriv (deriv (phi0 β p L)) x) < 0 ∧
      -(deriv (deriv (phi0 β p L)) x) * (1 + phi0 β p L x) ^ α < 0 := by
  have hβ_lt : (1 / 2 : ℝ) < 1 / (α + 1) :=
    (lt_div_iff₀ (by linarith [hα.1])).mpr (by linarith [hα.2])
  refine ⟨1 / 2, 2, 16, 25, by norm_num, hβ_lt, ?_⟩
  have h16 : (2 / (1 / 2 : ℝ)) ^ (1 / (1 / 2 : ℝ)) = 16 := by norm_num
  have h16_rpow : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have h25_rpow : (25 : ℝ) ^ (1 / 2 : ℝ) = 5 := by
    rw [show (25 : ℝ) = 5 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have hLp : (2 : ℝ) ≤ (1 / 2 : ℝ) * (16 : ℝ) ^ (1 / 2 : ℝ) := by rw [h16_rpow]; norm_num
  have h1phi : 0 < 1 + phi0 (1 / 2) 2 16 25 :=
    one_add_phi0_pos (by norm_num) (by norm_num) hLp 25
  have hderiv2 : deriv (deriv (phi0 (1 / 2) 2 16)) 25 =
      -(1 / 2 : ℝ) * (1 - 1 / 2) * (25 : ℝ) ^ ((1 / 2 : ℝ) - 2) + 2 * (25 : ℝ) ^ (-2 : ℝ) :=
    (hasDerivAt_deriv_phi0 (β := 1 / 2) (p := 2) (L := 16) (x := 25)
      (by norm_num) (by norm_num)).deriv
  have h25_split : (25 : ℝ) ^ ((1 / 2 : ℝ) - 2) = 5 * (25 : ℝ) ^ (-2 : ℝ) := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num), h25_rpow]
  have hpos_d2 : 0 < deriv (deriv (phi0 (1 / 2) 2 16)) 25 := by
    rw [hderiv2, h25_split]
    have h25inv : 0 < (25 : ℝ) ^ (-2 : ℝ) := by positivity
    linarith
  refine ⟨by norm_num, by norm_num, h16.le, by norm_num, h1phi, neg_lt_zero.mpr hpos_d2, ?_⟩
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hpos_d2) (Real.rpow_pos_of_pos h1phi α)

end Papers.arxiv_2412_06505.AlgUpper

end
