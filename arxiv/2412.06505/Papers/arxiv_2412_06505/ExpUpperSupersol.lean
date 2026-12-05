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
public import Papers.arxiv_2412_06505.ExpUpperDispersal

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Exponential Acceleration Upper-Bound Dispersal (Lemma `\ref{epubed}` Part II)

Formalizes Section 4.1.2 Part II (Lemma `\ref{epubed}` Part II, `II₅` log-convexity estimate, and
counterexample to the literal Zone-2 denominator exponent sign flip) from
`main-arxiv.tex` (`arXiv:2412.06505v1`, lines 1857–2100) under
standard Lean axioms.

## Main declarations

All declarations live in `Papers.«arxiv-2412.06505».ExpUpper`:

* `qBar`, `c5ExpUpper`: Zone-2 logarithmic exponent `q̄ = (2s + 1)(α + 1) - q` and
  `κ`-independent far-tail constant `C₅`.
* `zone2_II5_le`: log-convexity bound on `II₅` (`\eqref{esubi7}`).
* `exists_nonlocalPVOp_psiTrunc_zone2`: sharp corrected Lemma `\ref{epubed}` Part II on Zone 2
  `x ≥ x₁(t) + R(t)` with `(1 - ln ψ)^(2α - q + 1)` in the numerator (matching lines 2084 & 2160).
* `not_exists_nonlocalPVOp_psiTrunc_zone2_denom`: counterexample showing the literal denominator
  exponent `(1 - ln ψ)^(2α - q + 1)` in lines 1869 and 2097 fails on `canonicalAlgKernel s`
  whenever `0 < q < α`.

## Formalization notes

* Lemma `\ref{epubed}` Part II (`lines 1869` and `2097` vs. `2084` and `2160`): the printed
  statement places `(1 - ln ψ)^(2α - q + 1)` in the denominator rather than the numerator (an
  algebraic sign flip when factoring `(1 - ln ψ)^(-α)` out of `(1 - ln ψ)^(-(q - α - 1))`). For
  `0 < q < α` the literal denominator bound fails on `canonicalAlgKernel s`
  (`not_exists_nonlocalPVOp_psiTrunc_zone2_denom`), while the numerator form holds for all `q > 0`
  (`exists_nonlocalPVOp_psiTrunc_zone2`) and matches Proposition `\ref{epubpk}` (`line 2160`).
-/

public section

noncomputable section

open Filter MeasureTheory NonlocalPropagation Set
open scoped Topology

namespace Papers.arxiv_2412_06505.ExpUpper

private lemma one_mem_Ioc_two : (1 : ℝ) ∈ Ioc 0 2 := ⟨one_pos, one_le_two⟩
private lemma two_mem_Ioc_two : (2 : ℝ) ∈ Ioc 0 2 := ⟨two_pos, le_rfl⟩
private lemma half_mem_Ioc_two : (1 / 2 : ℝ) ∈ Ioc 0 2 := ⟨by norm_num, by norm_num⟩

/-! ### Section 1: Zone-2 `II₅` log-convexity bound and Lemma `\ref{epubed}` Part II -/

/-- Logarithmic exponent `q̄ = (2s + 1)(α + 1) - q` in the Zone-2 `II₅` estimate. -/
def qBar (α s q : ℝ) : ℝ := (2 * s + 1) * (α + 1) - q

theorem qBar_def (α s q : ℝ) : qBar α s q = (2 * s + 1) * (α + 1) - q := by rfl

/-- Explicit `κ`-independent constant `C₅ = J₀ (2s)^(q - 1) (1 + 4s) / C_L` combining the
far-tail `II₁` and `II₅` contributions in Lemma `\ref{epubed}` Part II. -/
def c5ExpUpper (s q L J₀ : ℝ) : ℝ := J₀ * (2 * s) ^ (q - 1) * (1 + 4 * s) / cL s q L

theorem c5ExpUpper_def (s q L J₀ : ℝ) :
    c5ExpUpper s q L J₀ = J₀ * (2 * s) ^ (q - 1) * (1 + 4 * s) / cL s q L := by rfl

/-- Positivity of `c5ExpUpper` for `s > 0`, `L > 1`, and `J₀ > 0`. -/
theorem c5ExpUpper_pos {s q L J₀ : ℝ} (hs : 0 < s) (hL : 1 < L) (hJ₀ : 0 < J₀) :
    0 < c5ExpUpper s q L J₀ := by
  rw [c5ExpUpper_def]; have := cL_pos (s := s) (q := q) hL; positivity

private lemma one_sub_log_psi_le_mul_log {α r s p q κ L t x : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (ht : tStar α r ≤ t)
    (hx₁ : xLevel α r s p q κ L 1 t ≤ x) :
    1 - Real.log (psi α r s p q κ L t x) ≤
      ((1 + |Real.log (cL s q L)|) / 2 + 2 * s) * Real.log x := by
  have hxL : L < x := (xLevel_gt_L h one_mem_Ioc_two ht).trans_le hx₁
  have hx0 : 0 < x := h.L_pos.trans hxL
  have hlogx2 : 2 ≤ Real.log x := h.two_le_log_L.trans (Real.log_le_log h.L_pos hxL.le)
  have hlogx0 : 0 < Real.log x := two_pos.trans_le hlogx2
  have hcL0 : 0 < cL s q L := cL_pos h.one_lt_L
  have hv_le := Real.log_le_log (v0_pos h.one_lt_L x) (psi_ge_v0 h one_mem_Ioc_two ht hx₁)
  have hlog_v0 : Real.log (v0 s q L x) =
      Real.log (cL s q L) + q * Real.log (Real.log x) - 2 * s * Real.log x := by
    rw [v0_of_ge hxL.le,
      Real.log_div (mul_ne_zero hcL0.ne' (Real.rpow_pos_of_pos hlogx0 q).ne')
        (Real.rpow_pos_of_pos hx0 (2 * s)).ne',
      Real.log_mul hcL0.ne' (Real.rpow_pos_of_pos hlogx0 q).ne',
      Real.log_rpow hlogx0, Real.log_rpow hx0]
  have hq_nn : 0 ≤ q * Real.log (Real.log x) :=
    mul_nonneg h.q_pos.le (Real.log_nonneg (by linarith))
  have hconst : 1 + |Real.log (cL s q L)| ≤ ((1 + |Real.log (cL s q L)|) / 2) * Real.log x := by
    nlinarith [abs_nonneg (Real.log (cL s q L))]
  linarith [neg_le_abs (Real.log (cL s q L))]

private lemma one_sub_log_mul_v0_xLevel_one {α r s p q κ L t : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (ht : tStar α r ≤ t) :
    1 - Real.log ((1 + κ * t ^ p) * v0 s q L (xLevel α r s p q κ L 1 t)) =
      (r * (α + 1) * t + 1) ^ (1 / (α + 1)) := by
  have ha1 : 0 < α + 1 := by linarith [h.alpha_pos]
  have hrad := psiRadicand_pos_of_xLevel_le h one_mem_Ioc_two ht le_rfl
  have heq := one_sub_log_psi_eq (α := α) (r := r) (s := s) (p := p) (q := q) (κ := κ) (L := L)
    (t := t) (x := xLevel α r s p q κ L 1 t)
  rw [psi_xLevel_eq h one_mem_Ioc_two ht, Real.log_one, sub_zero] at heq
  have hrad_nn : 0 ≤ (1 - Real.log ((1 + κ * t ^ p) * v0 s q L (xLevel α r s p q κ L 1 t))) ^
      (α + 1) - r * (α + 1) * t :=
    zero_le_one.trans (by simpa [Real.log_one] using hrad.2)
  have hpow := congrArg (fun u : ℝ ↦ u ^ (α + 1)) heq.symm
  rw [← Real.rpow_mul hrad_nn, one_div_mul_cancel ha1.ne', Real.rpow_one, Real.one_rpow] at hpow
  calc 1 - Real.log ((1 + κ * t ^ p) * v0 s q L (xLevel α r s p q κ L 1 t))
      = ((1 - Real.log ((1 + κ * t ^ p) * v0 s q L (xLevel α r s p q κ L 1 t))) ^ (α + 1)) ^
          (1 / (α + 1)) := by
        rw [← Real.rpow_mul hrad.1.le, mul_one_div_cancel ha1.ne', Real.rpow_one]
    _ = (r * (α + 1) * t + 1) ^ (1 / (α + 1)) := by congr 1; linarith

private lemma one_sub_log_psi_two_mul_xLevel_le {α r s p q κ L t : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (ht : tStar α r ≤ t) :
    1 - Real.log (psi α r s p q κ L t (2 * xLevel α r s p q κ L 1 t)) ≤
      (1 + (α + 1) * (2 * s * Real.log 2) * (1 + 2 * s * Real.log 2) ^ α) ^ (1 / (α + 1)) *
        ((r * (α + 1) * t + 1) ^ (1 / (α + 1))) ^ (α / (α + 1)) := by
  have hα := h.alpha_pos; have hs := h.s_pos; have hq := h.q_pos
  have ha1 : 0 < α + 1 := by linarith
  have ht0 : 0 < t := (tStar_pos hα h.r_pos).trans_le ht
  have h1kt : 0 < 1 + κ * t ^ p := by linarith [mul_pos h.kappa_pos (Real.rpow_pos_of_pos ht0 p)]
  set x₁ := xLevel α r s p q κ L 1 t
  have hx₁L : L < x₁ := xLevel_gt_L h one_mem_Ioc_two ht
  have hx₁0 : 0 < x₁ := h.L_pos.trans hx₁L
  set A := (r * (α + 1) * t + 1) ^ (1 / (α + 1))
  have hA_ge1 : 1 ≤ A :=
    Real.one_le_rpow (by linarith [one_le_r_mul_t hα h.r_pos ht]) (by positivity)
  have hA0 : 0 < A := zero_lt_one.trans_le hA_ge1
  set c := 2 * s * Real.log 2
  have hc0 : 0 < c := mul_pos (mul_pos two_pos hs) (Real.log_pos one_lt_two)
  set P2 := 1 - Real.log ((1 + κ * t ^ p) * v0 s q L (2 * x₁))
  have hP2_pos := (psiRadicand_pos_of_xLevel_le h one_mem_Ioc_two ht (by linarith : x₁ ≤ 2 * x₁)).1
  have hP2_le : P2 ≤ A + c := by
    have hv_div : v0 s q L x₁ / v0 s q L (2 * x₁) ≤ (2 : ℝ) ^ (2 * s) := by
      rw [v0_of_ge hx₁L.le, v0_of_ge (by linarith : L ≤ 2 * x₁), Real.mul_rpow zero_le_two hx₁0.le]
      have hlog1 : 0 < Real.log x₁ := h.log_L_pos.trans_le (Real.log_le_log h.L_pos hx₁L.le)
      have hlog2 : 0 < Real.log (2 * x₁) := hlog1.trans_le (Real.log_le_log hx₁0 (by linarith))
      have hcL0 : 0 < cL s q L := cL_pos h.one_lt_L
      calc _ ≤ (cL s q L * Real.log (2 * x₁) ^ q / x₁ ^ (2 * s)) /
              (cL s q L * Real.log (2 * x₁) ^ q / ((2 : ℝ) ^ (2 * s) * x₁ ^ (2 * s))) :=
            div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hlog1.le (Real.log_le_log hx₁0 (by linarith)) hq.le) hcL0.le)
              (by positivity)) (by positivity)
        _ = (2 : ℝ) ^ (2 * s) := by
            have := hcL0.ne'; have := (Real.rpow_pos_of_pos hlog2 q).ne'
            have := (Real.rpow_pos_of_pos hx₁0 (2 * s)).ne'
            have := (Real.rpow_pos_of_pos zero_lt_two (2 * s)).ne'; field_simp
    have hdiff : P2 - A = Real.log (v0 s q L x₁ / v0 s q L (2 * x₁)) := by
      dsimp [P2, A]; rw [← one_sub_log_mul_v0_xLevel_one h ht]
      have hv1 := (v0_pos (s := s) (q := q) h.one_lt_L x₁).ne'
      have hv2 := (v0_pos (s := s) (q := q) h.one_lt_L (2 * x₁)).ne'
      rw [Real.log_mul h1kt.ne' hv1, Real.log_mul h1kt.ne' hv2, Real.log_div hv1 hv2]
      ring
    have hlog_le := (Real.log_le_log (div_pos (v0_pos h.one_lt_L _) (v0_pos h.one_lt_L _))
      hv_div).trans_eq (Real.log_rpow zero_lt_two (2 * s))
    linarith
  have hAc_sub : (A + c) ^ (α + 1) - A ^ (α + 1) ≤ (α + 1) * c * (1 + c) ^ α * A ^ α := by
    have hd : ∀ u ∈ Icc A (A + c), HasDerivAt (fun w : ℝ ↦ w ^ (α + 1)) ((α + 1) * u ^ α) u :=
      fun u hu ↦ by
        simpa [add_sub_cancel_right] using
          Real.hasDerivAt_rpow_const (x := u) (p := α + 1) (Or.inl (by linarith [hu.1]))
    obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope (fun w : ℝ ↦ w ^ (α + 1)) (by linarith : A < A + c)
      (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hd u ⟨hu.1.le, hu.2.le⟩).differentiableAt.differentiableWithinAt)
    rw [(hd ξ ⟨hξ.1.le, hξ.2.le⟩).deriv, eq_div_iff (by linarith : A + c - A ≠ 0),
      add_sub_cancel_left] at hmv
    have hξ_le : ξ ^ α ≤ (1 + c) ^ α * A ^ α := by
      rw [← Real.mul_rpow (by positivity) hA0.le]
      exact Real.rpow_le_rpow (by linarith [hξ.1]) (by nlinarith [hξ.2, hA_ge1]) hα.le
    calc (A + c) ^ (α + 1) - A ^ (α + 1) = (α + 1) * ξ ^ α * c := by linarith
      _ ≤ (α + 1) * ((1 + c) ^ α * A ^ α) * c :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_le ha1.le) hc0.le
      _ = (α + 1) * c * (1 + c) ^ α * A ^ α := by ring
  have hA_pow : A ^ (α + 1) = r * (α + 1) * t + 1 := by
    have hr := h.r_pos
    dsimp [A]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel ha1.ne', Real.rpow_one]
  set K := 1 + (α + 1) * c * (1 + c) ^ α
  have hrad_le : P2 ^ (α + 1) - r * (α + 1) * t ≤ K * A ^ α := by
    have hP2_pow : P2 ^ (α + 1) ≤ (A + c) ^ (α + 1) := Real.rpow_le_rpow hP2_pos.le hP2_le ha1.le
    have h1_le_Aa : 1 ≤ A ^ α := Real.one_le_rpow hA_ge1 hα.le
    dsimp [K]; linarith
  have hrad_nn : 0 ≤ P2 ^ (α + 1) - r * (α + 1) * t :=
    zero_le_one.trans (by simpa [Real.log_one] using
      (psiRadicand_pos_of_xLevel_le h one_mem_Ioc_two ht (by linarith : x₁ ≤ 2 * x₁)).2)
  rw [one_sub_log_psi_eq]
  refine (Real.rpow_le_rpow hrad_nn hrad_le (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by dsimp [K]; positivity) (Real.rpow_nonneg hA0.le α),
    ← Real.rpow_mul hA0.le, mul_one_div]

private lemma log_xLevel_one_ge_quarter {α r s p q κ L : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) :
    ∃ t_log ≥ max (tStar α r) 1, ∀ t ≥ t_log,
      (1 / (4 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1)) ≤
        Real.log (xLevel α r s p q κ L 1 t) := by
  have hα := h.alpha_pos; have hr := h.r_pos; have hs := h.s_pos
  have ha1 : 0 < α + 1 := by linarith
  have hlim : Tendsto (fun t : ℝ ↦ (r * (α + 1) * t) ^ (1 / (α + 1))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 1 / (α + 1))).comp
      (tendsto_id.const_mul_atTop (by positivity))
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (hlim.eventually (eventually_ge_atTop 2))
  refine ⟨max t₀ (max (tStar α r) 1), le_max_right _ _, fun t ht ↦ ?_⟩
  have htStar : tStar α r ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have ht0 : 0 < t := (tStar_pos hα hr).trans_le htStar
  have hA2 : 2 ≤ (r * (α + 1) * t) ^ (1 / (α + 1)) := ht₀ t ((le_max_left _ _).trans ht)
  set A := (r * (α + 1) * t + 1) ^ (1 / (α + 1))
  have h1kt_gt1 : 1 < 1 + κ * t ^ p := by
    linarith [mul_pos h.kappa_pos (Real.rpow_pos_of_pos ht0 p)]
  set y := (1 + κ * t ^ p)⁻¹ * Real.exp (1 - A)
  have hA_gt1 : 1 < A := by
    have h1 := Real.rpow_le_rpow (by positivity) (by linarith : r * (α + 1) * t ≤
      r * (α + 1) * t + 1) (by positivity : 0 ≤ 1 / (α + 1))
    linarith
  have hy_mem : y ∈ Ioc 0 1 := ⟨by dsimp [y]; positivity, (mul_le_mul (inv_lt_one_of_one_lt₀
    h1kt_gt1).le (Real.exp_lt_one_iff.mpr (by linarith)).le (Real.exp_pos _).le
    zero_le_one).trans_eq (one_mul 1)⟩
  have hlb := (log_v0Inv_bounds hs h.q_pos h.exp_two_le_L h.two_mul_q_le hy_mem).1
  have hlogy : Real.log y = -Real.log (1 + κ * t ^ p) + (1 - A) := by
    dsimp [y]; rw [Real.log_mul (inv_ne_zero (by linarith)) (Real.exp_pos _).ne',
      Real.log_inv, Real.log_exp]
  have hA_ge : (r * (α + 1) * t) ^ (1 / (α + 1)) ≤ A :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have h1kt_log : 0 ≤ Real.log (1 + κ * t ^ p) := Real.log_nonneg h1kt_gt1.le
  rw [xLevel_def]; simp only [Real.log_one, sub_zero, Real.one_rpow]
  change _ ≤ Real.log (v0Inv s q L y)
  have hA_half : (1 / 2) * (r * (α + 1) * t) ^ (1 / (α + 1)) ≤ A - 1 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hA_half (by positivity : 0 ≤ 1 / (2 * s))
  rw [show (1 / (2 * s)) * ((1 / 2) * (r * (α + 1) * t) ^ (1 / (α + 1))) =
    (1 / (4 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1)) by ring] at hmul
  have hneg : A - 1 ≤ -Real.log y := by rw [hlogy]; linarith
  have hmul2 := mul_le_mul_of_nonneg_left hneg (by positivity : 0 ≤ 1 / (2 * s))
  linarith [h.log_L_pos]

private lemma one_le_one_sub_log_psi {α r s p q κ L t x : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (htStar : tStar α r ≤ t)
    (hx₁_le : xLevel α r s p q κ L 1 t ≤ x) :
    1 ≤ 1 - Real.log (psi α r s p q κ L t x) := by
  simpa [Real.log_one] using one_sub_log_psi_ge_of_xLevel_le h one_mem_Ioc_two htStar hx₁_le

private lemma zone2_II5_term2_A {α r s p q κ L J₀ t x : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (hJ₀ : 0 < J₀)
    (htStar : tStar α r ≤ t) (ht1 : 1 ≤ t)
    (hx₁_le : xLevel α r s p q κ L 1 t ≤ x) (h2x : 2 * xLevel α r s p q κ L 1 t ≤ x)
    (hY_le : v0Inv s q L ((1 + κ * t ^ p)⁻¹ * psi α r s p q κ L t x) ≤
      x - xLevel α r s p q κ L 1 t) :
    J₀ * (x / (x - xLevel α r s p q κ L 1 t) ^ (2 * s + 1)) ≤
      (2 * J₀ * (2 * s) ^ q / cL s q L) *
        (κ⁻¹ * t ^ (-p) * (1 - Real.log (psi α r s p q κ L t x)) ^ (2 * α - q + 1)) *
        (psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α) := by
  have hα := h.alpha_pos; have hs := h.s_pos; have hp := h.p_pos
  have hq := h.q_pos; have hκ := h.kappa_pos
  have hcL0 : 0 < cL s q L := cL_pos h.one_lt_L
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  set x₁ := xLevel α r s p q κ L 1 t
  have hx₁0 : 0 < x₁ := h.L_pos.trans (xLevel_gt_L h one_mem_Ioc_two htStar)
  have hxx1 : 0 < x - x₁ := by linarith
  set S := 1 - Real.log (psi α r s p q κ L t x)
  have hS_ge1 : 1 ≤ S := one_le_one_sub_log_psi h htStar hx₁_le
  have hS0 : 0 < S := zero_lt_one.trans_le hS_ge1
  set pref := psi α r s p q κ L t x / S ^ α
  have hpref0 : 0 < pref := div_pos psi_pos_of_xLevel_le (Real.rpow_pos_of_pos hS0 α)
  have h1kt_gt1 : 1 < 1 + κ * t ^ p := by
    linarith [mul_pos hκ (Real.rpow_pos_of_pos ht0 p)]
  have h1kt_inv : (1 + κ * t ^ p)⁻¹ ≤ κ⁻¹ * t ^ (-p) := by
    rw [Real.rpow_neg ht0.le, ← mul_inv]
    exact inv_anti₀ (mul_pos hκ (Real.rpow_pos_of_pos ht0 p)) (by linarith)
  set y_arg := (1 + κ * t ^ p)⁻¹ * psi α r s p q κ L t x
  have hy_mem : y_arg ∈ Ioc 0 1 := ⟨mul_pos (inv_pos.mpr (by linarith)) psi_pos_of_xLevel_le,
    (mul_le_mul (inv_lt_one_of_one_lt₀ h1kt_gt1).le
      (psi_le_of_xLevel_le h one_mem_Ioc_two htStar hx₁_le)
      psi_pos_of_xLevel_le.le zero_le_one).trans_eq (one_mul 1)⟩
  set Y := v0Inv s q L y_arg
  have hYL : L ≤ Y := v0Inv_ge_L hs hq h.exp_two_le_L h.two_mul_q_le hy_mem
  have hY0 : 0 < Y := h.L_pos.trans_le hYL
  have hvY : y_arg = cL s q L * Real.log Y ^ q / Y ^ (2 * s) := by
    rw [← v0_v0Inv hs hq h.exp_two_le_L h.two_mul_q_le hy_mem, v0_of_ge hYL]
  have hlogY_ge : S / (2 * s) ≤ Real.log Y := by
    have hlog1 : 1 < Real.log (1 + κ * t ^ p) := (Real.lt_log_iff_exp_lt (by linarith)).mpr <| by
      have hkt := h.exp_one_le_kappa.trans
        (le_mul_of_one_le_right hκ.le (Real.one_le_rpow ht1 hp.le))
      linarith
    have hneg : S ≤ -Real.log y_arg := by
      dsimp [y_arg, S]
      rw [Real.log_mul (inv_ne_zero (by linarith)) psi_pos_of_xLevel_le.ne', Real.log_inv]
      linarith
    have hlb := (log_v0Inv_bounds hs hq h.exp_two_le_L h.two_mul_q_le hy_mem).1
    have hm := mul_le_mul_of_nonneg_left hneg (by positivity : 0 ≤ 1 / (2 * s))
    have hring : S / (2 * s) = 1 / (2 * s) * S := by ring
    linarith [h.log_L_pos]
  have hY2s_inv : (x - x₁) ^ (-(2 * s)) ≤ (2 * s) ^ q / cL s q L * (y_arg / S ^ q) := by
    have hinv1 : ((x - x₁) ^ (2 * s))⁻¹ ≤ (Y ^ (2 * s))⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos hY0 _) (Real.rpow_le_rpow hY0.le hY_le (by positivity))
    have hY_id : (Y ^ (2 * s))⁻¹ = y_arg / (cL s q L * Real.log Y ^ q) := by
      rw [hvY]; have := hcL0.ne'
      have := (Real.rpow_pos_of_pos (div_pos hS0 (by positivity) |>.trans_le hlogY_ge) q).ne'
      have := (Real.rpow_pos_of_pos hY0 (2 * s)).ne'; field_simp
    have hpow_ge : (S / (2 * s)) ^ q ≤ Real.log Y ^ q :=
      Real.rpow_le_rpow (by positivity) hlogY_ge hq.le
    rw [Real.rpow_neg hxx1.le]
    refine hinv1.trans (hY_id ▸ ?_)
    refine (div_le_div_of_nonneg_left hy_mem.1.le (mul_pos hcL0 (Real.rpow_pos_of_pos
      (div_pos hS0 (by positivity)) q)) (mul_le_mul_of_nonneg_left hpow_ge hcL0.le)).trans_eq ?_
    rw [Real.div_rpow hS0.le (by positivity)]; field_simp
  have hstep : x / (x - x₁) ^ (2 * s + 1) ≤ 2 * (x - x₁) ^ (-(2 * s)) := by
    rw [Real.rpow_add_one hxx1.ne', Real.rpow_neg hxx1.le]
    have hx_le : x ≤ 2 * (x - x₁) := by linarith
    calc x / ((x - x₁) ^ (2 * s) * (x - x₁))
        ≤ (2 * (x - x₁)) / ((x - x₁) ^ (2 * s) * (x - x₁)) :=
          div_le_div_of_nonneg_right hx_le (by positivity)
      _ = 2 * ((x - x₁) ^ (2 * s))⁻¹ := by
          have : x - x₁ ≠ 0 := hxx1.ne'
          have : (x - x₁) ^ (2 * s) ≠ 0 := (Real.rpow_pos_of_pos hxx1 _).ne'
          field_simp
  have hy_le : y_arg ≤ κ⁻¹ * t ^ (-p) * psi α r s p q κ L t x :=
    mul_le_mul_of_nonneg_right h1kt_inv psi_pos_of_xLevel_le.le
  calc J₀ * (x / (x - x₁) ^ (2 * s + 1))
      ≤ J₀ * (2 * ((2 * s) ^ q / cL s q L * (κ⁻¹ * t ^ (-p) * psi α r s p q κ L t x /
          S ^ q))) :=
        mul_le_mul_of_nonneg_left (hstep.trans (mul_le_mul_of_nonneg_left
          (hY2s_inv.trans (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hy_le (by positivity)) (by positivity))) zero_le_two))
          hJ₀.le
    _ = (2 * J₀ * (2 * s) ^ q / cL s q L) * (κ⁻¹ * t ^ (-p) * S ^ (α - q)) * pref := by
        dsimp [pref]; rw [Real.rpow_sub hS0 α q]
        have := (Real.rpow_pos_of_pos hS0 α).ne'; have := (Real.rpow_pos_of_pos hS0 q).ne'
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hS_ge1 (by linarith)) (by positivity)) (by positivity))
        hpref0.le

private lemma zone2_II5_term2_B {α r s p q κ L γ₃ J₀ t x : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (hγ₃ : 0 < γ₃) (hJ₀ : 0 < J₀)
    (htStar : tStar α r ≤ t) (ht1 : 1 ≤ t)
    (hx : xLevel α r s p q κ L 1 t + γ₃ * t⁻¹ * xLevel α r s p q κ L 1 t ≤ x)
    (h2x : x < 2 * xLevel α r s p q κ L 1 t)
    (hB_ev1 : (1 + (α + 1) * (2 * s * Real.log 2) * (1 + 2 * s * Real.log 2) ^ α) ^
      (1 / (α + 1)) * ((r * (α + 1) * t + 1) ^ (1 / (α + 1))) ^ (-1 / (α + 1)) ≤ 1 / 2)
    (hB_ev2 : 2 * γ₃ ^ (-(2 * s + 1)) * (2 * r * (α + 1)) ^ (max (q - α - 1) 0 / (α + 1)) *
      (t ^ (2 * s + 1 + max (q - α - 1) 0 / (α + 1)) *
        Real.exp (-((1 / 2) * (r * (α + 1)) ^ (1 / (α + 1))) * t ^ (1 / (α + 1)))) ≤
      2 * (2 * s) ^ q) :
    J₀ * (x / (x - xLevel α r s p q κ L 1 t) ^ (2 * s + 1)) ≤
      (2 * J₀ * (2 * s) ^ q / cL s q L) *
        (κ⁻¹ * t ^ (-p) * (1 - Real.log (psi α r s p q κ L t x)) ^ (2 * α - q + 1)) *
        (psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α) := by
  have hα := h.alpha_pos; have hr := h.r_pos; have hs := h.s_pos
  have hq := h.q_pos; have hκ := h.kappa_pos
  have hcL0 : 0 < cL s q L := cL_pos h.one_lt_L
  have ha1 : 0 < α + 1 := by linarith
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  set x₁ := xLevel α r s p q κ L 1 t
  set R := γ₃ * t⁻¹ * x₁
  have hx₁L : L < x₁ := xLevel_gt_L h one_mem_Ioc_two htStar
  have hx₁0 : 0 < x₁ := h.L_pos.trans hx₁L
  have hR0 : 0 < R := by dsimp [R]; positivity
  have hx₁_le : x₁ ≤ x := by linarith
  set S := 1 - Real.log (psi α r s p q κ L t x)
  have hS_ge1 : 1 ≤ S := one_le_one_sub_log_psi h htStar hx₁_le
  have hS0 : 0 < S := zero_lt_one.trans_le hS_ge1
  set pref := psi α r s p q κ L t x / S ^ α
  have h1kt_inv : (1 + κ * t ^ p)⁻¹ ≤ κ⁻¹ * t ^ (-p) := by
    rw [Real.rpow_neg ht0.le, ← mul_inv]
    exact inv_anti₀ (mul_pos hκ (Real.rpow_pos_of_pos ht0 p)) (by linarith)
  set m := max (q - α - 1) 0
  have hm_nn : 0 ≤ m := le_max_right _ _
  set c_rate := (1 / 2) * (r * (α + 1)) ^ (1 / (α + 1))
  set A := (r * (α + 1) * t + 1) ^ (1 / (α + 1))
  have hA_ge : (r * (α + 1) * t) ^ (1 / (α + 1)) ≤ A :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have hA_le : A ≤ (2 * r * (α + 1)) ^ (1 / (α + 1)) * t ^ (1 / (α + 1)) := by
    rw [← Real.mul_rpow (by positivity) ht0.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith [one_le_r_mul_t hα hr htStar])
      (by positivity)
  have hA_ge1 : 1 ≤ A := Real.one_le_rpow (by linarith [one_le_r_mul_t hα hr htStar])
    (by positivity)
  have hA0 : 0 < A := zero_lt_one.trans_le hA_ge1
  have hvx₁ : v0 s q L x₁ = (1 + κ * t ^ p)⁻¹ * Real.exp (1 - A) := by
    have hP := one_sub_log_mul_v0_xLevel_one h htStar
    have hexp := congrArg Real.exp (show Real.log ((1 + κ * t ^ p) * v0 s q L x₁) = 1 - A by
      linarith)
    rw [Real.exp_log (mul_v0_pos_of_xLevel_le h htStar)] at hexp
    exact (eq_inv_mul_iff_mul_eq₀ (by linarith [mul_pos hκ (Real.rpow_pos_of_pos ht0 p)] :
      1 + κ * t ^ p ≠ 0)).mpr hexp
  have hx₁_inv : x₁ ^ (-(2 * s)) ≤ (cL s q L)⁻¹ * (κ⁻¹ * t ^ (-p)) * Real.exp (1 - A) := by
    rw [v0_of_ge hx₁L.le] at hvx₁
    have hlogx₁_ge1 : 1 ≤ Real.log x₁ ^ q :=
      Real.one_le_rpow (by linarith [h.two_le_log_L.trans (Real.log_le_log h.L_pos hx₁L.le)])
        hq.le
    have h1 : cL s q L / x₁ ^ (2 * s) ≤ (1 + κ * t ^ p)⁻¹ * Real.exp (1 - A) := by
      rw [← hvx₁]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hcL0.le hlogx₁_ge1) (by positivity)
    rw [Real.rpow_neg hx₁0.le]
    rw [div_eq_mul_inv] at h1
    have h2 : cL s q L * (x₁ ^ (2 * s))⁻¹ ≤ κ⁻¹ * t ^ (-p) * Real.exp (1 - A) :=
      h1.trans (mul_le_mul_of_nonneg_right h1kt_inv (Real.exp_pos _).le)
    calc (x₁ ^ (2 * s))⁻¹ = (cL s q L * (x₁ ^ (2 * s))⁻¹) * (cL s q L)⁻¹ := by
          field_simp [hcL0.ne']
      _ ≤ (κ⁻¹ * t ^ (-p) * Real.exp (1 - A)) * (cL s q L)⁻¹ :=
          mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hcL0.le)
      _ = (cL s q L)⁻¹ * (κ⁻¹ * t ^ (-p)) * Real.exp (1 - A) := by ring
  have hS_le_halfA : S ≤ (1 / 2) * A := by
    have hS_mono : S ≤ 1 - Real.log (psi α r s p q κ L t (2 * x₁)) := by
      have h2x₁ : xLevel α r s p q κ L 1 t ≤ 2 * x₁ := by dsimp [x₁]; linarith
      have hanti := antitoneOn_psi_x h one_mem_Ioc_two htStar hx₁_le h2x₁ h2x.le
      linarith [Real.log_le_log psi_pos_of_xLevel_le hanti]
    have h1 := hS_mono.trans (one_sub_log_psi_two_mul_xLevel_le h htStar)
    have hpow_id : A ^ (α / (α + 1)) = A ^ (-1 / (α + 1)) * A := by
      rw [← Real.rpow_add_one hA0.ne']; congr 1; field_simp; ring
    rw [hpow_id, ← mul_assoc] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hB_ev1 hA0.le)
  have hpsi_ge : Real.exp (1 - (1 / 2) * A) ≤ psi α r s p q κ L t x := by
    rw [← Real.exp_log psi_pos_of_xLevel_le]
    exact Real.exp_le_exp.mpr (by dsimp [S] at hS_le_halfA; linarith)
  have hSm_le : S ^ (q - α - 1) ≤ (2 * r * (α + 1)) ^ (m / (α + 1)) * t ^ (m / (α + 1)) := by
    have h1 : S ^ (q - α - 1) ≤ S ^ m := Real.rpow_le_rpow_of_exponent_le hS_ge1 (le_max_left _ _)
    have h2 : S ^ m ≤ A ^ m := Real.rpow_le_rpow hS0.le (by linarith) hm_nn
    have h3 : A ^ m ≤ (2 * r * (α + 1)) ^ (m / (α + 1)) * t ^ (m / (α + 1)) := by
      calc A ^ m ≤ ((2 * r * (α + 1)) ^ (1 / (α + 1)) * t ^ (1 / (α + 1))) ^ m :=
            Real.rpow_le_rpow hA0.le hA_le hm_nn
        _ = (2 * r * (α + 1)) ^ (m / (α + 1)) * t ^ (m / (α + 1)) := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
              ← Real.rpow_mul ht0.le, one_div_mul_eq_div]
    exact h1.trans (h2.trans h3)
  have hfrac_le : x / (x - x₁) ^ (2 * s + 1) ≤
      2 * γ₃ ^ (-(2 * s + 1)) * t ^ (2 * s + 1) * x₁ ^ (-(2 * s)) := by
    have hR_le : R ≤ x - x₁ := by linarith
    calc x / (x - x₁) ^ (2 * s + 1)
        ≤ (2 * x₁) / R ^ (2 * s + 1) :=
          div_le_div₀ (by positivity) h2x.le (Real.rpow_pos_of_pos hR0 _)
            (Real.rpow_le_rpow hR0.le hR_le (by positivity))
      _ = 2 * γ₃ ^ (-(2 * s + 1)) * t ^ (2 * s + 1) * x₁ ^ (-(2 * s)) := by
          dsimp [R]; rw [Real.mul_rpow (by positivity) hx₁0.le,
            Real.mul_rpow hγ₃.le (inv_nonneg.mpr ht0.le), Real.inv_rpow ht0.le,
            Real.rpow_add_one hx₁0.ne', Real.rpow_neg hγ₃.le, Real.rpow_neg hx₁0.le]
          have := hx₁0.ne'; have := (Real.rpow_pos_of_pos hx₁0 (2 * s)).ne'
          have := (Real.rpow_pos_of_pos hγ₃ (2 * s + 1)).ne'
          have := (Real.rpow_pos_of_pos ht0 (2 * s + 1)).ne'
          field_simp
  have hexp_split : Real.exp (1 - A) = Real.exp (-(1 / 2) * A) * Real.exp (1 - (1 / 2) * A) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_decay : Real.exp (-(1 / 2) * A) ≤ Real.exp (-c_rate * t ^ (1 / (α + 1))) := by
    refine Real.exp_le_exp.mpr ?_
    have hcr : c_rate * t ^ (1 / (α + 1)) = (1 / 2) * (r * (α + 1) * t) ^ (1 / (α + 1)) := by
      dsimp [c_rate]; rw [mul_assoc, ← Real.mul_rpow (by positivity) ht0.le]
    have hmul := mul_le_mul_of_nonneg_left hA_ge (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith
  have hS_fac : (2 * γ₃ ^ (-(2 * s + 1)) * t ^ (2 * s + 1)) * Real.exp (-(1 / 2) * A) *
      S ^ (q - α - 1) ≤ 2 * (2 * s) ^ q := by
    calc (2 * γ₃ ^ (-(2 * s + 1)) * t ^ (2 * s + 1)) * Real.exp (-(1 / 2) * A) *
          S ^ (q - α - 1)
        ≤ (2 * γ₃ ^ (-(2 * s + 1)) * t ^ (2 * s + 1)) *
            Real.exp (-c_rate * t ^ (1 / (α + 1))) *
            ((2 * r * (α + 1)) ^ (m / (α + 1)) * t ^ (m / (α + 1))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_decay (by positivity)) hSm_le
            (Real.rpow_nonneg hS0.le _) (by positivity)
      _ = 2 * γ₃ ^ (-(2 * s + 1)) * (2 * r * (α + 1)) ^ (m / (α + 1)) *
            (t ^ (2 * s + 1 + m / (α + 1)) * Real.exp (-c_rate * t ^ (1 / (α + 1)))) := by
          rw [Real.rpow_add ht0 (2 * s + 1) (m / (α + 1))]; ring
      _ ≤ 2 * (2 * s) ^ q := hB_ev2
  have hS_rewrite : S ^ (2 * α - q + 1) * pref = psi α r s p q κ L t x / S ^ (q - α - 1) := by
    dsimp [pref]; rw [show 2 * α - q + 1 = α - (q - α - 1) by ring, Real.rpow_sub hS0]
    have := (Real.rpow_pos_of_pos hS0 α).ne'
    have := (Real.rpow_pos_of_pos hS0 (q - α - 1)).ne'; field_simp
  rw [mul_assoc (2 * J₀ * (2 * s) ^ q / cL s q L), mul_assoc (κ⁻¹ * t ^ (-p)), hS_rewrite]
  calc J₀ * (x / (x - x₁) ^ (2 * s + 1))
      ≤ J₀ * (2 * γ₃ ^ (-(2 * s + 1)) * t ^ (2 * s + 1) *
          ((cL s q L)⁻¹ * (κ⁻¹ * t ^ (-p)) *
            (Real.exp (-(1 / 2) * A) * Real.exp (1 - (1 / 2) * A)))) :=
        mul_le_mul_of_nonneg_left (hfrac_le.trans (mul_le_mul_of_nonneg_left
          (hexp_split ▸ hx₁_inv) (by positivity))) hJ₀.le
    _ = J₀ * (cL s q L)⁻¹ * (κ⁻¹ * t ^ (-p)) *
          ((2 * γ₃ ^ (-(2 * s + 1)) * t ^ (2 * s + 1) * Real.exp (-(1 / 2) * A) *
            S ^ (q - α - 1)) * (Real.exp (1 - (1 / 2) * A) / S ^ (q - α - 1))) := by
        have := (Real.rpow_pos_of_pos hS0 (q - α - 1)).ne'; field_simp
    _ ≤ J₀ * (cL s q L)⁻¹ * (κ⁻¹ * t ^ (-p)) *
          ((2 * (2 * s) ^ q) * (psi α r s p q κ L t x / S ^ (q - α - 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hS_fac
          (div_le_div_of_nonneg_right hpsi_ge (Real.rpow_nonneg hS0.le _))
          (div_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hS0.le _)) (by positivity))
          (by positivity)
    _ = 2 * J₀ * (2 * s) ^ q / cL s q L *
          (κ⁻¹ * t ^ (-p) * (psi α r s p q κ L t x / S ^ (q - α - 1))) := by ring

/-- Zone-2 log-convexity bound `II₅` (`\eqref{esubi7}`) on `y ∈ [x B, x - x₁(t))`, with explicit
`κ`-independent far-tail coefficient `2 J₀ (2s)^q / C_L` and the sharp numerator exponent
`(1 - ln ψ)^(2α - q + 1)`. -/
theorem zone2_II5_le {α r s p q κ L γ₃ γ₄ : ℝ} {J : ℝ → ℝ} {J₀ J₁ R₀ : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L)
    (hK : IsDecayKernelHyp J (fun z ↦ z ^ (-(2 * s + 1))) J₀ J₁ R₀)
    (hγ₃ : 0 < γ₃) (hγ₄ : 0 < γ₄) :
    ∃ t₃ ≥ max (tStar α r) 1, ∃ C₄ > 0, ∀ t ≥ t₃,
      ∀ x ≥ xLevel α r s p q κ L 1 t + γ₃ * t⁻¹ * xLevel α r s p q κ L 1 t,
        let B := γ₄ / Real.log x ^ (α + 1)
        B < 1 / 2 → 1 < x * B → x * B < x - xLevel α r s p q κ L 1 t →
        psi α r s p q κ L t (x * (1 - B)) ≤ Real.exp (1 / 2) * psi α r s p q κ L t x →
        ∫ y in Ico (x * B) (x - xLevel α r s p q κ L 1 t),
          (psiTrunc α r s p q κ L t (x - y) - psiTrunc α r s p q κ L t x) * J y ≤
          C₄ * (Real.log x ^ qBar α s q / x ^ s) *
            (psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α) +
          (2 * J₀ * (2 * s) ^ q / cL s q L) *
            (κ⁻¹ * t ^ (-p) * (1 - Real.log (psi α r s p q κ L t x)) ^ (2 * α - q + 1)) *
            (psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α) := by
  have hJ := isSymmetricLevyKernel_of_isDecayKernelHyp hK
  have hα := h.alpha_pos; have hr := h.r_pos; have hs := h.s_pos
  have hq := h.q_pos; have hJ₀ := hK.J₀_pos
  have ha1 : 0 < α + 1 := by linarith
  obtain ⟨t_w, ht_w_ge, hY_all⟩ := exists_v0Inv_psi_le_sub_xLevel h hγ₃
  set M := (1 + |Real.log (cL s q L)|) / 2 + 2 * s
  have hM0 : 0 < M := by dsimp [M]; positivity
  set C₄ := J₀ * Real.exp (1 / 2) * γ₄ ^ (-(2 * s + 1)) * M ^ α * ((q + α) / s) ^ (q + α)
  have hC₄ : 0 < C₄ := by dsimp [C₄]; positivity
  set c2 := 2 * s * Real.log 2
  have hc2 : 0 < c2 := mul_pos (mul_pos two_pos hs) (Real.log_pos one_lt_two)
  set K2 := (1 + (α + 1) * c2 * (1 + c2) ^ α) ^ (1 / (α + 1))
  set m := max (q - α - 1) 0
  have hsubB_ev1 : ∀ᶠ t : ℝ in atTop,
      K2 * ((r * (α + 1) * t + 1) ^ (1 / (α + 1))) ^ (-1 / (α + 1)) ≤ 1 / 2 := by
    have hlim : Tendsto (fun t : ℝ ↦ K2 * ((r * (α + 1) * t + 1) ^ (1 / (α + 1))) ^ (-1 / (α + 1)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ (r * (α + 1) * t + 1) ^ (1 / (α + 1))) atTop atTop :=
        (tendsto_rpow_atTop (by positivity : 0 < 1 / (α + 1))).comp
          (((tendsto_id.const_mul_atTop (by positivity)).atTop_add tendsto_const_nhds))
      have h2 := (tendsto_rpow_neg_atTop (by positivity : 0 < 1 / (α + 1))).comp h1
      simpa [mul_zero, neg_div] using h2.const_mul K2
    exact (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ ht ↦ ht.le
  set c_rate := (1 / 2) * (r * (α + 1)) ^ (1 / (α + 1))
  have hc_rate : 0 < c_rate := by dsimp [c_rate]; positivity
  set Kpre := 2 * γ₃ ^ (-(2 * s + 1)) * (2 * r * (α + 1)) ^ (m / (α + 1))
  have hsubB_ev2 : ∀ᶠ t : ℝ in atTop,
      Kpre * (t ^ (2 * s + 1 + m / (α + 1)) * Real.exp (-c_rate * t ^ (1 / (α + 1)))) ≤
        2 * (2 * s) ^ q := by
    have hlim := (tendsto_rpow_mul_exp_neg_zero (a := 2 * s + 1 + m / (α + 1)) hc_rate
      (by positivity : 0 < 1 / (α + 1))).const_mul Kpre
    rw [mul_zero] at hlim
    exact (hlim.eventually (Iio_mem_nhds (by positivity : 0 < 2 * (2 * s) ^ q))).mono
      fun _ ht ↦ ht.le
  obtain ⟨t_b, ht_b⟩ := eventually_atTop.mp (hsubB_ev1.and hsubB_ev2)
  refine ⟨max t_w t_b, ht_w_ge.trans (le_max_left _ _), C₄, hC₄, fun t ht x hx hB_half hBx1
    hBx_sub hshift_psi ↦ ?_⟩
  set B := γ₄ / Real.log x ^ (α + 1)
  have htw : t_w ≤ t := (le_max_left _ _).trans ht
  have htStar : tStar α r ≤ t := (le_max_left _ _).trans (ht_w_ge.trans htw)
  have ht1 : 1 ≤ t := (le_max_right _ _).trans (ht_w_ge.trans htw)
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  obtain ⟨hB_ev1, hB_ev2⟩ := ht_b t ((le_max_right _ _).trans ht)
  set x₁ := xLevel α r s p q κ L 1 t
  set R := γ₃ * t⁻¹ * x₁
  have hx₁L : L < x₁ := xLevel_gt_L h one_mem_Ioc_two htStar
  have hx₁0 : 0 < x₁ := h.L_pos.trans hx₁L
  have hR0 : 0 < R := by dsimp [R]; positivity
  have hx₁_le : x₁ ≤ x := by linarith
  have hxL : L < x := hx₁L.trans_le hx₁_le
  have hx0 : 0 < x := h.L_pos.trans hxL
  have hlogx2 : 2 ≤ Real.log x := h.two_le_log_L.trans (Real.log_le_log h.L_pos hxL.le)
  have hlogx0 : 0 < Real.log x := two_pos.trans_le hlogx2
  set S := 1 - Real.log (psi α r s p q κ L t x)
  have hS_ge1 : 1 ≤ S := one_le_one_sub_log_psi h htStar hx₁_le
  have hS0 : 0 < S := zero_lt_one.trans_le hS_ge1
  set pref := psi α r s p q κ L t x / S ^ α
  have hpref0 : 0 < pref := div_pos psi_pos_of_xLevel_le (Real.rpow_pos_of_pos hS0 α)
  -- Step 1: Log-convexity upper bound on the integrand over `Ico (x * B) (x - x₁)`
  let g : ℝ → ℝ := fun y ↦ -(2 * s + 1) * Real.log y + Real.log (psi α r s p q κ L t (x - y))
  have hg_conv : ConvexOn ℝ (Icc (x * B) (x - x₁)) g := by
    have h1 : ConvexOn ℝ (Icc (x * B) (x - x₁)) (fun y ↦ -(2 * s + 1) * Real.log y) := by
      have hneg : ConvexOn ℝ (Icc (x * B) (x - x₁)) (fun y ↦ -Real.log y) :=
        (strictConcaveOn_log_Ioi.concaveOn.subset
          (fun y hy ↦ show 0 < y by linarith [hy.1]) (convex_Icc _ _)).neg
      convert hneg.smul (by positivity : (0 : ℝ) ≤ 2 * s + 1) using 1
      ext y; simp only [smul_eq_mul]; ring
    have h2 : ConvexOn ℝ (Icc (x * B) (x - x₁))
        (fun y ↦ Real.log (psi α r s p q κ L t (x - y))) := by
      refine ⟨convex_Icc _ _, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
      have hconv := (logConvexOn_psi_x h one_mem_Ioc_two htStar).2
        (show x₁ ≤ x - y₁ by linarith [hy₁.2]) (show x₁ ≤ x - y₂ by linarith [hy₂.2]) ha hb hab
      have hpt : a • (x - y₁) + b • (x - y₂) = x - (a • y₁ + b • y₂) := by
        simp only [smul_eq_mul]; nlinarith
      rwa [hpt] at hconv
    exact h1.add h2
  have hg_end1 : Real.exp (g (x * B)) =
      (x * B) ^ (-(2 * s + 1)) * psi α r s p q κ L t (x * (1 - B)) := by
    dsimp [g]; rw [Real.exp_add, Real.exp_log psi_pos_of_xLevel_le,
      Real.rpow_def_of_pos (by linarith : 0 < x * B), show x - x * B = x * (1 - B) by ring,
      mul_comm (-(2 * s + 1))]
  have hg_end2 : Real.exp (g (x - x₁)) = (x - x₁) ^ (-(2 * s + 1)) := by
    dsimp [g]; rw [sub_sub_cancel, psi_xLevel_eq h one_mem_Ioc_two htStar, Real.log_one, add_zero,
      Real.rpow_def_of_pos (by linarith : 0 < x - x₁), mul_comm (-(2 * s + 1))]
  set M_end := J₀ * ((x * B) ^ (-(2 * s + 1)) * psi α r s p q κ L t (x * (1 - B)) +
      (x - x₁) ^ (-(2 * s + 1)))
  have hM_end_nn : 0 ≤ M_end := by
    dsimp [M_end]; exact mul_nonneg hJ₀.le (add_nonneg
      (mul_nonneg (Real.rpow_nonneg (by linarith) _) psi_pos_of_xLevel_le.le)
      (Real.rpow_nonneg (by linarith) _))
  have hout_int := hJ.integrableOn_outer_diff x one_pos
    (continuous_psiTrunc_x h htStar).aestronglyMeasurable (psiTrunc_bdd h htStar)
  have hint_sub : IntegrableOn (fun y ↦ (psiTrunc α r s p q κ L t (x - y) -
      psiTrunc α r s p q κ L t x) * J y) (Ico (x * B) (x - x₁)) volume :=
    hout_int.mono_set fun y hy ↦ by
      change 1 ≤ |y|; rw [abs_of_pos (by linarith [hy.1])]; linarith [hy.1]
  have hint_const : IntegrableOn (fun _ : ℝ ↦ M_end) (Ico (x * B) (x - x₁)) volume :=
    integrableOn_const (hs := measure_Ico_lt_top.ne)
  have hII5_split : ∫ y in Ico (x * B) (x - x₁),
      (psiTrunc α r s p q κ L t (x - y) - psiTrunc α r s p q κ L t x) * J y ≤
      J₀ * (x / (x * B) ^ (2 * s + 1) * psi α r s p q κ L t (x * (1 - B))) +
      J₀ * (x / (x - x₁) ^ (2 * s + 1)) := by
    have hpt : ∀ y ∈ Ico (x * B) (x - x₁),
        (psiTrunc α r s p q κ L t (x - y) - psiTrunc α r s p q κ L t x) * J y ≤ M_end :=
      fun y hy ↦ by
      have hy0 : 0 < y := by linarith [hy.1]
      have hy1 : 1 ≤ y := by linarith [hy.1]
      have hxy : x₁ ≤ x - y := by linarith [hy.2]
      have hexp_y : y ^ (-(2 * s + 1)) * psi α r s p q κ L t (x - y) = Real.exp (g y) := by
        dsimp [g]; rw [Real.exp_add, Real.exp_log psi_pos_of_xLevel_le,
          Real.rpow_def_of_pos hy0, mul_comm (-(2 * s + 1))]
      have hmax := Real.exp_le_exp.mpr
        (convexOn_le_max_endpoints hg_conv ⟨hy.1, hy.2.le⟩)
      rw [Real.exp_monotone.map_max, hg_end1, hg_end2] at hmax
      have hmax_add : max ((x * B) ^ (-(2 * s + 1)) * psi α r s p q κ L t (x * (1 - B)))
          ((x - x₁) ^ (-(2 * s + 1))) ≤
          (x * B) ^ (-(2 * s + 1)) * psi α r s p q κ L t (x * (1 - B)) +
            (x - x₁) ^ (-(2 * s + 1)) :=
        max_le (le_add_of_nonneg_right (Real.rpow_nonneg (by linarith) _))
          (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg (by linarith) _)
            psi_pos_of_xLevel_le.le))
      calc (psiTrunc α r s p q κ L t (x - y) - psiTrunc α r s p q κ L t x) * J y
          ≤ psi α r s p q κ L t (x - y) * (J₀ * y ^ (-(2 * s + 1))) := by
            rw [psiTrunc_of_ge hxy, psiTrunc_of_ge hx₁_le]
            have hpx : 0 < psi α r s p q κ L t x := psi_pos_of_xLevel_le
            exact mul_le_mul (by linarith) (hK.le_mul_Z hy1) (hJ.nonneg y)
              psi_pos_of_xLevel_le.le
        _ = J₀ * Real.exp (g y) := by rw [← hexp_y]; ring
        _ ≤ M_end := mul_le_mul_of_nonneg_left (hmax.trans hmax_add) hJ₀.le
    have hmono := setIntegral_mono_on hint_sub hint_const measurableSet_Ico hpt
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le hBx_sub.le] at hmono
    have hlen : x - x₁ - x * B ≤ x := by linarith
    refine hmono.trans ((mul_le_mul_of_nonneg_right hlen hM_end_nn).trans_eq ?_)
    dsimp [M_end]
    rw [Real.rpow_neg (by linarith : 0 ≤ x * B), Real.rpow_neg (by linarith : 0 ≤ x - x₁),
      div_eq_mul_inv, div_eq_mul_inv]
    ring
  -- Step 2: Bound the first term `J₀ * (x / (x * B)^(2s+1) * ψ(t, x(1 - B)))`
  have hterm1 : J₀ * (x / (x * B) ^ (2 * s + 1) * psi α r s p q κ L t (x * (1 - B))) ≤
      C₄ * (Real.log x ^ qBar α s q / x ^ s) * pref := by
    have hB0 : 0 < B := div_pos hγ₄ (Real.rpow_pos_of_pos hlogx0 _)
    have hS_pow : S ^ α ≤ M ^ α * Real.log x ^ α := by
      rw [← Real.mul_rpow hM0.le hlogx0.le]
      exact Real.rpow_le_rpow hS0.le (one_sub_log_psi_le_mul_log h htStar hx₁_le) hα.le
    have hB_pow : x / (x * B) ^ (2 * s + 1) =
        γ₄ ^ (-(2 * s + 1)) * (Real.log x ^ ((2 * s + 1) * (α + 1)) / x ^ (2 * s)) := by
      rw [Real.mul_rpow hx0.le hB0.le, Real.rpow_add_one hx0.ne',
        show B ^ (2 * s + 1) = γ₄ ^ (2 * s + 1) / Real.log x ^ ((2 * s + 1) * (α + 1)) by
          dsimp [B]; rw [Real.div_rpow hγ₄.le (Real.rpow_nonneg hlogx0.le _),
            ← Real.rpow_mul hlogx0.le, mul_comm (α + 1)],
        Real.rpow_neg hγ₄.le]
      have := hx0.ne'; have := (Real.rpow_pos_of_pos hx0 (2 * s)).ne'
      have := (Real.rpow_pos_of_pos hγ₄ (2 * s + 1)).ne'
      have := (Real.rpow_pos_of_pos hlogx0 ((2 * s + 1) * (α + 1))).ne'
      field_simp
    have hlog_split : Real.log x ^ ((2 * s + 1) * (α + 1)) * Real.log x ^ α =
        Real.log x ^ (q + α) * Real.log x ^ qBar α s q := by
      rw [← Real.rpow_add hlogx0, ← Real.rpow_add hlogx0, qBar_def]; congr 1; ring
    have hx_split : x ^ (2 * s) = x ^ s * x ^ s := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    have hlog_bd := rpow_log_div_rpow_le (m := q + α) (b := s) (x := x) (by positivity) hs
      (by linarith [h.one_lt_L])
    have hpsi_eq : psi α r s p q κ L t x = S ^ α * pref := by
      dsimp [pref]; field_simp [(Real.rpow_pos_of_pos hS0 α).ne']
    calc J₀ * (x / (x * B) ^ (2 * s + 1) * psi α r s p q κ L t (x * (1 - B)))
        ≤ J₀ * (x / (x * B) ^ (2 * s + 1) * (Real.exp (1 / 2) * psi α r s p q κ L t x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hshift_psi (by positivity)) hJ₀.le
      _ = J₀ * Real.exp (1 / 2) * γ₄ ^ (-(2 * s + 1)) *
            (Real.log x ^ ((2 * s + 1) * (α + 1)) / x ^ (2 * s)) * (S ^ α * pref) := by
          rw [hB_pow, hpsi_eq]; ring
      _ ≤ J₀ * Real.exp (1 / 2) * γ₄ ^ (-(2 * s + 1)) *
            (Real.log x ^ ((2 * s + 1) * (α + 1)) / x ^ (2 * s)) *
            ((M ^ α * Real.log x ^ α) * pref) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS_pow hpref0.le) (by positivity)
      _ = J₀ * Real.exp (1 / 2) * γ₄ ^ (-(2 * s + 1)) * M ^ α *
            ((Real.log x ^ ((2 * s + 1) * (α + 1)) * Real.log x ^ α) / (x ^ s * x ^ s)) *
            pref := by rw [hx_split]; ring
      _ = J₀ * Real.exp (1 / 2) * γ₄ ^ (-(2 * s + 1)) * M ^ α *
            (Real.log x ^ (q + α) / x ^ s) * (Real.log x ^ qBar α s q / x ^ s) * pref := by
          rw [hlog_split]; ring
      _ ≤ C₄ * (Real.log x ^ qBar α s q / x ^ s) * pref := by
          have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog_bd
              (by positivity : 0 ≤ J₀ * Real.exp (1 / 2) * γ₄ ^ (-(2 * s + 1)) * M ^ α))
            (div_nonneg (Real.rpow_nonneg hlogx0.le (qBar α s q))
              (Real.rpow_nonneg hx0.le s))) hpref0.le
          exact hmul
  -- Step 3: Bound the second term `J₀ * (x / (x - x₁)^(2s+1))` by splitting at `x = 2 * x₁`
  have hterm2 : J₀ * (x / (x - x₁) ^ (2 * s + 1)) ≤
      (2 * J₀ * (2 * s) ^ q / cL s q L) * (κ⁻¹ * t ^ (-p) * S ^ (2 * α - q + 1)) * pref := by
    rcases le_or_gt (2 * x₁) x with h2x | h2x
    · exact zone2_II5_term2_A h hJ₀ htStar ht1 hx₁_le h2x (hY_all t htw x hx)
    · exact zone2_II5_term2_B h hγ₃ hJ₀ htStar ht1 hx h2x hB_ev1 hB_ev2
  linarith

/-- Lemma `\ref{epubed}` Part II (sharp corrected form): on Zone 2 `x ≥ x₁(t) + R(t)` with
`R(t) = γ₃ t⁻¹ x₁(t)`, there exist `t₂ > t⋆` and positive constants `C₃, C₄, C₆` (with explicit
`κ`-independent `C₅ = c5ExpUpper s q L J₀`) bounding `D[Ψ](t, x)` with `(1 - ln ψ)^(2α - q + 1)`
in the numerator (matching lines 2084 and 2160 of `main-arxiv.tex`). -/
theorem exists_nonlocalPVOp_psiTrunc_zone2 {α r s p q κ L γ₃ : ℝ} {J : ℝ → ℝ}
    {J₀ J₁ R₀ : ℝ} (h : IsExpUpperAdmissible α r s p q κ L)
    (hK : IsDecayKernelHyp J (fun z ↦ z ^ (-(2 * s + 1))) J₀ J₁ R₀)
    (hγ₃ : 0 < γ₃) :
    ∃ t₂ > tStar α r, ∃ C₃ > 0, ∃ C₄ > 0, ∃ C₆ > 0,
      ∀ t ≥ t₂, ∀ x ≥ xLevel α r s p q κ L 1 t + γ₃ * t⁻¹ * xLevel α r s p q κ L 1 t,
        nonlocalPVOp J (psiTrunc α r s p q κ L t) x ≤
          (C₃ * (Real.log x ^ (α + 1) / x ^ min (2 * s) 1) +
            C₄ * (Real.log x ^ qBar α s q / x ^ s) +
            c5ExpUpper s q L J₀ * (κ⁻¹ * t ^ (-p) *
              (1 - Real.log (psi α r s p q κ L t x)) ^ (2 * α - q + 1)) +
            C₆ * Real.exp (-(1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1)))) *
          (psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α) := by
  have hJ := isSymmetricLevyKernel_of_isDecayKernelHyp hK
  have hα := h.alpha_pos; have hr := h.r_pos; have hs := h.s_pos; have hJ₀ := hK.J₀_pos
  have ha1 : 0 < α + 1 := by linarith
  -- Choose `γ₄ > 0` small enough for shift bounds and `x * B < x - x₁`
  set cA := cAlpha α s
  have hcA : 0 < cA := cAlpha_pos hα hs
  set γ₄ := min (min (1 / 4) (1 / (8 * (2 * s) ^ (α + 1))))
      (min (1 / (4 * cA)) ((γ₃ * r * (α + 1)) / (4 * (4 * s) ^ (α + 1))))
  have hγ₄ : 0 < γ₄ := lt_min (lt_min (by norm_num) (by positivity))
    (lt_min (by positivity) (by positivity))
  have hγ₄_quarter : γ₄ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hγ₄_lin : 2 * (2 * s) ^ (α + 1) * γ₄ ≤ 1 / 4 := by
    have h1 : γ₄ ≤ 1 / (8 * (2 * s) ^ (α + 1)) := (min_le_left _ _).trans (min_le_right _ _)
    have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (2 * s) ^ (α + 1))
    exact hm.trans_eq (by field_simp [(Real.rpow_pos_of_pos (mul_pos two_pos hs) _).ne']; ring)
  have hγ₄_quad : cA * γ₄ ^ 2 ≤ 1 / 4 := by
    have h1 : γ₄ ≤ 1 / (4 * cA) := (min_le_right _ _).trans (min_le_left _ _)
    have hsq : γ₄ ^ 2 ≤ γ₄ := by nlinarith
    exact (mul_le_mul_of_nonneg_left (hsq.trans h1) hcA.le).trans_eq (by field_simp [hcA.ne'])
  have hγ₄_R : γ₄ ≤ (γ₃ * r * (α + 1)) / (4 * (4 * s) ^ (α + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  -- Collect thresholds from inner, concavity, `II₅`, `log x₁`, `R(t) ≥ 1`, and `x * B > 1`
  obtain ⟨t_in, _, C₆, hC₆, hIn⟩ := nonlocalInnerOp_psiTrunc_bound h hK
  obtain ⟨t_w, ht_w_ge, hY_all⟩ := exists_v0Inv_psi_le_sub_xLevel h hγ₃
  obtain ⟨t₃, _, C₄, hC₄, hII5⟩ := zone2_II5_le h hK hγ₃ hγ₄
  obtain ⟨t_log, _, hlog_ge⟩ := log_xLevel_one_ge_quarter h
  have hR_ev : ∀ᶠ t : ℝ in atTop, 1 ≤ γ₃ * t⁻¹ * xLevel α r s p q κ L 1 t :=
    ((tendsto_xLevel_mul_rpow_atTop h one_mem_Ioc_two hγ₃ (a := -1)).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ _ ↦ by rw [Real.rpow_neg_one])).eventually
      (eventually_ge_atTop 1)
  obtain ⟨RB, hRB⟩ := eventually_atTop.mp
    ((tendsto_log_rpow_div_rpow_atTop (α + 1) zero_lt_one).eventually (Iio_mem_nhds hγ₄))
  have hx₁_ev : ∀ᶠ t : ℝ in atTop, RB ≤ xLevel α r s p q κ L 1 t :=
    ((tendsto_xLevel_mul_rpow_atTop h one_mem_Ioc_two one_pos (a := 0)).congr fun t ↦ by
      simp [Real.rpow_zero]).eventually (eventually_ge_atTop RB)
  obtain ⟨t_ev, ht_ev⟩ := eventually_atTop.mp (hR_ev.and hx₁_ev)
  set C₃ := 2 * J₀ * (2 * s * ((1 + |Real.log (cL s q L)|) / 2 + 2 * s) ^ α) *
      Real.exp (1 / 2) * (2 : ℝ) ^ α * (if 2 * s = 1 then 1 else |1 - 2 * s|⁻¹)
  have hC₃ : 0 < C₃ := by
    have hif : 0 < (if 2 * s = 1 then (1 : ℝ) else |1 - 2 * s|⁻¹) := by
      split_ifs with heq
      · exact one_pos
      · exact inv_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm heq)))
    dsimp [C₃]; positivity
  set t₂ := max (max (max t_in t_w) (max t₃ t_log))
      (max (max (tDag α r s p q κ L) (tStar α r + 1)) (max γ₃ t_ev))
  have ht₂_gt : tStar α r < t₂ :=
    (lt_add_one _).trans_le (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
  refine ⟨t₂, ht₂_gt, C₃, hC₃, C₄, hC₄, C₆, hC₆, fun t ht x hx ↦ ?_⟩
  have ht_in : t_in ≤ t :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans ht
  have ht_w : t_w ≤ t :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans ht
  have ht₃' : t₃ ≤ t :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans ht
  have ht_log' : t_log ≤ t :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans ht
  have htDag : tDag α r s p q κ L ≤ t :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans ht
  have htStar : tStar α r ≤ t := (ht₂_gt.trans_le ht).le
  have ht1 : 1 ≤ t := (le_max_right _ _).trans (ht_w_ge.trans ht_w)
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have htγ₃ : γ₃ ≤ t :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans ht
  obtain ⟨hR1, hx₁_RB⟩ := ht_ev t
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans ht)
  set x₁ := xLevel α r s p q κ L 1 t
  set R := γ₃ * t⁻¹ * x₁
  have hx₁L : L < x₁ := xLevel_gt_L h one_mem_Ioc_two htStar
  have hx₁0 : 0 < x₁ := h.L_pos.trans hx₁L
  have hR0 : 0 < R := by linarith
  have hx₁_le : x₁ ≤ x := by linarith
  have hx_x11 : x₁ + 1 ≤ x := by linarith
  have hxL : L < x := hx₁L.trans_le hx₁_le
  have hx0 : 0 < x := h.L_pos.trans hxL
  have hlogx2 : 2 ≤ Real.log x := h.two_le_log_L.trans (Real.log_le_log h.L_pos hxL.le)
  have hlogx0 : 0 < Real.log x := two_pos.trans_le hlogx2
  set B := γ₄ / Real.log x ^ (α + 1)
  have hlog_pow1 : 1 ≤ Real.log x ^ (α + 1) := Real.one_le_rpow (by linarith) ha1.le
  have hB_half : B < 1 / 2 := by
    have h1 : B ≤ γ₄ := div_le_self hγ₄.le hlog_pow1
    linarith
  have hBx1 : 1 < x * B := by
    have hlt := hRB x (hx₁_RB.trans hx₁_le)
    rw [Real.rpow_one, div_lt_iff₀ hx0] at hlt
    dsimp [B]; rw [mul_div_assoc', one_lt_div (Real.rpow_pos_of_pos hlogx0 _)]; linarith
  have hBx_sub : x * B < x - x₁ := by
    have hR_le_x₁ : R ≤ x₁ := by
      have : γ₃ * t⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one ht0]; exact htγ₃
      dsimp [R]; nlinarith
    have hlogx₁_ge := hlog_ge t ht_log'
    have hlogxR_ge : (1 / (4 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1)) ≤ Real.log (x₁ + R) :=
      hlogx₁_ge.trans (Real.log_le_log hx₁0 (by linarith))
    have hlogxR_pow :
        (1 / (4 * s)) ^ (α + 1) * (r * (α + 1) * t) ≤ Real.log (x₁ + R) ^ (α + 1) := by
      calc (1 / (4 * s)) ^ (α + 1) * (r * (α + 1) * t)
          = ((1 / (4 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) ^ (α + 1) := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
              one_div_mul_cancel ha1.ne', Real.rpow_one]
        _ ≤ Real.log (x₁ + R) ^ (α + 1) := Real.rpow_le_rpow (by positivity) hlogxR_ge ha1.le
    have hB_xR : (x₁ + R) * (γ₄ / Real.log (x₁ + R) ^ (α + 1)) ≤ (1 / 2) * R := by
      have h1 : x₁ + R ≤ 2 * x₁ := by linarith
      have h2 : γ₄ * (2 * x₁) ≤ (1 / 2) * R * ((1 / (4 * s)) ^ (α + 1) * (r * (α + 1) * t)) := by
        have h3 := mul_le_mul_of_nonneg_right hγ₄_R (by positivity : 0 ≤ 2 * x₁)
        refine h3.trans_eq ?_
        dsimp [R]; rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow]
        have := (Real.rpow_pos_of_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hs) (α + 1)).ne'
        have := ht0.ne'; field_simp; ring
      have h3 : (x₁ + R) * γ₄ ≤ (1 / 2) * R * Real.log (x₁ + R) ^ (α + 1) :=
        (mul_le_mul_of_nonneg_right h1 hγ₄.le).trans
          ((by linarith : 2 * x₁ * γ₄ ≤ _).trans
            (mul_le_mul_of_nonneg_left hlogxR_pow (by positivity)))
      rw [mul_div_assoc', div_le_iff₀ (Real.rpow_pos_of_pos
        (h.log_L_pos.trans_le (Real.log_le_log h.L_pos (by linarith))) _)]
      exact h3
    have h1B_mono : 1 - γ₄ / Real.log (x₁ + R) ^ (α + 1) ≤ 1 - B := by
      have hlogR : 0 < Real.log (x₁ + R) :=
        h.log_L_pos.trans_le (Real.log_le_log h.L_pos (by linarith))
      have hpow_le : Real.log (x₁ + R) ^ (α + 1) ≤ Real.log x ^ (α + 1) :=
        Real.rpow_le_rpow hlogR.le (Real.log_le_log (by linarith) hx) ha1.le
      have := div_le_div_of_nonneg_left hγ₄.le (Real.rpow_pos_of_pos hlogR _) hpow_le
      dsimp [B]; linarith
    have hprod_ge : (x₁ + R) * (1 - γ₄ / Real.log (x₁ + R) ^ (α + 1)) ≤ x * (1 - B) :=
      mul_le_mul hx h1B_mono (by
        have hlogR2 : 2 ≤ Real.log (x₁ + R) :=
          h.two_le_log_L.trans (Real.log_le_log h.L_pos (by linarith))
        have h1 : γ₄ / Real.log (x₁ + R) ^ (α + 1) ≤ γ₄ :=
          div_le_self hγ₄.le (Real.one_le_rpow (by linarith) ha1.le)
        linarith) hx0.le
    linarith
  have hB_mem : B ∈ Ioo (1 / x) (min (1 / 2) ((x - x₁) / x)) :=
    ⟨(div_lt_iff₀ hx0).mpr (by linarith), lt_min hB_half ((lt_div_iff₀ hx0).mpr (by linarith))⟩
  have hrem_le : 2 * (2 * s) ^ (α + 1) * Real.log x ^ α * B +
      cAlpha α s * Real.log x ^ (2 * α) * B ^ 2 ≤ 1 / 2 := by
    have hterm_a : 2 * (2 * s) ^ (α + 1) * Real.log x ^ α * B ≤ 1 / 4 := by
      have heq : Real.log x ^ α * B = γ₄ / Real.log x := by
        dsimp [B]; rw [Real.rpow_add_one hlogx0.ne']
        have := (Real.rpow_pos_of_pos hlogx0 α).ne'; have := hlogx0.ne'; field_simp
      rw [mul_assoc, heq]
      exact (mul_le_mul_of_nonneg_left (div_le_self hγ₄.le (by linarith)) (by positivity)).trans
        hγ₄_lin
    have hterm_b : cAlpha α s * Real.log x ^ (2 * α) * B ^ 2 ≤ 1 / 4 := by
      have heq : Real.log x ^ (2 * α) * B ^ 2 = γ₄ ^ 2 / Real.log x ^ 2 := by
        dsimp [B]; rw [div_pow, ← Real.rpow_natCast (Real.log x ^ (α + 1)),
          ← Real.rpow_mul hlogx0.le, show (α + 1) * (2 : ℕ) = 2 * α + 2 by push_cast; ring,
          Real.rpow_add hlogx0, Real.rpow_two]
        have := (Real.rpow_pos_of_pos hlogx0 (2 * α)).ne'; have := hlogx0.ne'; field_simp
      rw [mul_assoc, heq]
      exact (mul_le_mul_of_nonneg_left (div_le_self (sq_nonneg γ₄) (by nlinarith))
        hcA.le).trans hγ₄_quad
    linarith
  have hshift_psi : psi α r s p q κ L t (x * (1 - B)) ≤ Real.exp (1 / 2) * psi α r s p q κ L t x :=
    (div_le_iff₀ psi_pos_of_xLevel_le).mp
      ((psi_mul_one_sub_div_le_exp_sq h htDag hx_x11 hB_mem).trans (Real.exp_le_exp.mpr hrem_le))
  have hshift_S : (1 / 2) * (1 - Real.log (psi α r s p q κ L t x)) ≤
      1 - Real.log (psi α r s p q κ L t (x * (1 - B))) := by
    have hS0 : 0 < 1 - Real.log (psi α r s p q κ L t x) := zero_lt_one.trans_le <| by
      simpa [Real.log_one] using one_sub_log_psi_ge_of_xLevel_le h one_mem_Ioc_two htStar hx₁_le
    exact (le_div_iff₀ hS0).mp
      ((by linarith : (1 / 2 : ℝ) ≤ _).trans (one_sub_log_psi_mul_one_sub_div_ge h htDag hx_x11
        hB_mem))
  -- Split `nonlocalPVOp` into `II₃`, `y ≤ -1` (≤ 0), `II₄`, `II₅`, `II₁`
  have hout_int := hJ.integrableOn_outer_diff x one_pos
    (continuous_psiTrunc_x h htStar).aestronglyMeasurable (psiTrunc_bdd h htStar)
  have h_left : ∫ y in Iic (-1 : ℝ),
      (psiTrunc α r s p q κ L t (x - y) - psiTrunc α r s p q κ L t x) * J y ≤ 0 :=
    setIntegral_nonpos measurableSet_Iic fun y (hy : y ≤ -1) ↦
      mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (antitone_psiTrunc_x h htStar (by linarith))) (hJ.nonneg y)
  have hIci_split : ∫ y in Ici (1 : ℝ),
      (psiTrunc α r s p q κ L t (x - y) - psiTrunc α r s p q κ L t x) * J y =
      (∫ y in Ico (1 : ℝ) (x * B),
        (psiTrunc α r s p q κ L t (x - y) - psiTrunc α r s p q κ L t x) * J y) +
      (∫ y in Ico (x * B) (x - x₁),
        (psiTrunc α r s p q κ L t (x - y) - psiTrunc α r s p q κ L t x) * J y) +
      (∫ y in Ici (x - x₁),
        (psiTrunc α r s p q κ L t (x - y) - psiTrunc α r s p q κ L t x) * J y) := by
    have hsub : ∀ S' ⊆ Ici (1 : ℝ), IntegrableOn (fun y ↦ (psiTrunc α r s p q κ L t (x - y) -
        psiTrunc α r s p q κ L t x) * J y) S' volume := fun S' hS' ↦
      hout_int.mono_set fun y hy ↦ le_trans (hS' hy) (le_abs_self _)
    have hA := hsub (Ico 1 (x * B)) fun _ hy ↦ hy.1
    have hB_int := hsub (Ico (x * B) (x - x₁)) fun _ hy ↦ hBx1.le.trans hy.1
    have hC := hsub (Ici (x - x₁)) fun _ hy ↦ (hBx1.trans hBx_sub).le.trans hy
    have hu1 : Ico (1 : ℝ) (x * B) ∪ Ico (x * B) (x - x₁) = Ico 1 (x - x₁) :=
      Ico_union_Ico_eq_Ico hBx1.le hBx_sub.le
    have hu2 : Ico (1 : ℝ) (x - x₁) ∪ Ici (x - x₁) = Ici 1 :=
      Ico_union_Ici_eq_Ici (hBx1.trans hBx_sub).le
    have hdisj2 : Disjoint (Ico (1 : ℝ) (x - x₁)) (Ici (x - x₁)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h1.2 h2
    have hdisj1 : Disjoint (Ico (1 : ℝ) (x * B)) (Ico (x * B) (x - x₁)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h1.2 h2.1
    rw [← hu2, setIntegral_union hdisj2 measurableSet_Ici
        (hsub _ fun _ hy ↦ hy.1) hC,
      ← hu1, setIntegral_union hdisj1 measurableSet_Ico hA hB_int]
  have h1 := hIn t ht_in x hx₁_le
  have h2 := zone2_II1_le h hK htStar ht1 (by linarith) (hY_all t ht_w x hx)
  have h4 := zone2_II4_le h hK htStar hx₁_le hB_half hBx1 hBx_sub hshift_psi hshift_S
  have h5 := hII5 t ht₃' x hx hB_half hBx1 hBx_sub hshift_psi
  have hc5_eq : J₀ * (2 * s) ^ (q - 1) / cL s q L + 2 * J₀ * (2 * s) ^ q / cL s q L =
      c5ExpUpper s q L J₀ := by
    rw [c5ExpUpper_def, Real.rpow_sub (mul_pos two_pos hs) q 1, Real.rpow_one]
    have := (mul_pos two_pos hs).ne'; have := (cL_pos (s := s) (q := q) h.one_lt_L).ne'
    field_simp; ring
  rw [nonlocalPVOp_def, nonlocalOuterOp_eq_Iic_add_Ici one_pos hout_int, hIci_split]
  calc _ ≤ C₆ * Real.exp (-(1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) *
          (psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α) +
        (0 + (C₃ * (Real.log x ^ (α + 1) / x ^ min (2 * s) 1) *
          (psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α) +
        (C₄ * (Real.log x ^ qBar α s q / x ^ s) *
          (psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α) +
        (2 * J₀ * (2 * s) ^ q / cL s q L) * (κ⁻¹ * t ^ (-p) *
          (1 - Real.log (psi α r s p q κ L t x)) ^ (2 * α - q + 1)) *
          (psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α)) +
        (J₀ * (2 * s) ^ (q - 1) / cL s q L) * (κ⁻¹ * t ^ (-p) *
          (1 - Real.log (psi α r s p q κ L t x)) ^ (2 * α - q + 1)) *
          (psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α))) := by linarith
    _ = _ := by rw [← hc5_eq]; ring

/-! ### Section 2: Counterexample to the Zone-2 Denominator Exponent Sign Typo -/

private lemma psi_le_exp_mul_v0 {α r s p q κ L t x : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (ht : tStar α r ≤ t)
    (hx₁ : xLevel α r s p q κ L 1 t ≤ x) :
    psi α r s p q κ L t x ≤ Real.exp (r * (α + 1) * t) * ((1 + κ * t ^ p) * v0 s q L x) := by
  have hα := h.alpha_pos; have hr := h.r_pos; have ha1 : 0 < α + 1 := by linarith
  have ht0 : 0 < t := (tStar_pos hα hr).trans_le ht
  set P := 1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)
  set c := r * (α + 1) * t
  have hrad := psiRadicand_pos_of_xLevel_le h one_mem_Ioc_two ht hx₁
  have hP_ge1 : 1 ≤ P :=
    (Real.one_le_rpow (by
      simp only [Real.log_one, sub_zero, Real.one_rpow]
      linarith [one_le_r_mul_t hα hr ht]) (by positivity)).trans
      (one_sub_log_mul_v0_ge_of_xLevel_le h one_mem_Ioc_two ht hx₁)
  have hP0 : 0 < P := zero_lt_one.trans_le hP_ge1
  set u := c / P ^ (α + 1)
  have hu0 : 0 ≤ u := div_nonneg (by dsimp [c]; positivity) (Real.rpow_nonneg hP0.le _)
  have hu1 : u ≤ 1 := (div_le_one (Real.rpow_pos_of_pos hP0 _)).mpr
    (by linarith [show (1 : ℝ) ≤ P ^ (α + 1) - c by simpa [Real.log_one] using hrad.2])
  have hbern := one_sub_rpow_ge_one_sub (one_div_pos.mpr ha1).le
    ((div_le_one ha1).mpr (by linarith)) hu0 hu1
  have hrad_eq : (P ^ (α + 1) - c) ^ (1 / (α + 1)) = P * (1 - u) ^ (1 / (α + 1)) := by
    rw [show P ^ (α + 1) - c = P ^ (α + 1) * (1 - u) by
      dsimp [u]; field_simp [(Real.rpow_pos_of_pos hP0 _).ne'],
      Real.mul_rpow (Real.rpow_nonneg hP0.le _) (sub_nonneg.mpr hu1),
      ← Real.rpow_mul hP0.le, mul_one_div_cancel ha1.ne', Real.rpow_one]
  have hPu : P * u = c / P ^ α := by
    dsimp [u]; rw [Real.rpow_add_one hP0.ne']
    field_simp [hP0.ne', (Real.rpow_pos_of_pos hP0 α).ne']
  have hdiff : P - (P ^ (α + 1) - c) ^ (1 / (α + 1)) ≤ c := by
    rw [hrad_eq]
    have h1 : c / P ^ α ≤ c :=
      div_le_self (by dsimp [c]; positivity) (Real.one_le_rpow hP_ge1 hα.le)
    nlinarith
  rw [psi_def, show Real.exp c * ((1 + κ * t ^ p) * v0 s q L x) =
    Real.exp (c + Real.log ((1 + κ * t ^ p) * v0 s q L x)) by
    rw [Real.exp_add, Real.exp_log (mul_v0_pos_of_xLevel_le h ht)]]
  exact Real.exp_le_exp.mpr (by dsimp [P, c] at hdiff ⊢; linarith)

/-- Counterexample to the literal Zone-2 denominator exponent `(1 - ln ψ)^(2α - q + 1)` printed
in Lemma `\ref{epubed}` Part II (`main-arxiv.tex`, lines 1869 and 2097): whenever `0 < q < α`,
for every admissible parameter tuple and `γ₃ : ℝ`, the literal denominator bound fails on the
canonical algebraic kernel `canonicalAlgKernel s` as `x → +∞` at fixed `t`. -/
theorem not_exists_nonlocalPVOp_psiTrunc_zone2_denom {α r s p q κ L γ₃ : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (hqα : q < α) :
    ¬∃ t₂ > tStar α r, ∃ C₃ > 0, ∃ C₄ > 0, ∃ C₅ > 0, ∃ C₆ > 0,
      ∀ t ≥ t₂, ∀ x ≥ xLevel α r s p q κ L 1 t + γ₃ * t⁻¹ * xLevel α r s p q κ L 1 t,
        nonlocalPVOp (canonicalAlgKernel s) (psiTrunc α r s p q κ L t) x ≤
          (C₃ * (Real.log x ^ (α + 1) / x ^ min (2 * s) 1) +
            C₄ * (Real.log x ^ qBar α s q / x ^ s) +
            C₅ * (κ⁻¹ * t ^ (-p) /
              (1 - Real.log (psi α r s p q κ L t x)) ^ (2 * α - q + 1)) +
            C₆ * Real.exp (-(1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1)))) *
          (psi α r s p q κ L t x / (1 - Real.log (psi α r s p q κ L t x)) ^ α) := by
  rintro ⟨t₂, ht₂, C₃, hC₃, C₄, hC₄, C₅, hC₅, C₆, hC₆, hBound⟩
  have hα := h.alpha_pos; have hr := h.r_pos; have hs := h.s_pos; have hq := h.q_pos
  have hK := isDecayKernelHyp_canonicalAlgKernel hs
  have hJ := isSymmetricLevyKernel_of_isDecayKernelHyp hK
  set t := max t₂ (tStar α r + 1)
  have ht_ge : t₂ ≤ t := le_max_left _ _
  have htStar : tStar α r ≤ t := (le_of_lt (lt_add_one _)).trans (le_max_right _ _)
  have ht0 : 0 < t := (tStar_pos hα hr).trans_le htStar
  set x₁ := xLevel α r s p q κ L 1 t
  set xh := xLevel α r s p q κ L (1 / 2) t
  set R := γ₃ * t⁻¹ * x₁
  have hx₁L : L < x₁ := xLevel_gt_L h one_mem_Ioc_two htStar
  have hx₁0 : 0 < x₁ := h.L_pos.trans hx₁L
  set Kt := Real.exp (r * (α + 1) * t) * (1 + κ * t ^ p) * cL s q L
  have hKt : 0 < Kt := by
    have := mul_pos h.kappa_pos (Real.rpow_pos_of_pos ht0 p)
    have := cL_pos (s := s) (q := q) h.one_lt_L
    dsimp [Kt]; positivity
  set M₁ := 2 * s * ((1 + |Real.log (cL s q L)|) / 2 + 2 * s) ^ α
  have hM₁ : 0 < M₁ := by dsimp [M₁]; positivity
  set Cs := if 2 * s = 1 then (1 : ℝ) else |1 - 2 * s|⁻¹
  have hCs : 0 < Cs := by
    dsimp [Cs]; split_ifs with heq
    · exact one_pos
    · exact inv_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm heq)))
  -- Asymptotic decay as `x → ∞` of negative dispersal part and all four RHS terms (`* x^(2s)`)
  have hneg_ev : ∀ᶠ x : ℝ in atTop,
      M₁ * Cs * Kt * (Real.log x ^ (q + α + 1) / x ^ min (2 * s) 1) +
        (1 / (2 * s)) * Kt * (Real.log x ^ q / x ^ (2 * s)) < 1 / (8 * s) := by
    have h1 : Tendsto (fun x : ℝ ↦ M₁ * Cs * Kt * (Real.log x ^ (q + α + 1) / x ^ min (2 * s) 1))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_log_rpow_div_rpow_atTop (q + α + 1) (lt_min (by positivity) one_pos)).const_mul
          (M₁ * Cs * Kt)
    have h2 : Tendsto (fun x : ℝ ↦ (1 / (2 * s)) * Kt * (Real.log x ^ q / x ^ (2 * s)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_log_rpow_div_rpow_atTop q (by positivity : 0 < 2 * s)).const_mul
          ((1 / (2 * s)) * Kt)
    have h12 : Tendsto (fun x : ℝ ↦ M₁ * Cs * Kt * (Real.log x ^ (q + α + 1) / x ^ min (2 * s) 1) +
        (1 / (2 * s)) * Kt * (Real.log x ^ q / x ^ (2 * s))) atTop (𝓝 0) := by
      simpa only [add_zero] using h1.add h2
    exact h12.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / (8 * s)))
  have hS_ev : ∀ᶠ x : ℝ in atTop,
      s * Real.log x ≤ 1 - Real.log Kt - q * Real.log (Real.log x) + 2 * s * Real.log x := by
    have h1 : Tendsto (fun x : ℝ ↦ (|1 - Real.log Kt| + q * Real.log (Real.log x)) / Real.log x)
        atTop (𝓝 0) := by
      have ha : Tendsto (fun x : ℝ ↦ |1 - Real.log Kt| / Real.log x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
      have hb : Tendsto (fun x : ℝ ↦ q * (Real.log (Real.log x) ^ (1 : ℝ) / Real.log x ^ (1 : ℝ)))
          atTop (𝓝 0) := by
        simpa [mul_zero] using ((tendsto_log_rpow_div_rpow_atTop 1 zero_lt_one).comp
          Real.tendsto_log_atTop).const_mul q
      have hab : Tendsto (fun x : ℝ ↦ |1 - Real.log Kt| / Real.log x +
          q * (Real.log (Real.log x) ^ (1 : ℝ) / Real.log x ^ (1 : ℝ))) atTop (𝓝 0) := by
        simpa only [add_zero] using ha.add hb
      refine hab.congr' ?_
      filter_upwards [eventually_gt_atTop (Real.exp 1)] with x hx
      have hlog : 1 < Real.log x := by
        simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hx
      simp only [Real.rpow_one]; ring
    filter_upwards [eventually_gt_atTop (Real.exp 1), h1.eventually (Iio_mem_nhds hs)] with x hx hlt
    have hlog0 : 0 < Real.log x := zero_lt_one.trans
      (by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hx)
    have hm := (div_lt_iff₀ hlog0).mp hlt
    linarith [neg_le_abs (1 - Real.log Kt)]
  have hrhs_ev : ∀ᶠ x : ℝ in atTop,
      C₃ * Kt * s ^ (-α) * (Real.log x ^ (q + 1) / x ^ min (2 * s) 1) +
      C₄ * Kt * s ^ (-α) * (Real.log x ^ (qBar α s q + q - α) / x ^ s) +
      C₅ * κ⁻¹ * t ^ (-p) * Kt * s ^ (-(3 * α - q + 1)) * Real.log x ^ (2 * q - 3 * α - 1) +
      C₆ * Real.exp (-(1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) * Kt * s ^ (-α) *
        Real.log x ^ (q - α) < 1 / (8 * s) := by
    have h1 : Tendsto (fun x : ℝ ↦ C₃ * Kt * s ^ (-α) * (Real.log x ^ (q + 1) / x ^ min (2 * s) 1))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_log_rpow_div_rpow_atTop (q + 1) (lt_min (by positivity) one_pos)).const_mul
          (C₃ * Kt * s ^ (-α))
    have h2 : Tendsto (fun x : ℝ ↦ C₄ * Kt * s ^ (-α) *
        (Real.log x ^ (qBar α s q + q - α) / x ^ s)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_log_rpow_div_rpow_atTop (qBar α s q + q - α) hs).const_mul (C₄ * Kt * s ^ (-α))
    have h3 : Tendsto (fun x : ℝ ↦ C₅ * κ⁻¹ * t ^ (-p) * Kt * s ^ (-(3 * α - q + 1)) *
        Real.log x ^ (2 * q - 3 * α - 1)) atTop (𝓝 0) := by
      have hneg := (tendsto_rpow_neg_atTop (by linarith : 0 < 3 * α + 1 - 2 * q)).comp
        Real.tendsto_log_atTop
      simpa [mul_zero, show -(3 * α + 1 - 2 * q) = 2 * q - 3 * α - 1 by ring] using
        hneg.const_mul (C₅ * κ⁻¹ * t ^ (-p) * Kt * s ^ (-(3 * α - q + 1)))
    have h4 : Tendsto (fun x : ℝ ↦
        C₆ * Real.exp (-(1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) *
        Kt * s ^ (-α) * Real.log x ^ (q - α)) atTop (𝓝 0) := by
      have hneg := (tendsto_rpow_neg_atTop (sub_pos.mpr hqα)).comp Real.tendsto_log_atTop
      simpa [mul_zero, neg_sub] using
        hneg.const_mul (C₆ * Real.exp (-(1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) *
          Kt * s ^ (-α))
    have h1234 : Tendsto (fun x : ℝ ↦
        C₃ * Kt * s ^ (-α) * (Real.log x ^ (q + 1) / x ^ min (2 * s) 1) +
        C₄ * Kt * s ^ (-α) * (Real.log x ^ (qBar α s q + q - α) / x ^ s) +
        C₅ * κ⁻¹ * t ^ (-p) * Kt * s ^ (-(3 * α - q + 1)) * Real.log x ^ (2 * q - 3 * α - 1) +
        C₆ * Real.exp (-(1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) * Kt * s ^ (-α) *
          Real.log x ^ (q - α)) atTop (𝓝 0) := by
      simpa only [add_zero] using ((h1.add h2).add h3).add h4
    exact h1234.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / (8 * s)))
  obtain ⟨x, ⟨hx_neg, hx_S⟩, ⟨hx_rhs, hx_big⟩⟩ :=
    ((hneg_ev.and hS_ev).and (hrhs_ev.and (eventually_ge_atTop
      (max (max (x₁ + R) (x₁ + 1)) (max xh (Real.exp 2)))))).exists
  have hx_zone : x₁ + R ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx_big
  have hx_x11 : x₁ + 1 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx_big
  have hx_xh : xh ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx_big
  have hx_e2 : Real.exp 2 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx_big
  have hx₁_le : x₁ ≤ x := by linarith
  have hxL : L < x := hx₁L.trans_le hx₁_le
  have hx0 : 0 < x := h.L_pos.trans hxL
  have hlogx2 : 2 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hx_e2
  have hlogx0 : 0 < Real.log x := two_pos.trans_le hlogx2
  have hpsi_ub : psi α r s p q κ L t x ≤ Kt * Real.log x ^ q / x ^ (2 * s) := by
    have h1 := psi_le_exp_mul_v0 h htStar hx₁_le
    rw [v0_of_ge hxL.le] at h1
    exact h1.trans_eq (by dsimp [Kt]; ring)
  set S := 1 - Real.log (psi α r s p q κ L t x)
  have hS_ge1 : 1 ≤ S := by
    simpa [S, Real.log_one] using one_sub_log_psi_ge_of_xLevel_le h one_mem_Ioc_two htStar hx₁_le
  have hS_ge_slog : s * Real.log x ≤ S := by
    have h1 := Real.log_le_log psi_pos_of_xLevel_le hpsi_ub
    rw [Real.log_div (mul_ne_zero hKt.ne' (Real.rpow_pos_of_pos hlogx0 q).ne')
        (Real.rpow_pos_of_pos hx0 (2 * s)).ne',
      Real.log_mul hKt.ne' (Real.rpow_pos_of_pos hlogx0 q).ne',
      Real.log_rpow hlogx0, Real.log_rpow hx0] at h1
    dsimp [S]; linarith
  -- Lower bound on `D[Ψ](t, x)`
  have h_in_nn : 0 ≤ nonlocalInnerOp (canonicalAlgKernel s) 1 (psiTrunc α r s p q κ L t) x := by
    rw [nonlocalInnerOp_def]
    refine mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioo fun y hy ↦ ?_)
    have hxpy : x₁ ≤ x + y := by linarith [hy.1]
    have hxmy : x₁ ≤ x - y := by linarith [hy.2]
    rw [psiTrunc_of_ge hxpy, psiTrunc_of_ge hxmy, psiTrunc_of_ge hx₁_le]
    exact mul_nonneg (secondDiff_nonneg_of_convexOn (convexOn_psi_x h one_mem_Ioc_two htStar)
      hxpy hxmy) (hJ.nonneg y)
  have hout_int := hJ.integrableOn_outer_diff x one_pos
    (continuous_psiTrunc_x h htStar).aestronglyMeasurable (psiTrunc_bdd h htStar)
  have h_right_ge : (1 / (4 * s)) * x ^ (-(2 * s)) ≤
      ∫ y in Ici (1 : ℝ), (psiTrunc α r s p q κ L t (x - y) - psiTrunc α r s p q κ L t x) *
        canonicalAlgKernel s y := by
    have hsub : Ioi (x - x₁) ⊆ Ici (1 : ℝ) := fun y (hy : x - x₁ < y) ↦ by
      change (1 : ℝ) ≤ y; linarith
    have hint_r := hout_int.mono_set (fun _ hy ↦ le_trans hy (le_abs_self _) :
      Ici (1 : ℝ) ⊆ {y | 1 ≤ |y|})
    have hstep1 : ∫ y in Ioi (x - x₁), (psiTrunc α r s p q κ L t (x - y) -
          psiTrunc α r s p q κ L t x) * canonicalAlgKernel s y ≤
        ∫ y in Ici (1 : ℝ), (psiTrunc α r s p q κ L t (x - y) -
          psiTrunc α r s p q κ L t x) * canonicalAlgKernel s y := by
      refine setIntegral_mono_set hint_r ?_ (Eventually.of_forall hsub)
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Ici]
      exact Eventually.of_forall fun y (hy : 1 ≤ y) ↦
        mul_nonneg (sub_nonneg.mpr (antitone_psiTrunc_x h htStar (by linarith))) (hJ.nonneg y)
    have hpsi_half : psi α r s p q κ L t x ≤ 1 / 2 :=
      psi_le_of_xLevel_le h half_mem_Ioc_two htStar hx_xh
    have hint_tail : IntegrableOn (fun y : ℝ ↦ y ^ (-(1 + 2 * s))) (Ioi (x - x₁)) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith : 0 < x - x₁)
    have hstep2 : (1 / 2 : ℝ) * ∫ y in Ioi (x - x₁), y ^ (-(1 + 2 * s)) ≤
        ∫ y in Ioi (x - x₁), (psiTrunc α r s p q κ L t (x - y) -
          psiTrunc α r s p q κ L t x) * canonicalAlgKernel s y := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hint_tail.const_mul (1 / 2)) (hint_r.mono_set hsub)
        measurableSet_Ioi fun y hy ↦ ?_
      have hy1 : 1 ≤ y := hsub hy
      rw [psiTrunc_of_lt (by linarith [hy.out]), psiTrunc_of_ge hx₁_le,
        canonicalAlgKernel_of_one_le_abs (le_trans hy1 (le_abs_self y)),
        abs_of_nonneg (zero_le_one.trans hy1)]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (zero_le_one.trans hy1) _)
    rw [integral_Ioi_rpow_neg_one_sub_two_mul hs (by linarith)] at hstep2
    have hpow_ge : x ^ (-(2 * s)) ≤ (x - x₁) ^ (-(2 * s)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
    calc (1 / (4 * s)) * x ^ (-(2 * s))
        ≤ (1 / (4 * s)) * (x - x₁) ^ (-(2 * s)) :=
          mul_le_mul_of_nonneg_left hpow_ge (by positivity)
      _ = (1 / 2) * (1 / (2 * s) * (x - x₁) ^ (-2 * s)) := by
          rw [show -2 * s = -(2 * s) by ring]; ring
      _ ≤ _ := hstep2.trans hstep1
  have h_left_ge : -(M₁ * Cs * (Real.log x ^ (α + 1) / x ^ min (2 * s) 1) +
      (1 / (2 * s)) * x ^ (-(2 * s))) * psi α r s p q κ L t x ≤
      ∫ y in Iic (-1 : ℝ), (psiTrunc α r s p q κ L t (x - y) - psiTrunc α r s p q κ L t x) *
        canonicalAlgKernel s y := by
    have hch : ∫ y in Iic (-1 : ℝ), (psiTrunc α r s p q κ L t (x - y) -
          psiTrunc α r s p q κ L t x) * canonicalAlgKernel s y =
        ∫ z in Ici (1 : ℝ), (psi α r s p q κ L t (x + z) - psi α r s p q κ L t x) *
          canonicalAlgKernel s z := by
      have hpre : Neg.neg ⁻¹' Ici (1 : ℝ) = Iic (-1 : ℝ) := Set.ext fun y ↦ by
        simp only [mem_preimage, mem_Ici, mem_Iic]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      calc _ = ∫ y in Neg.neg ⁻¹' Ici (1 : ℝ),
            (fun z ↦ (psi α r s p q κ L t (x + z) - psi α r s p q κ L t x) *
              canonicalAlgKernel s z) (-y) := by
            rw [hpre]
            refine setIntegral_congr_fun measurableSet_Iic fun y (hy : y ≤ -1) ↦ ?_
            simp only [psiTrunc_of_ge (by linarith : x₁ ≤ x - y), psiTrunc_of_ge hx₁_le,
              canonicalAlgKernel_neg, show x + (-y) = x - y by ring]
        _ = _ := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
            (MeasurableEquiv.neg ℝ).measurableEmbedding
            (fun z ↦ (psi α r s p q κ L t (x + z) - psi α r s p q κ L t x) *
              canonicalAlgKernel s z) (Ici 1)
    rw [hch]
    have hint_pos : IntegrableOn (fun z ↦ (psi α r s p q κ L t (x + z) -
        psi α r s p q κ L t x) * canonicalAlgKernel s z) (Ici 1) volume := by
      have h1 := hout_int.mono_set (fun y hy ↦ by
        change 1 ≤ |y|; rw [abs_of_neg (by linarith [hy.out])]; linarith [hy.out] :
        Iic (-1 : ℝ) ⊆ {y | 1 ≤ |y|})
      have hpre : Neg.neg ⁻¹' Ici (1 : ℝ) = Iic (-1 : ℝ) := Set.ext fun y ↦ by
        simp only [mem_preimage, mem_Ici, mem_Iic]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      have h2 := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (f := fun z ↦ (psi α r s p q κ L t (x + z) - psi α r s p q κ L t x) *
          canonicalAlgKernel s z) (s := Ici 1)).mp
      rw [hpre] at h2
      exact h2 <| h1.congr_fun (fun y (hy : y ≤ -1) ↦ by
        simp only [Function.comp_apply, canonicalAlgKernel_neg,
          psiTrunc_of_ge (by linarith : x₁ ≤ x - y), psiTrunc_of_ge hx₁_le]
        ring_nf) measurableSet_Iic
    have hx1 : (1 : ℝ) ≤ x := by linarith [h.one_lt_L]
    have hsplit : Ici (1 : ℝ) = Ico 1 x ∪ Ici x := (Ico_union_Ici_eq_Ici hx1).symm
    have hdisj_x : Disjoint (Ico (1 : ℝ) x) (Ici x) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h1.2 h2
    rw [hsplit, setIntegral_union hdisj_x measurableSet_Ici
      (hint_pos.mono_set fun _ hy ↦ hy.1) (hint_pos.mono_set fun _ hy ↦ hx1.trans hy)]
    have hA_ge : -(M₁ * Cs * (Real.log x ^ (α + 1) / x ^ min (2 * s) 1) * psi α r s p q κ L t x) ≤
        ∫ z in Ico (1 : ℝ) x, (psi α r s p q κ L t (x + z) - psi α r s p q κ L t x) *
          canonicalAlgKernel s z := by
      have hd_ge : -(M₁ * (Real.log x ^ α / x) * psi α r s p q κ L t x) ≤
          deriv (fun w ↦ psi α r s p q κ L t w) x := by
        have h1 := (deriv_psi_x_bounds h one_mem_Ioc_two htStar hx₁_le).1
        have h2 : psi α r s p q κ L t x / S ^ α ≤ psi α r s p q κ L t x :=
          div_le_self psi_pos_of_xLevel_le.le (Real.one_le_rpow hS_ge1 hα.le)
        have h3 := mul_le_mul_of_nonneg_left h2
          (mul_nonneg hM₁.le (div_nonneg (Real.rpow_nonneg hlogx0.le α) hx0.le))
        dsimp [M₁, S] at h3 ⊢; linarith
      have hint_z : IntegrableOn (fun z : ℝ ↦ (-(M₁ * (Real.log x ^ α / x) *
          psi α r s p q κ L t x)) * z ^ (-2 * s)) (Ico 1 x) volume :=
        (((ContinuousOn.rpow_const continuousOn_id fun z hz ↦
          Or.inl (by simp only [id_eq]; linarith [hz.1])).integrableOn_compact
          isCompact_Icc).mono_set Ico_subset_Icc_self).const_mul _
      have hmono := setIntegral_mono_on hint_z (hint_pos.mono_set fun _ hy ↦ hy.1)
        measurableSet_Ico fun z hz ↦ by
          have hz0 : 0 < z := by linarith [hz.1]
          have htan := convexOn_add_deriv_mul_le (convexOn_psi_x h one_mem_Ioc_two htStar)
            hx₁_le (by linarith : x₁ ≤ x + z)
            (hasDerivAt_psi_x h one_mem_Ioc_two htStar hx₁_le).differentiableAt
          rw [add_sub_cancel_left] at htan
          have hJz : z * canonicalAlgKernel s z = z ^ (-2 * s) := by
            rw [canonicalAlgKernel_of_one_le_abs (le_trans hz.1 (le_abs_self z)),
              abs_of_nonneg (zero_le_one.trans hz.1), show -(1 + 2 * s) = -1 + -2 * s by ring,
              Real.rpow_add hz0, Real.rpow_neg_one]; field_simp [hz0.ne']
          have h1 : (-(M₁ * (Real.log x ^ α / x) * psi α r s p q κ L t x)) * z ≤
              psi α r s p q κ L t (x + z) - psi α r s p q κ L t x := by
            linarith [mul_le_mul_of_nonneg_right hd_ge hz0.le]
          calc _ = (-(M₁ * (Real.log x ^ α / x) * psi α r s p q κ L t x) * z) *
                canonicalAlgKernel s z := by rw [← hJz]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right h1 (hJ.nonneg z)
      rw [integral_const_mul] at hmono
      have hib := integral_Ico_rpow_neg_two_mul_le (α := α) (s := s) (B_x := x) (x := x)
        hs hx1 le_rfl (by linarith)
      have hpx : 0 < psi α r s p q κ L t x := psi_pos_of_xLevel_le
      have hmul := mul_le_mul_of_nonneg_left hib (mul_nonneg hM₁.le hpx.le)
      dsimp [Cs] at hmul ⊢; linarith
    have hB_ge : -((1 / (2 * s)) * x ^ (-(2 * s)) * psi α r s p q κ L t x) ≤
        ∫ z in Ici x, (psi α r s p q κ L t (x + z) - psi α r s p q κ L t x) *
          canonicalAlgKernel s z := by
      have hint_tail : IntegrableOn (fun z : ℝ ↦ (-psi α r s p q κ L t x) * z ^ (-(1 + 2 * s)))
          (Ici x) volume := by
        rw [integrableOn_Ici_iff_integrableOn_Ioi]
        exact (integrableOn_Ioi_rpow_of_lt (by linarith) hx0).const_mul _
      have hmono := setIntegral_mono_on hint_tail (hint_pos.mono_set fun _ hy ↦ hx1.trans hy)
        measurableSet_Ici fun z (hz : x ≤ z) ↦ by
          have hz1 : 1 ≤ z := hx1.trans hz
          rw [canonicalAlgKernel_of_one_le_abs (le_trans hz1 (le_abs_self z)),
            abs_of_nonneg (zero_le_one.trans hz1)]
          have hpxz : 0 < psi α r s p q κ L t (x + z) := psi_pos_of_xLevel_le
          exact mul_le_mul_of_nonneg_right (by linarith)
            (Real.rpow_nonneg (zero_le_one.trans hz1) _)
      rw [MeasureTheory.integral_Ici_eq_integral_Ioi, integral_const_mul,
        integral_Ioi_rpow_neg_one_sub_two_mul hs hx0, show -2 * s = -(2 * s) by ring] at hmono
      linarith
    linarith
  -- Multiply both sides of `hBound t ht_ge x hx_zone` by `x^(2s)` for contradiction
  have hx2s_pos : 0 < x ^ (2 * s) := Real.rpow_pos_of_pos hx0 (2 * s)
  have hD_ge : (1 / (8 * s)) * x ^ (-(2 * s)) <
      nonlocalPVOp (canonicalAlgKernel s) (psiTrunc α r s p q κ L t) x := by
    have hneg_bd : (M₁ * Cs * (Real.log x ^ (α + 1) / x ^ min (2 * s) 1) +
        (1 / (2 * s)) * x ^ (-(2 * s))) * psi α r s p q κ L t x <
        (1 / (8 * s)) * x ^ (-(2 * s)) := by
      have hfac_nn : 0 ≤ M₁ * Cs * (Real.log x ^ (α + 1) / x ^ min (2 * s) 1) +
          (1 / (2 * s)) * x ^ (-(2 * s)) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hpsi_ub hfac_nn
      have h2 : (M₁ * Cs * (Real.log x ^ (α + 1) / x ^ min (2 * s) 1) +
          (1 / (2 * s)) * x ^ (-(2 * s))) * (Kt * Real.log x ^ q / x ^ (2 * s)) =
          (M₁ * Cs * Kt * (Real.log x ^ (q + α + 1) / x ^ min (2 * s) 1) +
            (1 / (2 * s)) * Kt * (Real.log x ^ q / x ^ (2 * s))) * x ^ (-(2 * s)) := by
        have hlg : Real.log x ^ (q + α + 1) = Real.log x ^ (α + 1) * Real.log x ^ q := by
          rw [← Real.rpow_add hlogx0]; congr 1; ring
        rw [Real.rpow_neg hx0.le, hlg]; ring
      rw [h2] at h1
      exact h1.trans_lt (mul_lt_mul_of_pos_right hx_neg (Real.rpow_pos_of_pos hx0 _))
    rw [nonlocalPVOp_def, nonlocalOuterOp_eq_Iic_add_Ici one_pos hout_int]
    have h18 : (1 / (4 * s)) * x ^ (-(2 * s)) = 2 * ((1 / (8 * s)) * x ^ (-(2 * s))) := by ring
    linarith
  have hS_inv_a : S ^ (-α) ≤ s ^ (-α) * Real.log x ^ (-α) := by
    rw [← Real.mul_rpow hs.le hlogx0.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hs hlogx0) hS_ge_slog (by linarith)
  have hS_inv_b : S ^ (-(2 * α - q + 1)) ≤
      s ^ (-(2 * α - q + 1)) * Real.log x ^ (-(2 * α - q + 1)) := by
    rw [← Real.mul_rpow hs.le hlogx0.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hs hlogx0) hS_ge_slog (by linarith)
  have hpref_ub : psi α r s p q κ L t x / S ^ α ≤
      Kt * s ^ (-α) * Real.log x ^ (q - α) * x ^ (-(2 * s)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg (zero_lt_one.trans_le hS_ge1).le]
    refine (mul_le_mul hpsi_ub hS_inv_a (Real.rpow_nonneg (zero_lt_one.trans_le hS_ge1).le _)
      (by positivity)).trans_eq ?_
    rw [Real.rpow_neg hx0.le, Real.rpow_sub hlogx0, Real.rpow_neg hlogx0.le]; ring
  have h_rhs_lt : (C₃ * (Real.log x ^ (α + 1) / x ^ min (2 * s) 1) +
      C₄ * (Real.log x ^ qBar α s q / x ^ s) +
      C₅ * (κ⁻¹ * t ^ (-p) / S ^ (2 * α - q + 1)) +
      C₆ * Real.exp (-(1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1)))) *
      (psi α r s p q κ L t x / S ^ α) < (1 / (8 * s)) * x ^ (-(2 * s)) := by
    have ht1 : C₃ * (Real.log x ^ (α + 1) / x ^ min (2 * s) 1) * (psi α r s p q κ L t x / S ^ α) ≤
        C₃ * Kt * s ^ (-α) * (Real.log x ^ (q + 1) / x ^ min (2 * s) 1) * x ^ (-(2 * s)) := by
      refine (mul_le_mul_of_nonneg_left hpref_ub (by positivity)).trans_eq ?_
      have hlg : Real.log x ^ (α + 1) * Real.log x ^ (q - α) = Real.log x ^ (q + 1) := by
        rw [← Real.rpow_add hlogx0]; congr 1; ring
      calc _ = C₃ * Kt * s ^ (-α) * ((Real.log x ^ (α + 1) * Real.log x ^ (q - α)) /
            x ^ min (2 * s) 1) * x ^ (-(2 * s)) := by ring
        _ = _ := by rw [hlg]
    have ht2 : C₄ * (Real.log x ^ qBar α s q / x ^ s) * (psi α r s p q κ L t x / S ^ α) ≤
        C₄ * Kt * s ^ (-α) * (Real.log x ^ (qBar α s q + q - α) / x ^ s) * x ^ (-(2 * s)) := by
      refine (mul_le_mul_of_nonneg_left hpref_ub (by positivity)).trans_eq ?_
      have hlg : Real.log x ^ qBar α s q * Real.log x ^ (q - α) =
          Real.log x ^ (qBar α s q + q - α) := by rw [← Real.rpow_add hlogx0]; congr 1; ring
      calc _ = C₄ * Kt * s ^ (-α) * ((Real.log x ^ qBar α s q * Real.log x ^ (q - α)) / x ^ s) *
            x ^ (-(2 * s)) := by ring
        _ = _ := by rw [hlg]
    have ht3 : C₅ * (κ⁻¹ * t ^ (-p) / S ^ (2 * α - q + 1)) * (psi α r s p q κ L t x / S ^ α) ≤
        C₅ * κ⁻¹ * t ^ (-p) * Kt * s ^ (-(3 * α - q + 1)) * Real.log x ^ (2 * q - 3 * α - 1) *
          x ^ (-(2 * s)) := by
      have hstep : C₅ * (κ⁻¹ * t ^ (-p) / S ^ (2 * α - q + 1)) ≤
          C₅ * κ⁻¹ * t ^ (-p) * (s ^ (-(2 * α - q + 1)) * Real.log x ^ (-(2 * α - q + 1))) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg (zero_lt_one.trans_le hS_ge1).le]
        have := h.kappa_pos
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS_inv_b (by positivity))
          hC₅.le).trans_eq (by ring)
      refine (mul_le_mul hstep hpref_ub (div_nonneg psi_pos_of_xLevel_le.le
        (Real.rpow_nonneg (zero_lt_one.trans_le hS_ge1).le _))
        (by have := h.kappa_pos; positivity)).trans_eq ?_
      have hs_comb : s ^ (-(2 * α - q + 1)) * s ^ (-α) = s ^ (-(3 * α - q + 1)) := by
        rw [← Real.rpow_add hs]; congr 1; ring
      have hlg_comb : Real.log x ^ (-(2 * α - q + 1)) * Real.log x ^ (q - α) =
          Real.log x ^ (2 * q - 3 * α - 1) := by rw [← Real.rpow_add hlogx0]; congr 1; ring
      calc _ = C₅ * κ⁻¹ * t ^ (-p) * Kt * (s ^ (-(2 * α - q + 1)) * s ^ (-α)) *
            (Real.log x ^ (-(2 * α - q + 1)) * Real.log x ^ (q - α)) * x ^ (-(2 * s)) := by ring
        _ = _ := by rw [hs_comb, hlg_comb]
    have ht4 : C₆ * Real.exp (-(1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) *
        (psi α r s p q κ L t x / S ^ α) ≤
        C₆ * Real.exp (-(1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) * Kt * s ^ (-α) *
          Real.log x ^ (q - α) * x ^ (-(2 * s)) :=
      (mul_le_mul_of_nonneg_left hpref_ub (by positivity)).trans_eq (by ring)
    have hsum : (C₃ * (Real.log x ^ (α + 1) / x ^ min (2 * s) 1) +
        C₄ * (Real.log x ^ qBar α s q / x ^ s) +
        C₅ * (κ⁻¹ * t ^ (-p) / S ^ (2 * α - q + 1)) +
        C₆ * Real.exp (-(1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1)))) *
        (psi α r s p q κ L t x / S ^ α) ≤
        (C₃ * Kt * s ^ (-α) * (Real.log x ^ (q + 1) / x ^ min (2 * s) 1) +
          C₄ * Kt * s ^ (-α) * (Real.log x ^ (qBar α s q + q - α) / x ^ s) +
          C₅ * κ⁻¹ * t ^ (-p) * Kt * s ^ (-(3 * α - q + 1)) * Real.log x ^ (2 * q - 3 * α - 1) +
          C₆ * Real.exp (-(1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) * Kt * s ^ (-α) *
            Real.log x ^ (q - α)) * x ^ (-(2 * s)) := by linarith
    exact hsum.trans_lt (mul_lt_mul_of_pos_right hx_rhs (Real.rpow_pos_of_pos hx0 _))
  linarith [hBound t ht_ge x hx_zone]

end Papers.arxiv_2412_06505.ExpUpper
end
