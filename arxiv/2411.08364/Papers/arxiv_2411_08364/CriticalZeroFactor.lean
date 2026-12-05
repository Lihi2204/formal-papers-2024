module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Roy, Kevin You, "Non-zero values of
   a family of approximations of a class of $L$-functions", arXiv:2411.08364,
   https://arxiv.org/abs/2411.08364. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.LittlewoodRectangle.Basic
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2411_08364.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2411_08364.DirichletEstimates
import Papers.arxiv_2411_08364.GammaArgument
import Papers.arxiv_2411_08364.GammaRatio
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Analytic.Order

/-!
# Factorization, Crossing, and Reflection Helpers for Critical-Line Zeros

This module provides the elementary crossing lower bound, calculus and argument-lift utilities,
divisor comparison identity, and uniform right-edge and critical-line order bounds used in the
proof of the critical-line lower bound (`Papers.arxiv_2411_08364.CriticalZero`).

## Main declarations

* `Papers.arxiv_2411_08364.abs_sub_div_two_pi_sub_one_le_ncard_odd_pi`: lower bound on the
  number of odd-multiple-of-`π` crossings of a continuous real phase on a closed interval.
* `Papers.arxiv_2411_08364.exists_pos_lt_and_lt_finset`,
  `Papers.arxiv_2411_08364.mul_log_sub_mul_log_le_of_sub_le`,
  `Papers.arxiv_2411_08364.absorb_into_U_log_N`: threshold shrinking, mean-value estimate for
  `t ↦ t * log t`, and absorption of lower-order error terms into `U * log N`.
* `Papers.arxiv_2411_08364.isArgLift_exp_comp`,
  `Papers.arxiv_2411_08364.divisor_eq_prod_sub_pow`: continuous argument lifts for
  exponentials (complementing `Complex.IsArgLift.pow` and `Complex.isArgLift_prod_pow`), together
  with the divisor equality between an entire function and its finite-product zero polynomial on a
  strip neighborhood.
* `Papers.arxiv_2411_08364.GeneralDirichletSeries.exists_h_zero_ne_zero_upperHalfPlane`,
  `Papers.arxiv_2411_08364.GeneralDirichletSeries.exists_right_edge_F_bounds`,
  `Papers.arxiv_2411_08364.GeneralDirichletSeries.analyticOrderNatAt_F_le_h_zero`:
  non-identically-zero property of $h_N$ on the upper half-plane, uniform right-edge modulus and
  vertical argument bounds for $F_N$, and critical-line multiplicity reflection
  $\mathrm{ord}_\rho(F_N) \le \mathrm{ord}_\rho(h_N)$.

## Source correspondence

`main.tex` (`arXiv:2411.08364`, Section 6, `main.tex:760-861`):
auxiliary analytic and argument-lift machinery supporting Theorem `\label{Critical Zero}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_08364

open Complex Filter Metric Set Topology
open scoped Interval

/-! ### 1. Elementary Calculus, Crossing, and Argument-Lift Helpers -/

/-- For a continuous real function `θ` on `[a, b]` with finitely many odd-multiple-of-`π`
crossings in `(a, b)`, the number of crossings is at least `|θ b - θ a| / (2 * π) - 1`. -/
theorem abs_sub_div_two_pi_sub_one_le_ncard_odd_pi {θ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hθ : ContinuousOn θ (Icc a b))
    (hfin : {t ∈ Ioo a b | Complex.exp ((θ t : ℂ) * I) = -1}.Finite) :
    |θ b - θ a| / (2 * Real.pi) - 1 ≤
      (({t ∈ Ioo a b | Complex.exp ((θ t : ℂ) * I) = -1}).ncard : ℝ) := by
  let S := {t ∈ Ioo a b | Complex.exp ((θ t : ℂ) * I) = -1}
  by_cases hle1 : |θ b - θ a| / (2 * Real.pi) ≤ 1
  · exact (sub_nonpos.mpr hle1).trans (Nat.cast_nonneg _)
  push Not at hle1
  let L : ℝ := min (θ a) (θ b)
  let R : ℝ := max (θ a) (θ b)
  have hRL : R - L = |θ b - θ a| := by
    dsimp [L, R]; rw [max_sub_min_eq_abs, abs_sub_comm]
  let x : ℝ := (R - L) / (2 * Real.pi)
  have hx1 : 1 < x := by simpa [x, hRL] using hle1
  let m : ℕ := Nat.ceil x - 1
  have hceil_ge : 2 ≤ Nat.ceil x := by
    by_contra hlt
    have hle_one : Nat.ceil x ≤ 1 := by omega
    have hx_le : x ≤ 1 := (Nat.le_ceil x).trans (by exact_mod_cast hle_one)
    linarith
  have hm_cast : (m : ℝ) = (Nat.ceil x : ℝ) - 1 := by
    dsimp [m]; rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hm_ge : x - 1 ≤ (m : ℝ) := by
    rw [hm_cast]; linarith [Nat.le_ceil x]
  have hm_lt : (m : ℝ) < x := by
    rw [hm_cast]
    have hx_nonneg : 0 ≤ x := by linarith
    linarith [Nat.ceil_lt_add_one hx_nonneg]
  let k₀ : ℤ := Int.floor (L / (2 * Real.pi) - 1 / 2) + 1
  let y : ℕ → ℝ := fun j ↦ (2 * ((k₀ + j : ℤ) : ℝ) + 1) * Real.pi
  have h2pi_pos : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
  have hy_mem : ∀ j ∈ Finset.range m, y j ∈ Ioo L R := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hk₀_gt : L / (2 * Real.pi) - 1 / 2 < (k₀ : ℝ) := by
      dsimp [k₀]; push_cast; exact Int.lt_floor_add_one _
    have hk₀_le : (k₀ : ℝ) ≤ L / (2 * Real.pi) - 1 / 2 + 1 := by
      dsimp [k₀]; push_cast; linarith [Int.floor_le (L / (2 * Real.pi) - 1 / 2)]
    have hy_lo : L < y j := by
      dsimp [y]
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have h1 : L / (2 * Real.pi) < ((k₀ + j : ℤ) : ℝ) + 1 / 2 := by push_cast; linarith
      have h2 := mul_lt_mul_of_pos_right h1 h2pi_pos
      rw [div_mul_cancel₀ _ h2pi_pos.ne'] at h2
      linarith
    have hy_hi : y j < R := by
      dsimp [y]
      have hj_lt : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hj
      have h1 : ((k₀ + j : ℤ) : ℝ) + 1 / 2 ≤ L / (2 * Real.pi) + ((j : ℝ) + 1) := by
        push_cast; linarith
      have h2 := mul_le_mul_of_nonneg_right h1 h2pi_pos.le
      have h2' : ((k₀ + j : ℤ) : ℝ) * (2 * Real.pi) + 1 / 2 * (2 * Real.pi) ≤
          L + ((j : ℝ) + 1) * (2 * Real.pi) := by
        calc ((k₀ + j : ℤ) : ℝ) * (2 * Real.pi) + 1 / 2 * (2 * Real.pi)
            = (((k₀ + j : ℤ) : ℝ) + 1 / 2) * (2 * Real.pi) := by ring
          _ ≤ (L / (2 * Real.pi) + ((j : ℝ) + 1)) * (2 * Real.pi) := h2
          _ = L + ((j : ℝ) + 1) * (2 * Real.pi) := by field_simp [Real.pi_ne_zero]
      have hm_mul : (m : ℝ) * (2 * Real.pi) < R - L := by
        have := mul_lt_mul_of_pos_right hm_lt h2pi_pos
        simpa [x, div_mul_cancel₀ _ h2pi_pos.ne'] using this
      have h3 : L + ((j : ℝ) + 1) * (2 * Real.pi) ≤ L + (m : ℝ) * (2 * Real.pi) := by gcongr
      have hy_eq : (2 * ((k₀ + j : ℤ) : ℝ) + 1) * Real.pi =
          ((k₀ + j : ℤ) : ℝ) * (2 * Real.pi) + 1 / 2 * (2 * Real.pi) := by ring
      linarith
    exact ⟨hy_lo, hy_hi⟩
  have hy_exp : ∀ j, Complex.exp ((y j : ℂ) * I) = -1 := fun j ↦ by
    dsimp only [y]
    have harg : (((2 * ((k₀ + j : ℤ) : ℝ) + 1) * Real.pi : ℝ) : ℂ) * I =
        Real.pi * I + ((k₀ + j : ℤ) : ℂ) * (2 * Real.pi * I) := by push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_pi_mul_I]
  have hy_inj : Function.Injective y := fun i j hij ↦ by
    dsimp [y] at hij
    have h1 : 2 * ((k₀ + i : ℤ) : ℝ) + 1 = 2 * ((k₀ + j : ℤ) : ℝ) + 1 :=
      mul_right_cancel₀ Real.pi_ne_zero hij
    have h2 : (i : ℝ) = (j : ℝ) := by
      have h3 : ((k₀ + (i : ℤ) : ℤ) : ℝ) = ((k₀ + (j : ℤ) : ℤ) : ℝ) := by linarith
      push_cast at h3; linarith
    exact Nat.cast_injective h2
  have hcross : ∀ j ∈ Finset.range m, ∃ t ∈ S, θ t = y j := by
    intro j hj
    have hy := hy_mem j hj
    dsimp only [L, R] at hy
    have hy_mem_u : y j ∈ uIcc (θ a) (θ b) := by
      rw [← Set.Icc_min_max]; exact Ioo_subset_Icc_self hy
    obtain ⟨t, ht_in, ht_eq⟩ := intermediate_value_uIcc (by rwa [uIcc_of_le hab]) hy_mem_u
    rw [uIcc_of_le hab] at ht_in
    have hta : t ≠ a := fun h ↦ by
      have hya : θ a = y j := h ▸ ht_eq
      rcases le_total (θ a) (θ b) with hab' | hba'
      · rw [min_eq_left hab', max_eq_right hab'] at hy; linarith [hya, hy.1]
      · rw [min_eq_right hba', max_eq_left hba'] at hy; linarith [hya, hy.2]
    have htb : t ≠ b := fun h ↦ by
      have hyb : θ b = y j := h ▸ ht_eq
      rcases le_total (θ a) (θ b) with hab' | hba'
      · rw [min_eq_left hab', max_eq_right hab'] at hy; linarith [hyb, hy.2]
      · rw [min_eq_right hba', max_eq_left hba'] at hy; linarith [hyb, hy.1]
    refine ⟨t, ⟨⟨lt_of_le_of_ne ht_in.1 hta.symm, lt_of_le_of_ne ht_in.2 htb⟩, ?_⟩, ht_eq⟩
    show Complex.exp ((θ t : ℂ) * I) = -1
    rw [ht_eq, hy_exp j]
  choose t_fn htS htθ using hcross
  let T_set : Finset ℝ := (Finset.range m).attach.image fun j ↦ t_fn j.1 j.2
  have hT_sub : (T_set : Set ℝ) ⊆ S := by
    rintro t ht
    rw [Finset.mem_coe, Finset.mem_image] at ht
    obtain ⟨⟨j, hj⟩, -, rfl⟩ := ht
    exact htS j hj
  have hT_card : T_set.card = m := by
    rw [Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have h1 : θ (t_fn i hi) = θ (t_fn j hj) := congrArg θ hij
    rw [htθ i hi, htθ j hj] at h1
    exact Subtype.ext (hy_inj h1)
  have hncard : m ≤ S.ncard := by
    rw [← hT_card, ← Set.ncard_coe_finset T_set]
    exact Set.ncard_le_ncard hT_sub hfin
  calc |θ b - θ a| / (2 * Real.pi) - 1 = x - 1 := by simp [x, hRL]
    _ ≤ (m : ℝ) := hm_ge
    _ ≤ (S.ncard : ℝ) := by exact_mod_cast hncard

/-- Given an upper bound `ub > 0` and a finite set of positive reals `S`, there exists `δ > 0`
strictly smaller than `ub` and all elements of `S`. -/
theorem exists_pos_lt_and_lt_finset {ub : ℝ} (hub : 0 < ub) (S : Finset ℝ)
    (hS : ∀ x ∈ S, 0 < x) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ub ∧ ∀ x ∈ S, δ < x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨ub / 2, half_pos hub, half_lt_self hub, fun _ hx ↦ by simp at hx⟩
  | @insert a S _ ih =>
    obtain ⟨δ, hδ_pos, hδ_ub, hδ_S⟩ := ih fun x hx ↦ hS x (Finset.mem_insert_of_mem hx)
    have ha_pos : 0 < a := hS a (Finset.mem_insert_self a S)
    refine ⟨min δ (a / 2), lt_min hδ_pos (half_pos ha_pos),
      lt_of_le_of_lt (min_le_left _ _) hδ_ub, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self ha_pos)
    · exact lt_of_le_of_lt (min_le_left _ _) (hδ_S x hxS)

/-- Mean-value upper bound for `v * log v - u * log u` when `4 ≤ u < v ≤ M`. -/
theorem mul_log_sub_mul_log_le_of_sub_le {u v M : ℝ}
    (hu : 4 ≤ u) (huv : u < v) (hvM : v ≤ M) :
    v * Real.log v - u * Real.log u ≤ (Real.log M + 1) * (v - u) := by
  let f : ℝ → ℝ := fun t ↦ t * Real.log t
  have hcont : ContinuousOn f (Icc u v) :=
    continuousOn_id.mul
      (Real.continuousOn_log.mono fun t ht ↦ (by linarith [ht.1] : (0 : ℝ) < t).ne')
  have hderiv : ∀ t ∈ Ioo u v, HasDerivAt f (Real.log t + 1) t := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith [ht.1]
    refine ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht_pos.ne')).congr_deriv ?_
    simp [mul_inv_cancel₀ ht_pos.ne']
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ huv hcont hderiv
  have hc_pos : 0 < c := by linarith [hc.1]
  have hlogc_le : Real.log c ≤ Real.log M := Real.log_le_log hc_pos (hc.2.le.trans hvM)
  have hslope_eq : v * Real.log v - u * Real.log u = (Real.log c + 1) * (v - u) := by
    change f v - f u = (Real.log c + 1) * (v - u)
    rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr huv.ne')]
  rw [hslope_eq]
  exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr huv.le)

/-- For `N ≥ 2` and `U ≥ 4`, linear combinations of `U * log N`, `log N`, `U`, and `1` with
nonnegative coefficients `b`, `c`, `d` are absorbed into a constant multiple of `U * log N`. -/
theorem absorb_into_U_log_N {N : ℕ} (hN : 2 ≤ N) {U : ℝ} (hU : 4 ≤ U)
    {a b c d : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a * (U * Real.log (N : ℝ)) + b * Real.log (N : ℝ) + c * U + d ≤
      (a + b / 4 + c / Real.log 2 + d / (4 * Real.log 2)) * (U * Real.log (N : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN_ge : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hN)
  have hlogN_pos : 0 < Real.log (N : ℝ) := hlog2_pos.trans_le hlogN_ge
  have hb_le : b * Real.log (N : ℝ) ≤ (b / 4) * (U * Real.log (N : ℝ)) := by
    have : b ≤ (b / 4) * U := by nlinarith
    calc b * Real.log (N : ℝ) ≤ (b / 4) * U * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_right this hlogN_pos.le
      _ = (b / 4) * (U * Real.log (N : ℝ)) := by ring
  have hc_le : c * U ≤ (c / Real.log 2) * (U * Real.log (N : ℝ)) := by
    have : c ≤ (c / Real.log 2) * Real.log (N : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      exact mul_le_mul_of_nonneg_left hlogN_ge hc
    calc c * U ≤ (c / Real.log 2) * Real.log (N : ℝ) * U :=
          mul_le_mul_of_nonneg_right this (by linarith)
      _ = (c / Real.log 2) * (U * Real.log (N : ℝ)) := by ring
  have hd_le : d ≤ (d / (4 * Real.log 2)) * (U * Real.log (N : ℝ)) := by
    have h4log2 : 0 < 4 * Real.log 2 := by positivity
    have h4mul : 4 * Real.log 2 ≤ U * Real.log (N : ℝ) := by gcongr
    have : d = (d / (4 * Real.log 2)) * (4 * Real.log 2) := by field_simp [h4log2.ne']
    calc d = (d / (4 * Real.log 2)) * (4 * Real.log 2) := this
      _ ≤ (d / (4 * Real.log 2)) * (U * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left h4mul (div_nonneg hd h4log2.le)
  linarith [le_refl (a * (U * Real.log (N : ℝ)))]

/-- Composing `Complex.exp` with a continuous curve `t ↦ L (γ t)` yields `t ↦ (L (γ t)).im` as a
continuous argument lift. -/
theorem isArgLift_exp_comp {L : ℂ → ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (hL : ContinuousOn (fun t ↦ L (γ t)) (Icc a b)) :
    Complex.IsArgLift (fun t ↦ Complex.exp (L (γ t))) a b (fun t ↦ (L (γ t)).im) := by
  refine ⟨Complex.continuous_im.comp_continuousOn hL, fun t _ ↦ ?_⟩
  dsimp only
  rw [Complex.norm_exp, Complex.ofReal_exp]
  conv_lhs => rw [← Complex.re_add_im (L (γ t)), Complex.exp_add]

/-- An entire function `f` and the polynomial product over its zeros in `V'` have identical
meromorphic divisors on `V'`. -/
theorem divisor_eq_prod_sub_pow {f : ℂ → ℂ} {V' : Set ℂ} {S : Finset ℂ}
    (hf : AnalyticOnNhd ℂ f Set.univ)
    (hS : ∀ ρ ∈ V', f ρ = 0 ↔ ρ ∈ S) :
    MeromorphicOn.divisor f V' =
      MeromorphicOn.divisor (fun w ↦ ∏ ρ ∈ S, (w - ρ) ^ analyticOrderNatAt f ρ) V' := by
  classical
  let Q : ℂ → ℂ := fun w ↦ ∏ ρ ∈ S, (w - ρ) ^ analyticOrderNatAt f ρ
  have hQ_an : AnalyticOnNhd ℂ Q Set.univ :=
    Finset.analyticOnNhd_fun_prod S fun ρ _ ↦ (analyticOnNhd_id.sub analyticOnNhd_const).pow _
  have hprod_ord : ∀ (T : Finset ℂ) (s : ℂ),
      analyticOrderNatAt (fun w ↦ ∏ ρ ∈ T, (w - ρ) ^ analyticOrderNatAt f ρ) s =
        ∑ ρ ∈ T, analyticOrderNatAt (fun w ↦ (w - ρ) ^ analyticOrderNatAt f ρ) s := by
    intro T s
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      rw [analyticOrderNatAt,
        (analyticAt_const : AnalyticAt ℂ (fun _ ↦ (1 : ℂ)) s).analyticOrderAt_eq_zero.mpr
          one_ne_zero,
        ENat.toNat_zero]
    | @insert ρ₀ S' hρ₀ ih =>
      have hprod_eq : (fun w ↦ ∏ ρ ∈ insert ρ₀ S', (w - ρ) ^ analyticOrderNatAt f ρ) =
          (fun w ↦ (w - ρ₀) ^ analyticOrderNatAt f ρ₀) *
            (fun w ↦ ∏ ρ ∈ S', (w - ρ) ^ analyticOrderNatAt f ρ) := by
        ext w; exact Finset.prod_insert hρ₀
      rw [hprod_eq, Finset.sum_insert hρ₀, ← ih]
      have h1 : AnalyticAt ℂ (fun w ↦ (w - ρ₀) ^ analyticOrderNatAt f ρ₀) s :=
        (analyticAt_id.sub analyticAt_const).pow _
      have h2 : AnalyticAt ℂ (fun w ↦ ∏ ρ ∈ S', (w - ρ) ^ analyticOrderNatAt f ρ) s :=
        Finset.analyticOnNhd_fun_prod S' (fun ρ _ ↦
          (analyticOnNhd_id.sub analyticOnNhd_const).pow _) s (mem_univ _)
      have hm1 : analyticOrderAt (fun w ↦ (w - ρ₀) ^ analyticOrderNatAt f ρ₀) s ≠ ⊤ := by
        have hlin : AnalyticAt ℂ (· - ρ₀) s := analyticAt_id.sub analyticAt_const
        have hfun : (fun w : ℂ ↦ (w - ρ₀) ^ analyticOrderNatAt f ρ₀) =
            (· - ρ₀) ^ analyticOrderNatAt f ρ₀ := rfl
        rw [hfun, analyticOrderAt_pow hlin, nsmul_eq_mul]
        rcases eq_or_ne s ρ₀ with rfl | hsne
        · rw [analyticOrderAt_id_sub_const_self, mul_one]; exact ENat.natCast_ne_top _
        · rw [analyticOrderAt_id_sub_const_of_ne hsne, mul_zero]; exact WithTop.zero_ne_top
      have hm2 : analyticOrderAt (fun w ↦ ∏ ρ ∈ S', (w - ρ) ^ analyticOrderNatAt f ρ) s ≠ ⊤ := by
        let R' : ℝ := 1 + ∑ ρ ∈ S', ‖ρ‖
        refine AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected
          (Finset.analyticOnNhd_fun_prod S' fun ρ _ ↦
            (analyticOnNhd_id.sub analyticOnNhd_const).pow _)
          isPreconnected_univ (mem_univ (R' : ℂ)) (mem_univ s) ?_
        have hR'_an : AnalyticAt ℂ (fun w ↦ ∏ ρ ∈ S', (w - ρ) ^ analyticOrderNatAt f ρ) (R' : ℂ) :=
          Finset.analyticOnNhd_fun_prod S' (fun ρ _ ↦
            (analyticOnNhd_id.sub analyticOnNhd_const).pow _) (R' : ℂ) (mem_univ _)
        rw [hR'_an.analyticOrderAt_eq_zero.mpr]
        · simp
        · rw [Finset.prod_ne_zero_iff]
          intro ρ hρ
          refine pow_ne_zero _ (sub_ne_zero.mpr (fun heq : (R' : ℂ) = ρ ↦ ?_))
          have hn : ‖(R' : ℂ)‖ = ‖ρ‖ := congrArg norm heq
          have hle : ‖ρ‖ ≤ ∑ σ ∈ S', ‖σ‖ :=
            Finset.single_le_sum (f := fun σ : ℂ ↦ ‖σ‖) (fun _ _ ↦ norm_nonneg _) hρ
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hn
          linarith
      exact analyticOrderNatAt_mul h1 h2 hm1 hm2
  ext s
  by_cases hs : s ∈ V'
  · rw [(hf.mono (subset_univ V')).meromorphicOn.divisor_eq_analyticOrderNatAt
        (hf s (mem_univ _)) hs,
      (hQ_an.mono (subset_univ V')).meromorphicOn.divisor_eq_analyticOrderNatAt
        (hQ_an s (mem_univ _)) hs]
    congr 1
    have hterm : ∀ ρ ∈ S, analyticOrderNatAt (fun w ↦ (w - ρ) ^ analyticOrderNatAt f ρ) s =
        if s = ρ then analyticOrderNatAt f ρ else 0 := by
      intro ρ _
      have hlin : AnalyticAt ℂ (· - ρ) s := analyticAt_id.sub analyticAt_const
      have hfun : (fun w : ℂ ↦ (w - ρ) ^ analyticOrderNatAt f ρ) =
          (· - ρ) ^ analyticOrderNatAt f ρ := rfl
      rw [hfun, analyticOrderNatAt_pow hlin, smul_eq_mul]
      split_ifs with heq
      · subst heq
        simp [analyticOrderNatAt, analyticOrderAt_id_sub_const_self]
      · simp [analyticOrderNatAt, analyticOrderAt_id_sub_const_of_ne heq]
    rw [hprod_ord S s, Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
    split_ifs with hsS
    · rfl
    · have hfs_ne : f s ≠ 0 := mt (hS s hs).mp hsS
      rw [analyticOrderNatAt, (hf s (mem_univ _)).analyticOrderAt_eq_zero.mpr hfs_ne,
        ENat.toNat_zero]
  · simp [hs]

namespace GeneralDirichletSeries

/-! ### 2. Non-Vanishing, Uniform Right Edge, and Critical-Line Order Reflection -/

private lemma mul_rpow_neg_lt_of_le {C b ε x : ℝ} (hC : 0 < C) (hb : 1 < b) (hε : 0 < ε)
    (hx : (Real.log (C / ε) + 1) / Real.log b ≤ x) :
    C * b ^ (-x) < ε := by
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hlogb_pos : 0 < Real.log b := Real.log_pos hb
  have h1 : Real.log (C / ε) + 1 ≤ x * Real.log b := (div_le_iff₀ hlogb_pos).mp hx
  have hlog_eq : Real.log (ε / C) = -Real.log (C / ε) := by
    rw [Real.log_div hε.ne' hC.ne', Real.log_div hC.ne' hε.ne']; ring
  have h3 : Real.log b * (-x) < Real.log (ε / C) := by
    rw [hlog_eq]
    linarith
  have hexp : b ^ (-x) < ε / C := by
    rw [Real.rpow_def_of_pos hb_pos, ← Real.exp_log (div_pos hε hC)]
    exact Real.exp_lt_exp.mpr h3
  calc C * b ^ (-x) < C * (ε / C) := mul_lt_mul_of_pos_left hexp hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- For any `N ≥ 2`, `d.h N 0` does not vanish identically on the open upper half-plane. -/
theorem exists_h_zero_ne_zero_upperHalfPlane (d : GeneralDirichletSeries)
    {N : ℕ} (hN : 2 ≤ N) :
    ∃ s₀ : ℂ, 0 < s₀.im ∧ d.h N 0 s₀ ≠ 0 := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨C_F, μ, ν, hC_F, _, _, hF⟩ := d.exists_norm_F_rpow_bound
  obtain ⟨t₀, ht₀, hdecay⟩ := d.exists_t0_for_G_decay
  let γ : ℝ := max 1 ((|μ| + 1) / (2 * d.A))
  have hγ : 0 < γ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hμγ : μ < 2 * d.A * γ := by
    have h1 : (|μ| + 1) / (2 * d.A) ≤ γ := le_max_right _ _
    rw [div_le_iff₀ (by positivity [d.A_pos])] at h1
    linarith [le_abs_self μ]
  by_cases ha : d.a 1 = 0
  · set δ₂ : ℝ := ‖d.a 2‖
    have hδ₂ : 0 < δ₂ := norm_pos_iff.mpr d.a_two_ne_zero
    obtain ⟨σ_F, C₂, hC₂, hF₂⟩ := d.exists_norm_F_sub_a_one_mul_lam_two_sub_a_two_le
    have hlam2_pos : 0 < d.lam 2 := d.lam_pos (by norm_num)
    have hratio : 1 < d.lam 3 / d.lam 2 := (one_lt_div hlam2_pos).mpr d.lam_two_lt_lam_three
    let σ_F' : ℝ := max 1 (max σ_F ((Real.log (C₂ / (δ₂ / 4)) + 1) /
      Real.log (d.lam 3 / d.lam 2)))
    obtain ⟨σ_G, _, hG⟩ := hdecay (δ₂ / (4 * C_F)) μ ν (d.lam 2) γ
      (by positivity) hlam2_pos hγ hμγ
    let σ : ℝ := max σ_F' (σ_G * (N : ℝ) ^ γ)
    let s₀ : ℂ := (σ : ℂ) + (t₀ : ℂ) * I
    refine ⟨s₀, by simp [s₀, ht₀], ?_⟩
    have hs_re : σ_F' ≤ s₀.re := by simp [s₀, σ]
    have hs_pos : 0 < s₀.re := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hs_re)
    have hs_σF : σ_F ≤ s₀.re :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hs_re
    have hs_σG : σ_G * (N : ℝ) ^ γ ≤ s₀.re := by simp [s₀, σ]
    have hs_im : t₀ ≤ |s₀.im| := by simp [s₀, abs_of_pos ht₀]
    have hterm1 : ‖(d.F N s₀ - d.a 1) * (d.lam 2 : ℂ) ^ s₀ - d.a 2‖ < δ₂ / 4 :=
      (hF₂ N hN s₀ hs_σF).trans_lt (mul_rpow_neg_lt_of_le hC₂ hratio (by positivity)
        (((le_max_right _ _).trans (le_max_right _ _)).trans hs_re))
    have hterm2 : ‖d.G s₀ * d.F N ((d.δ : ℂ) - s₀) * (d.lam 2 : ℂ) ^ s₀‖ < δ₂ / 4 := by
      have hG_bd := hG N hN1 s₀ hs_σG hs_im
      have hF_bd := (hF N hN1 s₀).2
      rw [abs_of_pos hs_pos] at hF_bd
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hlam2_pos s₀]
      calc ‖d.G s₀‖ * ‖d.F N ((d.δ : ℂ) - s₀)‖ * (d.lam 2) ^ s₀.re
          ≤ ‖d.G s₀‖ * (C_F * (N : ℝ) ^ (μ * s₀.re + ν)) * (d.lam 2) ^ s₀.re := by gcongr
        _ = C_F * (‖d.G s₀‖ * (N : ℝ) ^ (μ * s₀.re + ν) * (d.lam 2) ^ s₀.re) := by ring
        _ < C_F * (δ₂ / (4 * C_F)) := mul_lt_mul_of_pos_left hG_bd hC_F
        _ = δ₂ / 4 := by field_simp [hC_F.ne']
    have heq : d.h N 0 s₀ * (d.lam 2 : ℂ) ^ s₀ - d.a 2 =
        ((d.F N s₀ - d.a 1) * (d.lam 2 : ℂ) ^ s₀ - d.a 2) +
          d.G s₀ * d.F N ((d.δ : ℂ) - s₀) * (d.lam 2 : ℂ) ^ s₀ := by
      rw [d.h_def, d.zetaApprox_def, ha]; ring
    have hdiff_lt : ‖d.h N 0 s₀ * (d.lam 2 : ℂ) ^ s₀ - d.a 2‖ < δ₂ / 2 := by
      rw [heq]
      calc ‖((d.F N s₀ - d.a 1) * (d.lam 2 : ℂ) ^ s₀ - d.a 2) +
            d.G s₀ * d.F N ((d.δ : ℂ) - s₀) * (d.lam 2 : ℂ) ^ s₀‖
          ≤ ‖(d.F N s₀ - d.a 1) * (d.lam 2 : ℂ) ^ s₀ - d.a 2‖ +
            ‖d.G s₀ * d.F N ((d.δ : ℂ) - s₀) * (d.lam 2 : ℂ) ^ s₀‖ := norm_add_le _ _
        _ < δ₂ / 4 + δ₂ / 4 := add_lt_add hterm1 hterm2
        _ = δ₂ / 2 := by ring
    intro h0
    rw [h0, zero_mul, zero_sub, norm_neg] at hdiff_lt
    linarith
  · set δ₁ : ℝ := ‖d.a 1‖
    have hδ₁ : 0 < δ₁ := norm_pos_iff.mpr ha
    obtain ⟨σ_F, C₁, hC₁, hF₁⟩ := d.exists_norm_F_sub_a_one_le
    let σ_F' : ℝ := max 1 (max σ_F ((Real.log (C₁ / (δ₁ / 4)) + 1) / Real.log (d.lam 2)))
    obtain ⟨σ_G, _, hG⟩ := hdecay (δ₁ / (4 * C_F)) μ ν 1 γ (by positivity) zero_lt_one hγ hμγ
    let σ : ℝ := max σ_F' (σ_G * (N : ℝ) ^ γ)
    let s₀ : ℂ := (σ : ℂ) + (t₀ : ℂ) * I
    refine ⟨s₀, by simp [s₀, ht₀], ?_⟩
    have hs_re : σ_F' ≤ s₀.re := by simp [s₀, σ]
    have hs_pos : 0 < s₀.re := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hs_re)
    have hs_σF : σ_F ≤ s₀.re :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hs_re
    have hs_σG : σ_G * (N : ℝ) ^ γ ≤ s₀.re := by simp [s₀, σ]
    have hs_im : t₀ ≤ |s₀.im| := by simp [s₀, abs_of_pos ht₀]
    have hterm1 : ‖d.F N s₀ - d.a 1‖ < δ₁ / 4 :=
      (hF₁ N hN1 s₀ hs_σF).trans_lt (mul_rpow_neg_lt_of_le hC₁ d.one_lt_lam_two (by positivity)
        (((le_max_right _ _).trans (le_max_right _ _)).trans hs_re))
    have hterm2 : ‖d.G s₀ * d.F N ((d.δ : ℂ) - s₀)‖ < δ₁ / 4 := by
      have hG_bd := hG N hN1 s₀ hs_σG hs_im
      rw [Real.one_rpow, mul_one] at hG_bd
      have hF_bd := (hF N hN1 s₀).2
      rw [abs_of_pos hs_pos] at hF_bd
      rw [norm_mul]
      calc ‖d.G s₀‖ * ‖d.F N ((d.δ : ℂ) - s₀)‖
          ≤ ‖d.G s₀‖ * (C_F * (N : ℝ) ^ (μ * s₀.re + ν)) := by gcongr
        _ = C_F * (‖d.G s₀‖ * (N : ℝ) ^ (μ * s₀.re + ν)) := by ring
        _ < C_F * (δ₁ / (4 * C_F)) := mul_lt_mul_of_pos_left hG_bd hC_F
        _ = δ₁ / 4 := by field_simp [hC_F.ne']
    have heq : d.h N 0 s₀ - d.a 1 = (d.F N s₀ - d.a 1) + d.G s₀ * d.F N ((d.δ : ℂ) - s₀) := by
      rw [d.h_def, d.zetaApprox_def]; ring
    have hdiff_lt : ‖d.h N 0 s₀ - d.a 1‖ < δ₁ / 2 := by
      rw [heq]
      calc ‖(d.F N s₀ - d.a 1) + d.G s₀ * d.F N ((d.δ : ℂ) - s₀)‖
          ≤ ‖d.F N s₀ - d.a 1‖ + ‖d.G s₀ * d.F N ((d.δ : ℂ) - s₀)‖ := norm_add_le _ _
        _ < δ₁ / 4 + δ₁ / 4 := add_lt_add hterm1 hterm2
        _ = δ₁ / 2 := by ring
    intro h0
    rw [h0, zero_sub, norm_neg] at hdiff_lt
    linarith

/-- Uniform right-edge non-vanishing, modulus lower bound, and vertical argument variation bound
for `d.F N` on `Re(s) = σ₀` for all `N ≥ 2`. -/
theorem exists_right_edge_F_bounds (d : GeneralDirichletSeries) :
    ∃ σ₀ c₀ : ℝ, |d.δ| / 2 + 2 ≤ σ₀ ∧ 2 ≤ σ₀ ∧ 0 < c₀ ∧
      (∀ {N : ℕ}, 2 ≤ N → ∀ s : ℂ, σ₀ ≤ s.re → d.F N s ≠ 0) ∧
      (∀ {N : ℕ}, 2 ≤ N → ∀ t : ℝ, c₀ ≤ ‖d.F N ((σ₀ : ℂ) + (t : ℂ) * I)‖) ∧
      (∀ {N : ℕ}, 2 ≤ N → ∀ {T₁ T₂ : ℝ}, T₁ ≤ T₂ → ∀ {θ : ℝ → ℝ},
        Complex.IsArgLift (fun t ↦ d.F N ((σ₀ : ℂ) + (t : ℂ) * I)) T₁ T₂ θ →
        |θ T₂ - θ T₁| ≤ Real.log (d.lam 2) * (T₂ - T₁) + Real.pi) := by
  let σ_base : ℝ := max (|d.δ| / 2 + 2) 2
  by_cases ha : d.a 1 = 0
  · obtain ⟨σ_F, C₂, hC₂, hF₂⟩ := d.exists_norm_F_sub_a_one_mul_lam_two_sub_a_two_le
    have hlam2_pos : 0 < d.lam 2 := d.lam_pos (by norm_num)
    have hratio : 1 < d.lam 3 / d.lam 2 := (one_lt_div hlam2_pos).mpr d.lam_two_lt_lam_three
    let δ₂ : ℝ := ‖d.a 2‖
    have hδ₂ : 0 < δ₂ := norm_pos_iff.mpr d.a_two_ne_zero
    let σ₀ : ℝ := max σ_base (max σ_F ((Real.log (C₂ / (δ₂ / 2)) + 1) /
      Real.log (d.lam 3 / d.lam 2)))
    let c₀ : ℝ := (δ₂ / 2) * (d.lam 2) ^ (-σ₀)
    have hc₀ : 0 < c₀ := mul_pos (half_pos hδ₂) (Real.rpow_pos_of_pos hlam2_pos _)
    have hball : ∀ {N : ℕ}, 2 ≤ N → ∀ s : ℂ, σ₀ ≤ s.re →
        d.F N s * (d.lam 2 : ℂ) ^ s ∈ Metric.ball (d.a 2) (δ₂ / 2) := by
      intro N hN s hs
      have hs_σF : σ_F ≤ s.re := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
      have hs_tail : (Real.log (C₂ / (δ₂ / 2)) + 1) / Real.log (d.lam 3 / d.lam 2) ≤ s.re :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hs
      have h1 := hF₂ N hN s hs_σF
      rw [ha, sub_zero] at h1
      have h2 := mul_rpow_neg_lt_of_le hC₂ hratio (half_pos hδ₂) hs_tail
      rw [Metric.mem_ball, Complex.dist_eq]
      exact h1.trans_lt h2
    refine ⟨σ₀, c₀, (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), hc₀, ?_, ?_, ?_⟩
    · intro N hN s hs h0
      have hb := hball hN s hs
      rw [h0, zero_mul, Metric.mem_ball, Complex.dist_eq, zero_sub, norm_neg] at hb
      linarith
    · intro N hN t
      have hs_re : ((σ₀ : ℂ) + (t : ℂ) * I).re = σ₀ := by simp
      have hb := hball hN ((σ₀ : ℂ) + (t : ℂ) * I) hs_re.ge
      rw [Metric.mem_ball, Complex.dist_eq] at hb
      have hnorm_tri : δ₂ / 2 ≤ ‖d.F N ((σ₀ : ℂ) + (t : ℂ) * I) *
          (d.lam 2 : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I)‖ := by
        have htri := norm_add_le
          (d.a 2 - d.F N ((σ₀ : ℂ) + (t : ℂ) * I) * (d.lam 2 : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I))
          (d.F N ((σ₀ : ℂ) + (t : ℂ) * I) * (d.lam 2 : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I))
        rw [sub_add_cancel, norm_sub_rev] at htri
        dsimp only [δ₂] at hb ⊢
        linarith
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hlam2_pos, hs_re] at hnorm_tri
      have hrpow_pos : 0 < (d.lam 2) ^ σ₀ := Real.rpow_pos_of_pos hlam2_pos _
      calc c₀ = (δ₂ / 2) * (d.lam 2) ^ (-σ₀) := rfl
        _ = (δ₂ / 2) / (d.lam 2) ^ σ₀ := by rw [Real.rpow_neg hlam2_pos.le, ← div_eq_mul_inv]
        _ ≤ ‖d.F N ((σ₀ : ℂ) + (t : ℂ) * I)‖ := (div_le_iff₀ hrpow_pos).mpr hnorm_tri
    · intro N hN T₁ T₂ hT θ hθ
      have hlam_ne : (d.lam 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam2_pos.ne'
      have hpow_lift : Complex.IsArgLift
          (fun t : ℝ ↦ (d.lam 2 : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I)) T₁ T₂
          (fun t ↦ t * Real.log (d.lam 2)) := by
        refine ⟨(continuous_id.mul continuous_const).continuousOn, fun t _ ↦ ?_⟩
        dsimp only
        have hnorm : ‖(d.lam 2 : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I)‖ = (d.lam 2) ^ σ₀ := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hlam2_pos]; simp
        rw [hnorm, Complex.cpow_def_of_ne_zero hlam_ne, ← Complex.ofReal_log hlam2_pos.le,
          Real.rpow_def_of_pos hlam2_pos σ₀, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; push_cast; ring
      have hprod_lift := hθ.mul hpow_lift
      have hcont : ContinuousOn (fun t : ℝ ↦
          d.F N ((σ₀ : ℂ) + (t : ℂ) * I) * (d.lam 2 : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I))
          (Icc T₁ T₂) := by
        have hF_cont : ContinuousOn (fun t : ℝ ↦ d.F N ((σ₀ : ℂ) + (t : ℂ) * I)) (Icc T₁ T₂) :=
          (d.analyticOnNhd_F N).continuousOn.comp
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
            (fun _ _ ↦ Set.mem_univ _)
        have hpow_cont : ContinuousOn
            (fun t : ℝ ↦ (d.lam 2 : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I)) (Icc T₁ T₂) := by
          refine Continuous.continuousOn ?_
          have harg : Continuous (fun t : ℝ ↦ (σ₀ : ℂ) + (t : ℂ) * I) :=
            continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
          exact Continuous.const_cpow harg (Or.inl hlam_ne)
        exact hF_cont.mul hpow_cont
      have hlt := Complex.abs_sub_argLift_lt_pi_of_mem_ball hT hcont hprod_lift (half_pos hδ₂)
        (by dsimp [δ₂]; linarith) fun t _ ↦ hball hN ((σ₀ : ℂ) + (t : ℂ) * I) (by simp)
      have hsub : |(θ T₂ - θ T₁) + Real.log (d.lam 2) * (T₂ - T₁)| < Real.pi := by
        simpa [show (θ T₂ + T₂ * Real.log (d.lam 2)) - (θ T₁ + T₁ * Real.log (d.lam 2)) =
          (θ T₂ - θ T₁) + Real.log (d.lam 2) * (T₂ - T₁) by ring] using hlt
      have hlog_nn : 0 ≤ Real.log (d.lam 2) := d.log_lam_two_pos.le
      have hmul_nn : 0 ≤ Real.log (d.lam 2) * (T₂ - T₁) := mul_nonneg hlog_nn (sub_nonneg.mpr hT)
      have h1 := (abs_lt.mp hsub).1
      have h2 := (abs_lt.mp hsub).2
      rw [abs_le]
      constructor <;> linarith
  · obtain ⟨σ_F, C₁, hC₁, hF₁⟩ := d.exists_norm_F_sub_a_one_le
    let δ₁ : ℝ := ‖d.a 1‖
    have hδ₁ : 0 < δ₁ := norm_pos_iff.mpr ha
    let σ₀ : ℝ := max σ_base (max σ_F ((Real.log (C₁ / (δ₁ / 2)) + 1) / Real.log (d.lam 2)))
    let c₀ : ℝ := δ₁ / 2
    have hball : ∀ {N : ℕ}, 2 ≤ N → ∀ s : ℂ, σ₀ ≤ s.re →
        d.F N s ∈ Metric.ball (d.a 1) (δ₁ / 2) := by
      intro N hN s hs
      have hs_σF : σ_F ≤ s.re := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
      have hs_tail : (Real.log (C₁ / (δ₁ / 2)) + 1) / Real.log (d.lam 2) ≤ s.re :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hs
      have h1 := hF₁ N (by omega) s hs_σF
      have h2 := mul_rpow_neg_lt_of_le hC₁ d.one_lt_lam_two (half_pos hδ₁) hs_tail
      rw [Metric.mem_ball, Complex.dist_eq]
      exact h1.trans_lt h2
    refine ⟨σ₀, c₀, (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), half_pos hδ₁, ?_, ?_, ?_⟩
    · intro N hN s hs h0
      have hb := hball hN s hs
      rw [h0, Metric.mem_ball, Complex.dist_eq, zero_sub, norm_neg] at hb
      linarith
    · intro N hN t
      have hb := hball hN ((σ₀ : ℂ) + (t : ℂ) * I) (by simp)
      rw [Metric.mem_ball, Complex.dist_eq] at hb
      have htri := norm_add_le
        (d.a 1 - d.F N ((σ₀ : ℂ) + (t : ℂ) * I)) (d.F N ((σ₀ : ℂ) + (t : ℂ) * I))
      rw [sub_add_cancel, norm_sub_rev] at htri
      dsimp only [c₀, δ₁] at hb ⊢
      linarith
    · intro N hN T₁ T₂ hT θ hθ
      have hF_cont : ContinuousOn (fun t : ℝ ↦ d.F N ((σ₀ : ℂ) + (t : ℂ) * I)) (Icc T₁ T₂) :=
        (d.analyticOnNhd_F N).continuousOn.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
          (fun _ _ ↦ Set.mem_univ _)
      have hlt := Complex.abs_sub_argLift_lt_pi_of_mem_ball hT hF_cont hθ (half_pos hδ₁)
        (by dsimp [δ₁]; linarith) fun t _ ↦ hball hN ((σ₀ : ℂ) + (t : ℂ) * I) (by simp)
      have hmul_nn : 0 ≤ Real.log (d.lam 2) * (T₂ - T₁) :=
        mul_nonneg d.log_lam_two_pos.le (sub_nonneg.mpr hT)
      linarith [hlt.le]

/-- For real coefficients, the analytic order of `d.F N` at any point `ρ` on the critical line in
the upper half-plane is at most the analytic order of `d.h N 0` at `ρ`. -/
theorem analyticOrderNatAt_F_le_h_zero (d : GeneralDirichletSeries)
    (hreal : d.IsRealCoeff) {N : ℕ} (hN : 2 ≤ N)
    {ρ : ℂ} (hρ_re : ρ.re = d.δ / 2) (hρ_im : 0 < ρ.im) :
    analyticOrderNatAt (d.F N) ρ ≤ analyticOrderNatAt (d.h N 0) ρ := by
  have hF_an : AnalyticAt ℂ (d.F N) ρ := d.analyticOnNhd_F N ρ (Set.mem_univ _)
  obtain ⟨σ₀, _, _, _, _, hF_nz_right, _, _⟩ := d.exists_right_edge_F_bounds
  have hF_ne_zero : d.F N (σ₀ : ℂ) ≠ 0 := hF_nz_right hN (σ₀ : ℂ) (by simp)
  have hF_top : analyticOrderAt (d.F N) ρ ≠ ⊤ :=
    (d.analyticOnNhd_F N).analyticOrderAt_ne_top_of_isPreconnected
      isPreconnected_univ (Set.mem_univ (σ₀ : ℂ)) (Set.mem_univ ρ)
      (by
        rw [(d.analyticOnNhd_F N _ (Set.mem_univ _)).analyticOrderAt_eq_zero.mpr hF_ne_zero]
        simp)
  let m : ℕ := analyticOrderNatAt (d.F N) ρ
  have hF_ord : analyticOrderAt (d.F N) ρ = (m : ℕ∞) := (Nat.cast_analyticOrderNatAt hF_top).symm
  have hF_theta : d.F N =Θ[𝓝 ρ] fun u ↦ (u - ρ) ^ m :=
    hF_an.analyticOrderAt_eq_natCast_iff_isTheta.mp hF_ord
  have hF_bigO : d.F N =O[𝓝 ρ] fun u ↦ (u - ρ) ^ m := hF_theta.isBigO
  let φ : ℂ → ℂ := fun w ↦ (d.δ : ℂ) - starRingEnd ℂ w
  have hφ_eq : φ ρ = ρ := by
    apply Complex.ext
    · simp only [φ, sub_re, ofReal_re, Complex.conj_re]; linarith [hρ_re]
    · simp only [φ, sub_im, ofReal_im, Complex.conj_im, zero_sub, neg_neg]
  have hφ_cont : Continuous φ := continuous_const.sub Complex.continuous_conj
  have hφ_tendsto : Tendsto φ (𝓝 ρ) (𝓝 ρ) := by
    simpa only [hφ_eq] using (hφ_cont.continuousAt (x := ρ)).tendsto
  let g : ℂ → ℂ := fun w ↦ d.F N ((d.δ : ℂ) - w)
  have hg_an : AnalyticAt ℂ g ρ :=
    (d.analyticOnNhd_F N _ (Set.mem_univ _)).comp (analyticAt_const.sub analyticAt_id)
  have hg_bigO : g =O[𝓝 ρ] fun w ↦ (w - ρ) ^ m := by
    have hcomp := hF_bigO.comp_tendsto hφ_tendsto
    refine (Asymptotics.isBigO_iff.mpr ?_)
    obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hcomp
    refine ⟨c, ?_⟩
    filter_upwards [hc] with w hw
    have hnorm_g : ‖g w‖ = ‖d.F N (φ w)‖ := by
      have hconj : g w = starRingEnd ℂ (d.F N (φ w)) := by
        rw [← d.F_conj_of_isRealCoeff hreal N (φ w)]
        dsimp [g, φ]
        simp [map_sub]
      rw [hconj, Complex.norm_conj]
    have hnorm_pow : ‖(φ w - ρ) ^ m‖ = ‖(w - ρ) ^ m‖ := by
      have hsub_eq : φ w - ρ = -starRingEnd ℂ (w - ρ) := by
        dsimp only [φ]
        conv_lhs => rw [← hφ_eq]
        dsimp only [φ]
        simp only [map_sub]
        ring
      rw [norm_pow, norm_pow, hsub_eq, norm_neg, Complex.norm_conj]
    change ‖g w‖ ≤ c * ‖(w - ρ) ^ m‖
    simpa only [Function.comp_apply, ← hnorm_g, ← hnorm_pow] using hw
  have hm_le_g : (m : ℕ∞) ≤ analyticOrderAt g ρ := by
    have hpow_ord : analyticOrderAt (fun w : ℂ ↦ (w - ρ) ^ m) ρ = (m : ℕ∞) :=
      analyticOrderAt_centeredMonomial
    exact hpow_ord ▸ hg_an.analyticOrderAt_le_of_isBigO hg_bigO
  have hG_an : AnalyticAt ℂ d.G ρ := d.analyticAt_G_of_im_ne_zero hρ_im.ne'
  have hG_ne : d.G ρ ≠ 0 := d.G_ne_zero_of_im_ne_zero hρ_im.ne'
  have hG_ord : analyticOrderAt d.G ρ = 0 := hG_an.analyticOrderAt_eq_zero.mpr hG_ne
  have hGg_ord : analyticOrderAt (fun w ↦ d.G w * g w) ρ = analyticOrderAt g ρ := by
    change analyticOrderAt (d.G * g) ρ = analyticOrderAt g ρ
    rw [analyticOrderAt_mul hG_an hg_an, hG_ord, zero_add]
  have hh_eq : d.h N 0 = d.F N + fun w ↦ d.G w * g w := by
    ext w; simp [d.h_def, d.zetaApprox_def, g]
  have hh_le : (m : ℕ∞) ≤ analyticOrderAt (d.h N 0) ρ := by
    rw [hh_eq]
    have hadd := le_analyticOrderAt_add (f := d.F N) (g := fun w ↦ d.G w * g w) (z₀ := ρ)
    exact (le_min hF_ord.ge (hm_le_g.trans hGg_ord.symm.le)).trans hadd
  obtain ⟨s₀, hs₀, hs₀_ne⟩ := d.exists_h_zero_ne_zero_upperHalfPlane hN
  have hconv : Convex ℝ {s : ℂ | 0 < s.im} := by
    intro x hx y hy u v hu hv huv
    simp only [Set.mem_ofPred_eq, add_im, smul_im, smul_eq_mul] at hx hy ⊢
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · have hv1 : v = 1 := by linarith
      subst hv1; simpa using hy
    · linarith [mul_nonneg hv hy.le, mul_pos hu_pos hx]
  have hh_top : analyticOrderAt (d.h N 0) ρ ≠ ⊤ :=
    (d.analyticOnNhd_h_upperHalfPlane N 0).analyticOrderAt_ne_top_of_isPreconnected
      hconv.isPreconnected hs₀ hρ_im
      (by rw [((d.analyticOnNhd_h_upperHalfPlane N 0) s₀ hs₀).analyticOrderAt_eq_zero.mpr hs₀_ne]
          simp)
  rw [← Nat.cast_analyticOrderNatAt hh_top] at hh_le
  exact Nat.cast_le.mp hh_le

end GeneralDirichletSeries

end Papers.arxiv_2411_08364
