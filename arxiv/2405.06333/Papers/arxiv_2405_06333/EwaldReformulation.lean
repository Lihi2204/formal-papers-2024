module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zecheng Gan, Xuanzhao Gao, Jiuyang Liang,
   Zhenli Xu, "Random Batch Ewald Method for Dielectrically Confined Coulomb Systems",
   arXiv:2405.06333 (v1), https://arxiv.org/abs/2405.06333. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06333.EwaldSplit

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Spectral Quadrature Error Bounds, Theorem 2.1, and Vacuum Layer Tolerance

This module completes Section 2.2 (`arXiv:2405.06333v1`, `new.tex:319--365`):
1. Proves that `ewaldZeroModeQuadErr` is the exact $\omega \to 0^+$ limit of the Appendix A
   quadrature remainder `trapezoidalErrTerm` (`tendsto_zeroMode_trapezoidalErrTerm`).
2. Establishes the uniform small-$a$ Gaussian tail bound
   `norm_trapezoidalErrTerm_le_uniform_small_a`
   and deduces $|U_{\mathrm{err}}| = \mathcal{O}(e^{-\alpha^2 (L_z - H)^2})$
   (`ewaldReformulationErr_isBigO`).
3. Combines the exact decomposition and sharp error bounds into **Theorem 2.1**
   (`thm_err_ewald2d_reformulation`, `thm_err_ewald2d_open_slab`) and **Remark 2.2**
   (`vacuum_layer_rate_le_iff`).

## Main declarations

- `Papers.arxiv_2405_06333.norm_trapezoidalErrTerm_le_uniform_small_a`: uniform $a \to 0^+$
  exponential bound on `trapezoidalErrTerm`.
- `Papers.arxiv_2405_06333.tendsto_zeroMode_trapezoidalErrTerm`: zero-mode limit identity.
- `Papers.arxiv_2405_06333.ewaldReformulationErr_isBigO`: spectral decay of $U_{\mathrm{err}}$.
- `Papers.arxiv_2405_06333.thm_err_ewald2d_reformulation`: Theorem 2.1.
- `Papers.arxiv_2405_06333.thm_err_ewald2d_open_slab`: open-slab $(0, H)$ Theorem 2.1 at
  $L_z \ge H$.
- `Papers.arxiv_2405_06333.vacuum_layer_rate_le_iff`: Remark 2.2 (`new.tex:361`).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06333

open MeasureTheory Complex Real Filter Set Asymptotics
open scoped BigOperators Topology FourierTransform RealInnerProductSpace

/-! ### 5. Zero-mode limit characterization and uniform Gaussian tail bound on $U_{\mathrm{err}}$ -/

private lemma tendsto_sum_finset {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ} {g : ι → ℝ}
    {l : Filter α} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma erfc_gaussian_diff_bounds {Y : ℝ} (hY : 0 ≤ Y) :
    0 ≤ Real.exp (-Y ^ 2) / √π - Y * TauCeti.Real.erfc Y ∧
      Real.exp (-Y ^ 2) / √π - Y * TauCeti.Real.erfc Y ≤ Real.exp (-Y ^ 2) := by
  let h0 : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2) / √π - t * TauCeti.Real.erfc t
  have hh0_deriv : ∀ t : ℝ, HasDerivAt h0 (-TauCeti.Real.erfc t) t := fun t ↦ by
    have he : HasDerivAt (fun u : ℝ ↦ Real.exp (-u ^ 2) / √π)
        (-2 * t * Real.exp (-t ^ 2) / √π) t := by
      refine ((((hasDerivAt_pow 2 t).neg).exp).div_const √π).congr_deriv ?_
      dsimp; ring
    have hp := (hasDerivAt_id t).mul (TauCeti.Real.hasDerivAt_erfc t)
    refine (he.sub hp).congr_deriv ?_
    have hpi : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
    dsimp
    field_simp [hpi]
    ring
  have hh0_top : Tendsto h0 atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-t ^ 2) / √π) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero))).div_const √π
    have hterfc0 : Tendsto (fun t : ℝ ↦ t * TauCeti.Real.erfc t) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun t : ℝ ↦ 1 / t) ?_
        (by simpa [one_div] using tendsto_inv_atTop_zero)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
      have ht0 : 0 < t := zero_lt_one.trans_le ht1
      rw [Real.norm_of_nonneg (mul_nonneg ht0.le (TauCeti.Real.erfc_pos _).le)]
      have h1 : TauCeti.Real.erfc t ≤ Real.exp (-t ^ 2) := erfc_le_exp_neg_sq ht0.le
      have h2 : t ^ 2 ≤ Real.exp (t ^ 2) := by linarith [Real.add_one_le_exp (t ^ 2)]
      have h3 : Real.exp (-t ^ 2) ≤ 1 / t ^ 2 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (sq_pos_of_pos ht0) h2
      calc
        t * TauCeti.Real.erfc t ≤ t * (1 / t ^ 2) :=
          mul_le_mul_of_nonneg_left (h1.trans h3) ht0.le
        _ = 1 / t := by field_simp [ht0.ne']
    simpa [h0] using hexp0.sub hterfc0
  have hnn : 0 ≤ h0 Y := by
    have hle : ∀ᶠ T in atTop, h0 T ≤ h0 Y := by
      filter_upwards [eventually_ge_atTop Y] with T hTY
      have hcont : Continuous (fun t : ℝ ↦ TauCeti.Real.erfc t) := TauCeti.Real.continuous_erfc
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hh0_deriv t).neg) (by simpa using hcont.intervalIntegrable Y T)
      have hint_nn : 0 ≤ ∫ t in Y..T, - -TauCeti.Real.erfc t :=
        intervalIntegral.integral_nonneg hTY fun t _ ↦ by
          simp [(TauCeti.Real.erfc_pos t).le]
      dsimp at hftc
      linarith
    exact le_of_tendsto hh0_top hle
  refine ⟨hnn, ?_⟩
  have hsqrt_pi : 1 ≤ √π := by
    rw [Real.le_sqrt zero_le_one pi_pos.le]
    linarith [Real.two_le_pi]
  have hdiv : Real.exp (-Y ^ 2) / √π ≤ Real.exp (-Y ^ 2) :=
    div_le_self (Real.exp_pos _).le hsqrt_pi
  have hprod_nn : 0 ≤ Y * TauCeti.Real.erfc Y := mul_nonneg hY (TauCeti.Real.erfc_pos Y).le
  dsimp [h0] at hnn ⊢
  linarith

/-- Uniform $a \to 0^+$ bound on `trapezoidalErrTerm ξ a b`: whenever $D := \pi / \xi - |b| / 2 > 0$
and $0 < a \le \min(1, D)$, $\|E_{\mathrm{err}}(\xi, a, b)\| \le 8\pi \frac{e^{-D^2}}{1 - e^{-D^2}}$
without any $1 / a$ prefactor blowup. -/
theorem norm_trapezoidalErrTerm_le_uniform_small_a {ξ a b : ℝ} (hξ : 0 < ξ) (ha : 0 < a)
    (hD : 0 < π / ξ - |b| / 2) (ha_le : a ≤ min 1 (π / ξ - |b| / 2)) :
    ‖trapezoidalErrTerm ξ a b‖ ≤
      8 * π * (Real.exp (-(π / ξ - |b| / 2) ^ 2) / (1 - Real.exp (-(π / ξ - |b| / 2) ^ 2))) := by
  let D : ℝ := π / ξ - |b| / 2
  have ha1 : a ≤ 1 := ha_le.trans (min_le_left _ _)
  have haD : a ≤ D := ha_le.trans (min_le_right _ _)
  obtain ⟨⟨hs_plus, hs_minus, herr_eq⟩, _⟩ := trapezoidalErrTerm_eq_and_norm_le hξ ha hD
  have hmode_bd : ∀ {X : ℝ}, D ≤ X → |trapezoidalTailMode a X| ≤ 4 * π * Real.exp (-X ^ 2) := by
    intro X hXD
    let g : ℝ → ℝ := fun u ↦ Real.exp (2 * u * X) * TauCeti.Real.erfc (X + u)
    let g' : ℝ → ℝ := fun u ↦
      2 * Real.exp (2 * u * X) * (X * TauCeti.Real.erfc (X + u) - Real.exp (-(X + u) ^ 2) / √π)
    have hg_deriv : ∀ u : ℝ, HasDerivAt g (g' u) u := fun u ↦ by
      have he : HasDerivAt (fun v : ℝ ↦ Real.exp (2 * v * X)) (2 * X * Real.exp (2 * u * X)) u := by
        refine ((((hasDerivAt_id u).const_mul 2).mul_const X).exp).congr_deriv ?_
        dsimp; ring
      have hc : HasDerivAt (fun v : ℝ ↦ TauCeti.Real.erfc (X + v))
          (-(2 / √π * Real.exp (-(X + u) ^ 2))) u := by
        refine ((TauCeti.Real.hasDerivAt_erfc (X + u)).comp u
          ((hasDerivAt_id u).const_add X)).congr_deriv ?_
        ring
      refine (he.mul hc).congr_deriv ?_
      dsimp [g']
      ring
    have hg'_cont : Continuous g' := by
      dsimp [g']
      refine Continuous.mul (by fun_prop) (Continuous.sub ?_ (by fun_prop))
      exact continuous_const.mul (TauCeti.Real.continuous_erfc.comp (by fun_prop))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hg_deriv u) (hg'_cont.intervalIntegrable (-a) a)
    have hg'_bd : ∀ u ∈ Icc (-a) a, ‖g' u‖ ≤ 4 * Real.exp (-X ^ 2) := by
      intro u hu
      let Y : ℝ := X + u
      have hY : 0 ≤ Y := by dsimp [Y]; linarith [hu.1]
      obtain ⟨hd_nn, hd_le⟩ := erfc_gaussian_diff_bounds hY
      have herfc_le : TauCeti.Real.erfc Y ≤ Real.exp (-Y ^ 2) := erfc_le_exp_neg_sq hY
      have hu_abs : |u| ≤ 1 := (abs_le.mpr ⟨hu.1, hu.2⟩).trans ha1
      have hinner_le : |X * TauCeti.Real.erfc Y - Real.exp (-Y ^ 2) / √π| ≤
          2 * Real.exp (-Y ^ 2) := by
        have hid : X * TauCeti.Real.erfc Y - Real.exp (-Y ^ 2) / √π =
            -(Real.exp (-Y ^ 2) / √π - Y * TauCeti.Real.erfc Y) - u * TauCeti.Real.erfc Y := by
          dsimp [Y]; ring
        rw [hid]
        calc
          |-(Real.exp (-Y ^ 2) / √π - Y * TauCeti.Real.erfc Y) - u * TauCeti.Real.erfc Y|
              ≤ |-(Real.exp (-Y ^ 2) / √π - Y * TauCeti.Real.erfc Y)| +
                  |u * TauCeti.Real.erfc Y| := abs_sub _ _
          _ = (Real.exp (-Y ^ 2) / √π - Y * TauCeti.Real.erfc Y) +
                |u| * TauCeti.Real.erfc Y := by
                rw [abs_neg, abs_of_nonneg hd_nn, abs_mul,
                  abs_of_pos (TauCeti.Real.erfc_pos Y)]
          _ ≤ Real.exp (-Y ^ 2) + 1 * Real.exp (-Y ^ 2) :=
                add_le_add hd_le
                  (mul_le_mul hu_abs herfc_le (TauCeti.Real.erfc_pos Y).le zero_le_one)
          _ = 2 * Real.exp (-Y ^ 2) := by ring
      dsimp [g']
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.exp (2 * u * X))]
      calc
        2 * Real.exp (2 * u * X) * |X * TauCeti.Real.erfc Y - Real.exp (-Y ^ 2) / √π|
            ≤ 2 * Real.exp (2 * u * X) * (2 * Real.exp (-Y ^ 2)) :=
              mul_le_mul_of_nonneg_left hinner_le (by positivity)
        _ = 4 * Real.exp (-X ^ 2 - u ^ 2) := by
              have hexp : Real.exp (2 * u * X) * Real.exp (-Y ^ 2) = Real.exp (-X ^ 2 - u ^ 2) := by
                rw [← Real.exp_add]; dsimp [Y]; congr 1; ring
              linarith
        _ ≤ 4 * Real.exp (-X ^ 2) := by
              gcongr; nlinarith [sq_nonneg u]
    have hdiff_le : |g a - g (-a)| ≤ 8 * a * Real.exp (-X ^ 2) := by
      rw [← hftc, intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
      have hnorm := norm_integral_le_of_norm_le_const (C := 4 * Real.exp (-X ^ 2))
        (f := g') (μ := volume.restrict (Ioc (-a) a))
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          exact hg'_bd u ⟨hu.1.le, hu.2⟩)
      rw [Real.norm_eq_abs, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ a - -a)] at hnorm
      linarith
    rw [trapezoidalTailMode_def, abs_mul, abs_of_pos (by positivity : 0 < π / (2 * a))]
    have hg_eq : Real.exp (2 * a * X) * TauCeti.Real.erfc (a + X) -
        Real.exp (-2 * a * X) * TauCeti.Real.erfc (X - a) = g a - g (-a) := by
      dsimp [g]
      rw [show a + X = X + a from add_comm a X]
      ring_nf
    rw [hg_eq]
    calc
      (π / (2 * a)) * |g a - g (-a)|
          ≤ (π / (2 * a)) * (8 * a * Real.exp (-X ^ 2)) :=
            mul_le_mul_of_nonneg_left hdiff_le (by positivity)
      _ = 4 * π * Real.exp (-X ^ 2) := by field_simp [ha.ne']; ring
  -- Sum geometric majorant `4 * π * (exp(-D^2))^(k+1)` over `k : ℕ`:
  let q_err : ℝ := Real.exp (-D ^ 2)
  have hq_lt : q_err < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos hD])
  have hs_geom : Summable (fun k : ℕ ↦ (4 * π) * q_err ^ (k + 1)) :=
    (((summable_geometric_of_lt_one (Real.exp_pos _).le hq_lt).mul_left q_err).congr
      fun k ↦ (pow_succ' q_err k).symm).mul_left (4 * π)
  have hg_sum : ∑' k : ℕ, (4 * π) * q_err ^ (k + 1) = (4 * π) * (q_err / (1 - q_err)) := by
    rw [tsum_mul_left]
    simp_rw [pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hq_lt]
    ring
  have hXp_ge : ∀ k : ℕ, ((k : ℝ) + 1) * D ≤ π * ((k : ℝ) + 1) / ξ - b / 2 := fun k ↦ by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hb_le : b / 2 ≤ |b| / 2 := by linarith [le_abs_self b]
    have hmul : |b| / 2 ≤ ((k : ℝ) + 1) * (|b| / 2) :=
      le_mul_of_one_le_left (by positivity) (by linarith)
    have hrew : π * ((k : ℝ) + 1) / ξ = ((k : ℝ) + 1) * (π / ξ) := by ring
    dsimp [D]; rw [hrew]; linarith
  have hXm_ge : ∀ k : ℕ, ((k : ℝ) + 1) * D ≤ π * ((k : ℝ) + 1) / ξ + b / 2 := fun k ↦ by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hb_le : -(|b| / 2) ≤ b / 2 := by linarith [neg_abs_le b]
    have hmul : |b| / 2 ≤ ((k : ℝ) + 1) * (|b| / 2) :=
      le_mul_of_one_le_left (by positivity) (by linarith)
    have hrew : π * ((k : ℝ) + 1) / ξ = ((k : ℝ) + 1) * (π / ξ) := by ring
    dsimp [D]; rw [hrew]; linarith
  have hsq_pow : ∀ {X : ℝ} (k : ℕ), ((k : ℝ) + 1) * D ≤ X →
      Real.exp (-X ^ 2) ≤ q_err ^ (k + 1) := by
    intro X k hX
    have hs1 : (((k : ℝ) + 1) * D) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by positivity) hX 2
    have hs2 : ((k : ℝ) + 1) * D ^ 2 ≤ (((k : ℝ) + 1) * D) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg D]
    dsimp [q_err]
    rw [← Real.exp_nat_mul]
    push_cast
    exact Real.exp_le_exp.mpr (by linarith)
  have hplus_le : |∑' k : ℕ, trapezoidalTailMode a (π * ((k : ℝ) + 1) / ξ - b / 2)| ≤
      (4 * π) * (q_err / (1 - q_err)) := by
    calc
      |∑' k : ℕ, trapezoidalTailMode a (π * ((k : ℝ) + 1) / ξ - b / 2)|
          ≤ ∑' k : ℕ, |trapezoidalTailMode a (π * ((k : ℝ) + 1) / ξ - b / 2)| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_plus.norm
      _ ≤ ∑' k : ℕ, (4 * π) * q_err ^ (k + 1) := by
            refine Summable.tsum_le_tsum (fun k ↦ ?_) hs_plus.abs hs_geom
            have hDX : D ≤ π * ((k : ℝ) + 1) / ξ - b / 2 := by
              have : 1 * D ≤ ((k : ℝ) + 1) * D := by
                gcongr; linarith [Nat.cast_nonneg (α := ℝ) k]
              linarith [hXp_ge k]
            exact (hmode_bd hDX).trans
              (mul_le_mul_of_nonneg_left (hsq_pow k (hXp_ge k)) (by positivity))
      _ = (4 * π) * (q_err / (1 - q_err)) := hg_sum
  have hminus_le : |∑' k : ℕ, trapezoidalTailMode a (π * ((k : ℝ) + 1) / ξ + b / 2)| ≤
      (4 * π) * (q_err / (1 - q_err)) := by
    calc
      |∑' k : ℕ, trapezoidalTailMode a (π * ((k : ℝ) + 1) / ξ + b / 2)|
          ≤ ∑' k : ℕ, |trapezoidalTailMode a (π * ((k : ℝ) + 1) / ξ + b / 2)| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_minus.norm
      _ ≤ ∑' k : ℕ, (4 * π) * q_err ^ (k + 1) := by
            refine Summable.tsum_le_tsum (fun k ↦ ?_) hs_minus.abs hs_geom
            have hDX : D ≤ π * ((k : ℝ) + 1) / ξ + b / 2 := by
              have : 1 * D ≤ ((k : ℝ) + 1) * D := by
                gcongr; linarith [Nat.cast_nonneg (α := ℝ) k]
              linarith [hXm_ge k]
            exact (hmode_bd hDX).trans
              (mul_le_mul_of_nonneg_left (hsq_pow k (hXm_ge k)) (by positivity))
      _ = (4 * π) * (q_err / (1 - q_err)) := hg_sum
  rw [herr_eq, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  calc
    |(∑' k : ℕ, trapezoidalTailMode a (π * ((k : ℝ) + 1) / ξ - b / 2)) +
        ∑' k : ℕ, trapezoidalTailMode a (π * ((k : ℝ) + 1) / ξ + b / 2)|
        ≤ |∑' k : ℕ, trapezoidalTailMode a (π * ((k : ℝ) + 1) / ξ - b / 2)| +
            |∑' k : ℕ, trapezoidalTailMode a (π * ((k : ℝ) + 1) / ξ + b / 2)| := abs_add_le _ _
    _ ≤ (4 * π) * (q_err / (1 - q_err)) + (4 * π) * (q_err / (1 - q_err)) :=
          add_le_add hplus_le hminus_le
    _ = 8 * π * (q_err / (1 - q_err)) := by ring

/-- Under charge neutrality $\sum_i q_i = 0$, the zero-mode quadrature error `ewaldZeroModeQuadErr`
is the exact $\omega \to 0^+$ limit of the Appendix A trapezoidal remainder `trapezoidalErrTerm`
(`new.tex:342`, $\lim_{k_z \to 0}$). -/
theorem tendsto_zeroMode_trapezoidalErrTerm {Lx Ly Lz α : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hLz : 0 < Lz) (hα : 0 < α) {N : ℕ} {q : Fin N → ℝ} (hq : IsChargeNeutral q)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun m : ℕ ↦
        (1 / (2 * α * Lx * Ly)) * ∑ i, ∑ j, q i * q j *
          RCLike.re (trapezoidalErrTerm (π / (α * Lz)) (1 / ((m : ℝ) + 1))
            (2 * α * (coordZ (r i) - coordZ (r j)))))
      atTop (𝓝 (ewaldZeroModeQuadErr Lx Ly Lz α q r)) := by
  let ξ : ℝ := π / (α * Lz)
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  let ωseq : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hω_pos : ∀ m, 0 < ωseq m := fun m ↦ by dsimp [ωseq]; positivity
  have hω_tend0 : Tendsto ωseq atTop (𝓝 0) := by
    have ht : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact ht.congr fun m ↦ by simp [ωseq]
  have hω_nhdsNe : Tendsto ωseq atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hω_tend0, Eventually.of_forall fun m ↦ (hω_pos m).ne'⟩
  have hq0 : ∑ i, q i = 0 := isChargeNeutral_iff q |>.mp hq
  have hqq_const : ∀ c : ℝ, ∑ i, ∑ j, q i * q j * c = 0 := fun c ↦ by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hq0, zero_mul]
  -- 1. Target integral limit -> `ewald2DZeroMode`:
  have hlim_target : Tendsto (fun m : ℕ ↦
      (1 / (2 * α * Lx * Ly)) * ∑ i, ∑ j, q i * q j *
        RCLike.re (trapezoidalTargetIntegral (ωseq m)
          (2 * α * (coordZ (r i) - coordZ (r j)))))
      atTop (𝓝 (ewald2DZeroMode Lx Ly α q r)) := by
    let F_ij : Fin N → Fin N → ℝ → ℝ := fun i j ω ↦
      let ν := 2 * α * (coordZ (r i) - coordZ (r j))
      (π / 2) * Real.exp (ω ^ 2) *
        (Real.exp (ω * ν) * TauCeti.Real.erfc (ω + ν / 2) +
          Real.exp (-ω * ν) * TauCeti.Real.erfc (ω - ν / 2))
    have hF0 : ∀ i j, F_ij i j 0 = π := fun i j ↦ by
      dsimp [F_ij]; simp [TauCeti.Real.erfc_def, TauCeti.Real.erf_neg]; ring
    have hF_deriv : ∀ i j, HasDerivAt (F_ij i j)
        (-π * ((2 * α * (coordZ (r i) - coordZ (r j))) *
            TauCeti.Real.erf ((2 * α * (coordZ (r i) - coordZ (r j))) / 2) +
          2 * Real.exp (-(2 * α * (coordZ (r i) - coordZ (r j))) ^ 2 / 4) / √π)) 0 := by
      intro i j
      let ν := 2 * α * (coordZ (r i) - coordZ (r j))
      have he_sq : HasDerivAt (fun ω : ℝ ↦ Real.exp (ω ^ 2)) 0 0 :=
        ((hasDerivAt_pow 2 (0 : ℝ)).exp).congr_deriv (by simp)
      have hp1 : HasDerivAt (fun ω : ℝ ↦ Real.exp (ω * ν)) ν 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul_const ν).exp).congr_deriv (by simp)
      have hp2 : HasDerivAt (fun ω : ℝ ↦ Real.exp (-ω * ν)) (-ν) 0 :=
        ((((hasDerivAt_id (0 : ℝ)).neg).mul_const ν).exp).congr_deriv (by simp)
      have hc1 : HasDerivAt (fun ω : ℝ ↦ TauCeti.Real.erfc (ω + ν / 2))
          (-(2 / √π * Real.exp (-(ν / 2) ^ 2))) 0 :=
        ((TauCeti.Real.hasDerivAt_erfc (0 + ν / 2)).comp (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).add_const (ν / 2))).congr_deriv (by simp)
      have hc2 : HasDerivAt (fun ω : ℝ ↦ TauCeti.Real.erfc (ω - ν / 2))
          (-(2 / √π * Real.exp (-(ν / 2) ^ 2))) 0 := by
        have h0 : 0 - ν / 2 = -(ν / 2) := zero_sub _
        have hd := (TauCeti.Real.hasDerivAt_erfc (0 - ν / 2)).comp (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).sub_const (ν / 2))
        refine hd.congr_deriv ?_
        rw [h0, neg_sq]; ring
      have hprod := (he_sq.const_mul (π / 2)).mul ((hp1.mul hc1).add (hp2.mul hc2))
      refine hprod.congr_deriv ?_
      simp only [zero_pow two_ne_zero, Real.exp_zero, neg_zero, zero_mul, mul_zero, zero_add,
        zero_sub, TauCeti.Real.erfc_def, TauCeti.Real.erf_neg]
      have hexp_eq : -(ν / 2) ^ 2 = -ν ^ 2 / 4 := by ring
      rw [hexp_eq]; ring
    have hrew : ∀ m : ℕ,
        (∑ i, ∑ j, q i * q j *
          RCLike.re (trapezoidalTargetIntegral (ωseq m)
            (2 * α * (coordZ (r i) - coordZ (r j))))) =
        Real.exp (-(ωseq m) ^ 2) *
          ∑ i, ∑ j, q i * q j * ((F_ij i j (ωseq m) - F_ij i j 0) / ωseq m) := by
      intro m
      have h0m := hqq_const (π / ωseq m)
      have hterm_m : ∀ i j, RCLike.re (trapezoidalTargetIntegral (ωseq m)
          (2 * α * (coordZ (r i) - coordZ (r j)))) =
          Real.exp (-(ωseq m) ^ 2) * (F_ij i j (ωseq m) / ωseq m) := by
        intro i j
        rw [trapezoidalTargetIntegral_eq_erfc (hω_pos m), RCLike.re_eq_complex_re,
          Complex.ofReal_re]
        dsimp [F_ij]
        have he : Real.exp (-(ωseq m) ^ 2) * Real.exp ((ωseq m) ^ 2) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        generalize (Real.exp (ωseq m * (2 * α * (coordZ (r i) - coordZ (r j)))) *
          TauCeti.Real.erfc (ωseq m + (2 * α * (coordZ (r i) - coordZ (r j))) / 2) +
          Real.exp (-(ωseq m) * (2 * α * (coordZ (r i) - coordZ (r j)))) *
            TauCeti.Real.erfc (ωseq m - (2 * α * (coordZ (r i) - coordZ (r j))) / 2)) = E
        rw [show Real.exp (-(ωseq m) ^ 2) * (π / 2 * Real.exp (ωseq m ^ 2) * E / ωseq m) =
          (Real.exp (-(ωseq m) ^ 2) * Real.exp (ωseq m ^ 2)) * (π / (2 * ωseq m) * E) by
            field_simp [(hω_pos m).ne'],
          he, one_mul]
      simp_rw [hterm_m, hF0]
      have hsub : (∑ i, ∑ j, q i * q j * ((F_ij i j (ωseq m) - π) / ωseq m)) =
          (∑ i, ∑ j, q i * q j * (F_ij i j (ωseq m) / ωseq m)) -
            ∑ i, ∑ j, q i * q j * (π / ωseq m) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsub, h0m, sub_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hrew]
    have hexp_lim : Tendsto (fun m : ℕ ↦ Real.exp (-(ωseq m) ^ 2)) atTop (𝓝 1) := by
      have hc : Continuous (fun u : ℝ ↦ Real.exp (-u ^ 2)) := by fun_prop
      have ht := (hc.tendsto 0).comp hω_tend0
      simp only [zero_pow two_ne_zero, neg_zero, Real.exp_zero] at ht
      exact ht.congr fun _ ↦ rfl
    have hsum_lim : Tendsto (fun m : ℕ ↦
        ∑ i, ∑ j, q i * q j * ((F_ij i j (ωseq m) - F_ij i j 0) / ωseq m)) atTop
        (𝓝 (∑ i, ∑ j, q i * q j *
          (-π * ((2 * α * (coordZ (r i) - coordZ (r j))) *
              TauCeti.Real.erf ((2 * α * (coordZ (r i) - coordZ (r j))) / 2) +
            2 * Real.exp (-(2 * α * (coordZ (r i) - coordZ (r j))) ^ 2 / 4) / √π)))) := by
      refine tendsto_sum_finset _ fun i _ ↦ tendsto_sum_finset _ fun j _ ↦ ?_
      have hs := (hasDerivAt_iff_tendsto_slope_zero.mp (hF_deriv i j)).comp hω_nhdsNe
      have hs' : Tendsto (fun m : ℕ ↦ (F_ij i j (ωseq m) - F_ij i j 0) / ωseq m) atTop _ :=
        hs.congr fun m ↦ by simp [smul_eq_mul, div_eq_inv_mul]
      exact hs'.const_mul (q i * q j)
    have hprod_lim := (hexp_lim.mul hsum_lim).const_mul (1 / (2 * α * Lx * Ly))
    suffices heq : (1 / (2 * α * Lx * Ly)) * (1 * ∑ i, ∑ j, q i * q j *
        (-π * ((2 * α * (coordZ (r i) - coordZ (r j))) *
            TauCeti.Real.erf ((2 * α * (coordZ (r i) - coordZ (r j))) / 2) +
          2 * Real.exp (-(2 * α * (coordZ (r i) - coordZ (r j))) ^ 2 / 4) / √π))) =
        ewald2DZeroMode Lx Ly α q r from
      heq ▸ hprod_lim.congr' (Eventually.of_forall fun _ ↦ rfl)
    rw [one_mul, ewald2DZeroMode_def]
    have hpic : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
    have hterm_eq : ∀ i j : Fin N,
        q i * q j * (-π *
          ((2 * α * (coordZ (r i) - coordZ (r j))) *
              TauCeti.Real.erf ((2 * α * (coordZ (r i) - coordZ (r j))) / 2) +
            2 * Real.exp (-(2 * α * (coordZ (r i) - coordZ (r j))) ^ 2 / 4) / √π)) =
        (-2 * α * π) * (q i * q j *
          ((coordZ (r i) - coordZ (r j)) *
              TauCeti.Real.erf (α * (coordZ (r i) - coordZ (r j))) +
            1 / (α * √π) * Real.exp (-α ^ 2 * (coordZ (r i) - coordZ (r j)) ^ 2))) := by
      intro i j
      have h1 : (2 * α * (coordZ (r i) - coordZ (r j))) / 2 =
          α * (coordZ (r i) - coordZ (r j)) := by ring
      have h2 : -(2 * α * (coordZ (r i) - coordZ (r j))) ^ 2 / 4 =
          -α ^ 2 * (coordZ (r i) - coordZ (r j)) ^ 2 := by ring
      rw [h1, h2]; field_simp [hα.ne', hpic]
    simp_rw [hterm_eq, ← Finset.mul_sum]
    generalize (∑ i, ∑ j, q i * q j *
      ((coordZ (r i) - coordZ (r j)) * TauCeti.Real.erf (α * (coordZ (r i) - coordZ (r j))) +
        1 / (α * √π) * Real.exp (-α ^ 2 * (coordZ (r i) - coordZ (r j)) ^ 2))) = S
    field_simp [hα.ne', hLx.ne', hLy.ne']
  -- 2. Infinite trapezoidal sum limit -> `ewald3DZeroXYModes`:
  have hlim_inf : Tendsto (fun m : ℕ ↦
      (1 / (2 * α * Lx * Ly)) * ∑ i, ∑ j, q i * q j *
        RCLike.re (trapezoidalInfiniteSum ξ (ωseq m)
          (2 * α * (coordZ (r i) - coordZ (r j)))))
      atTop (𝓝 (ewald3DZeroXYModes Lx Ly Lz α q r)) := by
    let S_ij : Fin N → Fin N → ℝ → ℝ := fun i j ω ↦
      ξ * ∑' nz : {nz : ℤ // nz ≠ 0},
        Real.exp (-ω ^ 2 - ((nz.1 : ℝ) * ξ) ^ 2) / (ω ^ 2 + ((nz.1 : ℝ) * ξ) ^ 2) *
          Real.cos (2 * α * (coordZ (r i) - coordZ (r j)) * (nz.1 : ℝ) * ξ)
    have hS_cont : ∀ i j, Continuous (S_ij i j) := by
      intro i j
      dsimp [S_ij]
      refine continuous_const.mul
        (continuous_tsum
          (u := fun nz : {nz : ℤ // nz ≠ 0} ↦
            Real.exp (-((nz.1 : ℝ) * ξ) ^ 2) / ((nz.1 : ℝ) * ξ) ^ 2)
          (fun nz ↦ ?_) ?_ (fun nz ω ↦ ?_))
      · have hnz0 : (nz.1 : ℝ) * ξ ≠ 0 :=
          mul_ne_zero (Int.cast_ne_zero.mpr nz.2) hξ.ne'
        fun_prop (disch := intro _; positivity)
      · have hs_exp := ((summable_int_exp_neg_sq (γ := ξ ^ 2) (by positivity)).comp_injective
          (Subtype.val_injective (p := fun nz : ℤ ↦ nz ≠ 0))).mul_left (1 / ξ ^ 2)
        refine hs_exp.of_nonneg_of_le
          (fun nz ↦ div_nonneg (Real.exp_pos _).le (sq_nonneg _)) fun nz ↦ ?_
        have hnz1 : (1 : ℝ) ≤ (nz.1 : ℝ) ^ 2 := by
          have : (1 : ℤ) ≤ nz.1 ^ 2 := by
            have hpos := sq_pos_of_ne_zero nz.2
            omega
          exact_mod_cast this
        have hsq : ξ ^ 2 ≤ ((nz.1 : ℝ) * ξ) ^ 2 := by nlinarith
        calc
          Real.exp (-((nz.1 : ℝ) * ξ) ^ 2) / ((nz.1 : ℝ) * ξ) ^ 2
              ≤ Real.exp (-((nz.1 : ℝ) * ξ) ^ 2) / ξ ^ 2 :=
                div_le_div_of_nonneg_left (Real.exp_pos _).le (sq_pos_of_pos hξ) hsq
          _ = (1 / ξ ^ 2) * Real.exp (-ξ ^ 2 * (nz.1 : ℝ) ^ 2) := by
                rw [div_eq_inv_mul, one_div]; congr 2; ring
      · rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
          abs_of_pos (by
            have : (nz.1 : ℝ) * ξ ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr nz.2) hξ.ne'
            positivity)]
        have hc := Real.abs_cos_le_one (2 * α * (coordZ (r i) - coordZ (r j)) * (nz.1 : ℝ) * ξ)
        refine (mul_le_of_le_one_right (by positivity) hc).trans ?_
        have he : Real.exp (-ω ^ 2 - ((nz.1 : ℝ) * ξ) ^ 2) ≤
            Real.exp (-((nz.1 : ℝ) * ξ) ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
        exact (div_le_div_of_nonneg_right he (by positivity)).trans
          (div_le_div_of_nonneg_left (Real.exp_pos _).le
            (sq_pos_of_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr nz.2) hξ.ne')) (by nlinarith))
    have hrew_inf : ∀ m : ℕ,
        (∑ i, ∑ j, q i * q j *
          RCLike.re (trapezoidalInfiniteSum ξ (ωseq m)
            (2 * α * (coordZ (r i) - coordZ (r j))))) =
        ∑ i, ∑ j, q i * q j * S_ij i j (ωseq m) := by
      intro m
      have hωm := hω_pos m
      have hterm_re : ∀ i j, RCLike.re (trapezoidalInfiniteSum ξ (ωseq m)
          (2 * α * (coordZ (r i) - coordZ (r j)))) =
          ξ * (Real.exp (-(ωseq m) ^ 2) / (ωseq m) ^ 2) + S_ij i j (ωseq m) := by
        intro i j
        let b := 2 * α * (coordZ (r i) - coordZ (r j))
        have hs_c := summable_trapezoidal_nodes_aux hξ hωm b
        rw [trapezoidalInfiniteSum_def, RCLike.re_eq_complex_re, Complex.re_ofReal_mul,
          Complex.re_tsum hs_c]
        let gn : ℤ → ℝ := fun nz ↦
          Real.exp (-(ωseq m) ^ 2 - ((nz : ℝ) * ξ) ^ 2) / ((ωseq m) ^ 2 + ((nz : ℝ) * ξ) ^ 2) *
            Real.cos (b * (nz : ℝ) * ξ)
        have hre_nz : ∀ nz : ℤ,
            (((Real.exp (-(ωseq m) ^ 2 - ((nz : ℝ) * ξ) ^ 2) /
                ((ωseq m) ^ 2 + ((nz : ℝ) * ξ) ^ 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (b : ℂ) * (nz : ℂ) * (ξ : ℂ))).re = gn nz := by
          intro nz
          have h1 : Complex.I * (b : ℂ) * (nz : ℂ) * (ξ : ℂ) =
              ((b * (nz : ℝ) * ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [Complex.re_ofReal_mul, h1, Complex.exp_mul_I,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re, Complex.mul_I_re,
            Complex.ofReal_re, Complex.ofReal_im]
          dsimp [gn]; ring
        simp_rw [hre_nz]
        have hs_gn : Summable gn := by
          have := Complex.reCLM.summable hs_c
          exact this.congr fun nz ↦ hre_nz nz
        have hs_z0 : Summable (fun nz : ℤ ↦ if nz = 0 then gn 0 else 0) :=
          summable_of_ne_finset_zero (s := {0}) fun nz hnz ↦ by simp at hnz; simp [hnz]
        have hs_ind : Summable (Set.indicator {nz : ℤ | nz ≠ 0} gn) :=
          hs_gn.indicator {nz : ℤ | nz ≠ 0}
        have hsplit : (∑' nz : ℤ, gn nz) = gn 0 + ∑' nz : {nz : ℤ // nz ≠ 0}, gn nz.1 := by
          have hadd_fn : (fun nz : ℤ ↦ (if nz = 0 then gn 0 else 0) +
              Set.indicator {nz : ℤ | nz ≠ 0} gn nz) = gn := by
            ext nz; by_cases hnz : nz = 0 <;> simp [hnz]
          have hsub_nz : (∑' nz : {nz : ℤ // nz ≠ 0}, gn nz.1) =
              ∑' nz : ℤ, Set.indicator {nz : ℤ | nz ≠ 0} gn nz :=
            tsum_subtype {nz : ℤ | nz ≠ 0} gn
          rw [hsub_nz,
            show gn 0 = ∑' nz : ℤ, (if nz = 0 then gn 0 else 0) from
              (tsum_ite_eq (0 : ℤ) (fun _ ↦ gn 0)).symm,
            ← hs_z0.tsum_add hs_ind, hadd_fn]
        have hgn0 : gn 0 = Real.exp (-(ωseq m) ^ 2) / (ωseq m) ^ 2 := by simp [gn]
        rw [hsplit, hgn0, mul_add]
      simp_rw [hterm_re, mul_add, Finset.sum_add_distrib, hqq_const, zero_add]
    simp_rw [hrew_inf]
    have htend : Tendsto (fun m : ℕ ↦
        (1 / (2 * α * Lx * Ly)) * ∑ i, ∑ j, q i * q j * S_ij i j (ωseq m)) atTop
        (𝓝 ((1 / (2 * α * Lx * Ly)) * ∑ i, ∑ j, q i * q j * S_ij i j 0)) := by
      refine (tendsto_sum_finset _ fun i _ ↦ tendsto_sum_finset _ fun j _ ↦ ?_).const_mul _
      have hc := ((hS_cont i j).tendsto 0).comp hω_tend0
      exact (hc.congr fun _ ↦ rfl).const_mul (q i * q j)
    suffices heq : (1 / (2 * α * Lx * Ly)) * (∑ i, ∑ j, q i * q j * S_ij i j 0) =
        ewald3DZeroXYModes Lx Ly Lz α q r from heq ▸ htend
    -- Match `(1 / (2 * α * Lx * Ly)) * ∑ i, ∑ j, q i * q j * S_ij i j 0` with `ewald3DZeroXYModes`:
    rw [ewald3DZeroXYModes_def]
    let term_nz : Fin N → Fin N → {nz : ℤ // nz ≠ 0} → ℝ := fun i j nz ↦
      q i * q j * (ξ * (Real.exp (-((nz.1 : ℝ) * ξ) ^ 2) / ((nz.1 : ℝ) * ξ) ^ 2 *
        Real.cos (2 * α * (coordZ (r i) - coordZ (r j)) * (nz.1 : ℝ) * ξ)))
    have hs_tnz : ∀ i j, Summable (term_nz i j) := by
      intro i j
      have hs_exp := (((summable_int_exp_neg_sq (γ := ξ ^ 2) (by positivity)).comp_injective
        (Subtype.val_injective (p := fun nz : ℤ ↦ nz ≠ 0))).mul_left (1 / ξ ^ 2)).mul_left
        (|q i * q j| * ξ)
      refine Summable.of_abs (hs_exp.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun nz ↦ ?_)
      dsimp [term_nz]
      rw [abs_mul (q i * q j), abs_mul ξ, abs_of_pos hξ, abs_mul (Real.exp _ / _), abs_div,
        abs_of_pos (Real.exp_pos _),
        abs_of_pos (sq_pos_of_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr nz.2) hξ.ne'))]
      have hc := Real.abs_cos_le_one (2 * α * (coordZ (r i) - coordZ (r j)) * (nz.1 : ℝ) * ξ)
      have hnz1 : (1 : ℝ) ≤ (nz.1 : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ nz.1 ^ 2 := by
          have hpos := sq_pos_of_ne_zero nz.2
          omega
        exact_mod_cast this
      have hsq : ξ ^ 2 ≤ ((nz.1 : ℝ) * ξ) ^ 2 := by nlinarith
      have hdiv : Real.exp (-((nz.1 : ℝ) * ξ) ^ 2) / ((nz.1 : ℝ) * ξ) ^ 2 ≤
          (1 / ξ ^ 2) * Real.exp (-ξ ^ 2 * (nz.1 : ℝ) ^ 2) := by
        calc
          Real.exp (-((nz.1 : ℝ) * ξ) ^ 2) / ((nz.1 : ℝ) * ξ) ^ 2
              ≤ Real.exp (-((nz.1 : ℝ) * ξ) ^ 2) / ξ ^ 2 :=
                div_le_div_of_nonneg_left (Real.exp_pos _).le (sq_pos_of_pos hξ) hsq
          _ = (1 / ξ ^ 2) * Real.exp (-ξ ^ 2 * (nz.1 : ℝ) ^ 2) := by
                rw [div_eq_inv_mul, one_div]; congr 2; ring
      calc
        |q i * q j| * (ξ * (Real.exp (-((nz.1 : ℝ) * ξ) ^ 2) / ((nz.1 : ℝ) * ξ) ^ 2 *
            |Real.cos (2 * α * (coordZ (r i) - coordZ (r j)) * (nz.1 : ℝ) * ξ)|))
            ≤ |q i * q j| * (ξ * ((1 / ξ ^ 2) * Real.exp (-ξ ^ 2 * (nz.1 : ℝ) ^ 2))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left
                  ((mul_le_of_le_one_right (by positivity) hc).trans hdiv) hξ.le) (abs_nonneg _)
        _ = (|q i * q j| * ξ) * ((1 / ξ ^ 2) * Real.exp (-ξ ^ 2 * (nz.1 : ℝ) ^ 2)) := by ring
    have htsum_fin : ∀ (s : Finset (Fin N)) (g : Fin N → {nz : ℤ // nz ≠ 0} → ℝ),
        (∀ a ∈ s, Summable (g a)) →
          Summable (fun x ↦ ∑ a ∈ s, g a x) ∧ (∑' x, ∑ a ∈ s, g a x) = ∑ a ∈ s, ∑' x, g a x := by
      intro s g hg
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          obtain ⟨hs_s, hs_eq⟩ := ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
          have ha_s := hg a (Finset.mem_insert_self a s)
          simp_rw [Finset.sum_insert ha]
          exact ⟨ha_s.add hs_s, by rw [ha_s.tsum_add hs_s, hs_eq]⟩
    have hS0 : ∀ i j, q i * q j * S_ij i j 0 = ∑' nz, term_nz i j nz := by
      intro i j
      dsimp [S_ij, term_nz]
      simp only [zero_pow two_ne_zero, neg_zero, zero_sub, zero_add]
      rw [← tsum_mul_left, ← tsum_mul_left]
    simp_rw [hS0]
    have hswap_j : ∀ i, (∑ j, ∑' nz, term_nz i j nz) = ∑' nz, ∑ j, term_nz i j nz :=
      fun i ↦ ((htsum_fin Finset.univ (term_nz i) fun j _ ↦ hs_tnz i j).2).symm
    rw [show (∑ i, ∑ j, ∑' nz, term_nz i j nz) = ∑' nz, ∑ i, ∑ j, term_nz i j nz by
      simp_rw [hswap_j]
      exact ((htsum_fin Finset.univ (fun i nz ↦ ∑ j, term_nz i j nz)
        fun i _ ↦ (htsum_fin Finset.univ (term_nz i) fun j _ ↦ hs_tnz i j).1).2).symm]
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun nz ↦ ?_
    let k := recipVec3D Lx Ly Lz (0, (0, nz.1))
    have hk_sq : ‖k‖ ^ 2 = 4 * α ^ 2 * ((nz.1 : ℝ) * ξ) ^ 2 := by
      dsimp [k, ξ]
      rw [recipVec3D_def, norm_sq_vec3]
      simp only [Int.cast_zero, mul_zero, zero_div, zero_pow two_ne_zero, zero_add]
      field_simp [hα.ne', hLz.ne']
      ring
    have hexp_k : -‖k‖ ^ 2 / (4 * α ^ 2) = -((nz.1 : ℝ) * ξ) ^ 2 := by
      rw [hk_sq]; field_simp [hα.ne']
    have hphase : ∀ i j, 2 * α * (coordZ (r i) - coordZ (r j)) * (nz.1 : ℝ) * ξ =
        ⟪k, r i - r j⟫ := by
      intro i j
      dsimp [k, ξ]
      rw [inner_eq_coord]
      simp only [coordX_recipVec3D, coordY_recipVec3D, coordZ_recipVec3D, coordZ_sub,
        Int.cast_zero, mul_zero, zero_div, zero_mul, zero_add]
      field_simp [hα.ne', hLz.ne']
    have hnz_ne : ((nz.1 : ℝ) * ξ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero (Int.cast_ne_zero.mpr nz.2) hξ.ne')
    dsimp only [term_nz]
    simp_rw [hphase]
    change (1 / (2 * α * Lx * Ly)) * _ =
      (2 * π / (Lx * Ly * Lz)) *
        (Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 * ‖structureFactor k q r‖ ^ 2)
    rw [norm_sq_structureFactor k q r, hexp_k, hk_sq]
    have hfac : (∑ i, ∑ j, q i * q j *
        (ξ * (Real.exp (-((nz.1 : ℝ) * ξ) ^ 2) / ((nz.1 : ℝ) * ξ) ^ 2 *
          Real.cos ⟪k, r i - r j⟫))) =
        (ξ * (Real.exp (-((nz.1 : ℝ) * ξ) ^ 2) / ((nz.1 : ℝ) * ξ) ^ 2)) *
          (∑ i, ∑ j, q i * q j * Real.cos ⟪k, r i - r j⟫) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfac]
    dsimp [ξ]
    field_simp [hLx.ne', hLy.ne', hLz.ne', hα.ne', hnz_ne]
    ring
  -- 3. Residue term limit -> `ibcEnergy`:
  have hlim_res : Tendsto (fun m : ℕ ↦
      (1 / (2 * α * Lx * Ly)) * ∑ i, ∑ j, q i * q j *
        trapezoidalResidueTerm ξ (ωseq m) (2 * α * (coordZ (r i) - coordZ (r j))))
      atTop (𝓝 (ibcEnergy Lx Ly Lz q r)) := by
    have hrew_res : ∀ m : ℕ,
        (∑ i, ∑ j, q i * q j *
          trapezoidalResidueTerm ξ (ωseq m) (2 * α * (coordZ (r i) - coordZ (r j)))) =
        ∑ i, ∑ j, q i * q j *
          (π *
            (((Real.exp ((α * (coordZ (r i) - coordZ (r j))) * ωseq m) -
                Real.exp (-(α * (coordZ (r i) - coordZ (r j))) * ωseq m)) / ωseq m) ^ 2) *
            ((1 - Real.exp (2 * α * Lz * ωseq m)) / ωseq m)⁻¹) := by
      intro m
      have hω0 : ωseq m ≠ 0 := (hω_pos m).ne'
      have hexp_Lz : 2 * π * ωseq m / ξ = 2 * α * Lz * ωseq m := by
        dsimp [ξ]; field_simp [hα.ne', hLz.ne', pi_pos.ne']
      have hden_ne : 1 - Real.exp (2 * α * Lz * ωseq m) ≠ 0 := by
        have : 1 < Real.exp (2 * α * Lz * ωseq m) :=
          Real.one_lt_exp_iff.mpr (mul_pos (by positivity) (hω_pos m))
        linarith
      have h0m := hqq_const ((π / ωseq m) * (2 / (1 - Real.exp (2 * α * Lz * ωseq m))))
      have hterm_m : ∀ i j,
          trapezoidalResidueTerm ξ (ωseq m) (2 * α * (coordZ (r i) - coordZ (r j))) =
            (π / ωseq m) * (2 / (1 - Real.exp (2 * α * Lz * ωseq m))) +
            π * (((Real.exp ((α * (coordZ (r i) - coordZ (r j))) * ωseq m) -
                Real.exp (-(α * (coordZ (r i) - coordZ (r j))) * ωseq m)) / ωseq m) ^ 2) *
              ((1 - Real.exp (2 * α * Lz * ωseq m)) / ωseq m)⁻¹ := by
        intro i j
        rw [trapezoidalResidueTerm_def, hexp_Lz]
        let z := coordZ (r i) - coordZ (r j)
        have hsq_exp : (Real.exp ((α * z) * ωseq m) - Real.exp (-(α * z) * ωseq m)) ^ 2 =
            Real.exp (-ωseq m * (2 * α * z)) + Real.exp (ωseq m * (2 * α * z)) - 2 := by
          have e1 : Real.exp ((α * z) * ωseq m) ^ 2 = Real.exp (ωseq m * (2 * α * z)) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          have e2 : Real.exp (-(α * z) * ωseq m) ^ 2 = Real.exp (-ωseq m * (2 * α * z)) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          have e3 : Real.exp ((α * z) * ωseq m) * Real.exp (-(α * z) * ωseq m) = 1 := by
            rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
          nlinarith
        change (π / ωseq m) * ((Real.exp (-ωseq m * (2 * α * z)) +
          Real.exp (ωseq m * (2 * α * z))) / (1 - Real.exp (2 * α * Lz * ωseq m))) =
          (π / ωseq m) * (2 / (1 - Real.exp (2 * α * Lz * ωseq m))) +
          π * (((Real.exp ((α * z) * ωseq m) - Real.exp (-(α * z) * ωseq m)) / ωseq m) ^ 2) *
            ((1 - Real.exp (2 * α * Lz * ωseq m)) / ωseq m)⁻¹
        rw [div_pow, hsq_exp, inv_div]
        field_simp [hω0, hden_ne]
        ring
      simp_rw [hterm_m, mul_add, Finset.sum_add_distrib, h0m, zero_add]
    simp_rw [hrew_res]
    have hden_lim : Tendsto (fun m : ℕ ↦ ((1 - Real.exp (2 * α * Lz * ωseq m)) / ωseq m)⁻¹)
        atTop (𝓝 ((-2 * α * Lz)⁻¹)) := by
      let gd : ℝ → ℝ := fun ω ↦ 1 - Real.exp (2 * α * Lz * ω)
      have hgd0 : gd 0 = 0 := by simp [gd]
      have hgd_d : HasDerivAt gd (-2 * α * Lz) 0 := by
        have hc := (((hasDerivAt_id (0 : ℝ)).const_mul (2 * α * Lz)).exp).const_sub 1
        refine hc.congr_deriv ?_
        simp
      have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hgd_d).comp hω_nhdsNe
      have hs' : Tendsto (fun m : ℕ ↦ (1 - Real.exp (2 * α * Lz * ωseq m)) / ωseq m) atTop
          (𝓝 (-2 * α * Lz)) :=
        hs.congr fun m ↦ by
          dsimp only [Function.comp_apply]
          rw [hgd0, sub_zero, zero_add]
          dsimp [gd]
          rw [div_eq_inv_mul]
      exact hs'.inv₀ (by nlinarith)
    have hsum_lim : Tendsto (fun m : ℕ ↦ ∑ i, ∑ j, q i * q j *
        (π * (((Real.exp ((α * (coordZ (r i) - coordZ (r j))) * ωseq m) -
            Real.exp (-(α * (coordZ (r i) - coordZ (r j))) * ωseq m)) / ωseq m) ^ 2) *
          ((1 - Real.exp (2 * α * Lz * ωseq m)) / ωseq m)⁻¹)) atTop
        (𝓝 (∑ i, ∑ j, q i * q j *
          (π * (2 * α * (coordZ (r i) - coordZ (r j))) ^ 2 * (-2 * α * Lz)⁻¹))) := by
      refine tendsto_sum_finset _ fun i _ ↦ tendsto_sum_finset _ fun j _ ↦ ?_
      let c := α * (coordZ (r i) - coordZ (r j))
      let gn : ℝ → ℝ := fun ω ↦ Real.exp (c * ω) - Real.exp (-c * ω)
      have hgn0 : gn 0 = 0 := by simp [gn]
      have hgn_d : HasDerivAt gn (2 * c) 0 := by
        have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul c).exp
        have h2 := ((hasDerivAt_id (0 : ℝ)).const_mul (-c)).exp
        refine (h1.sub h2).congr_deriv ?_
        simp; ring
      have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hgn_d).comp hω_nhdsNe
      have hs' : Tendsto (fun m : ℕ ↦ (Real.exp (c * ωseq m) - Real.exp (-c * ωseq m)) / ωseq m)
          atTop (𝓝 (2 * c)) :=
        hs.congr fun m ↦ by
          dsimp only [Function.comp_apply]
          rw [hgn0, sub_zero, zero_add]
          dsimp [gn]
          rw [div_eq_inv_mul]
      have hsq_lim := (hs'.pow 2).const_mul π
      have hprod := (hsq_lim.mul hden_lim).const_mul (q i * q j)
      suffices heq : q i * q j * (π * (2 * c) ^ 2 * (-2 * α * Lz)⁻¹) =
          q i * q j * (π * (2 * α * (coordZ (r i) - coordZ (r j))) ^ 2 * (-2 * α * Lz)⁻¹) from
        heq ▸ hprod.congr (fun _ ↦ rfl)
      dsimp [c]; ring
    suffices heq : (1 / (2 * α * Lx * Ly)) * (∑ i, ∑ j, q i * q j *
        (π * (2 * α * (coordZ (r i) - coordZ (r j))) ^ 2 * (-2 * α * Lz)⁻¹)) =
        ibcEnergy Lx Ly Lz q r from heq ▸ hsum_lim.const_mul (1 / (2 * α * Lx * Ly))
    -- Simplify quadratic vertical moment sum to `ibcEnergy`:
    have hquad : (∑ i, ∑ j, q i * q j * (coordZ (r i) - coordZ (r j)) ^ 2) =
        -2 * (∑ i, q i * coordZ (r i)) ^ 2 := by
      have hexp_sq : ∀ i j : Fin N,
          q i * q j * (coordZ (r i) - coordZ (r j)) ^ 2 =
            (q i * coordZ (r i) ^ 2) * q j + q i * (q j * coordZ (r j) ^ 2) -
              2 * ((q i * coordZ (r i)) * (q j * coordZ (r j))) := fun _ _ ↦ by ring
      simp_rw [hexp_sq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have ht1 : (∑ i, ∑ j, (q i * coordZ (r i) ^ 2) * q j) = 0 := by
        simp_rw [← Finset.mul_sum, hq0, mul_zero, Finset.sum_const_zero]
      have ht2 : (∑ i, ∑ j, q i * (q j * coordZ (r j) ^ 2)) = 0 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hq0, zero_mul]
      have ht3 : (∑ i, ∑ j, 2 * ((q i * coordZ (r i)) * (q j * coordZ (r j)))) =
          2 * (∑ i, q i * coordZ (r i)) ^ 2 := by
        simp_rw [← Finset.mul_sum]
        congr 1
        rw [← Finset.sum_mul]
        ring
      rw [ht1, ht2, ht3]
      ring
    have hrew_sum : (∑ i, ∑ j, q i * q j *
        (π * (2 * α * (coordZ (r i) - coordZ (r j))) ^ 2 * (-2 * α * Lz)⁻¹)) =
        (π * 4 * α ^ 2 * (-2 * α * Lz)⁻¹) *
          ∑ i, ∑ j, q i * q j * (coordZ (r i) - coordZ (r j)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew_sum, hquad, ibcEnergy_def]
    field_simp [hα.ne', hLx.ne', hLy.ne', hLz.ne']
    ring
  -- Combine the 3 limits via `trapezoidalErrTerm = target - inf - res`:
  have hcomb := (hlim_target.sub hlim_inf).sub hlim_res
  rw [← ewaldZeroModeQuadErr_def] at hcomb
  refine hcomb.congr fun m ↦ ?_
  dsimp only [ωseq, ξ]
  simp_rw [trapezoidalErrTerm_def, trapezoidalLimitRemainder_def, map_sub, RCLike.re_eq_complex_re,
    Complex.ofReal_re, mul_sub, Finset.sum_sub_distrib, mul_sub]

/-- Quantitative exponential bound on $|U_{\mathrm{err}}|$ for $\alpha (L_z - H) \ge 1$ under total
charge neutrality and closed-slab confinement (`\label{eq::ELCerr}`, `new.tex:333`). -/
theorem abs_ewaldReformulationErr_le {Lx Ly Lz H α : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hα : 0 < α) (hH : 0 ≤ H) (hDLz : 1 ≤ α * (Lz - H))
    {N : ℕ} {q : Fin N → ℝ} (hq : IsChargeNeutral q)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hr : InClosedSlab H r) :
    |ewaldReformulationErr Lx Ly Lz α q r| ≤
      ((1 / (2 * α * Lx * Ly)) * (∑ i, |q i|) ^ 2 *
        (8 * α * π * (Real.exp 1 + 1) *
          (∑' n : {n : ℤ × ℤ // n ≠ 0},
            Real.exp (-(1 / (2 * α)) * ‖recipVec2D Lx Ly n.1‖) / ‖recipVec2D Lx Ly n.1‖) +
          16 * π)) *
      Real.exp (-α ^ 2 * (Lz - H) ^ 2) := by
  have hLz_sub : 0 < Lz - H := pos_of_mul_pos_right (zero_lt_one.trans_le hDLz) hα.le
  have hLz : 0 < Lz := by linarith
  let ξ : ℝ := π / (α * Lz)
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  let D0 : ℝ := α * (Lz - H)
  have hD0_sq : 1 ≤ D0 ^ 2 := by nlinarith
  have hden_ge : 1 / 2 ≤ 1 - Real.exp (-D0 ^ 2) := by
    have he : Real.exp (-D0 ^ 2) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have he1 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by positivity), inv_div, div_one]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    linarith
  have hfrac_D : ∀ {D : ℝ}, D0 ≤ D →
      Real.exp (-D ^ 2) / (1 - Real.exp (-D ^ 2)) ≤ 2 * Real.exp (-D0 ^ 2) := by
    intro D hDD0
    have hsq : D0 ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith) hDD0 2
    have he : Real.exp (-D ^ 2) ≤ Real.exp (-D0 ^ 2) := Real.exp_le_exp.mpr (by linarith)
    have hdenD : 1 / 2 ≤ 1 - Real.exp (-D ^ 2) := by linarith
    calc
      Real.exp (-D ^ 2) / (1 - Real.exp (-D ^ 2))
          ≤ Real.exp (-D0 ^ 2) / (1 / 2) :=
            div_le_div₀ (Real.exp_pos _).le he (by positivity) hdenD
      _ = 2 * Real.exp (-D0 ^ 2) := by ring
  -- 1. Bound `|ewaldZeroModeQuadErr|` via `tendsto_zeroMode_trapezoidalErrTerm` + `le_of_tendsto`:
  have hzero_le : |ewaldZeroModeQuadErr Lx Ly Lz α q r| ≤
      (1 / (2 * α * Lx * Ly)) * (∑ i, |q i|) ^ 2 * (16 * π) * Real.exp (-D0 ^ 2) := by
    have htend := (tendsto_zeroMode_trapezoidalErrTerm hLx hLy hLz hα hq r).abs
    refine le_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop 1] with m hm1
    have hω_pos : 0 < (1 / ((m : ℝ) + 1)) := by positivity
    have hω_le1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      linarith
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * α * Lx * Ly))]
    have hij_bd : ∀ i j : Fin N,
        |RCLike.re (trapezoidalErrTerm ξ (1 / ((m : ℝ) + 1))
            (2 * α * (coordZ (r i) - coordZ (r j))))| ≤
          16 * π * Real.exp (-D0 ^ 2) := by
      intro i j
      let z := coordZ (r i) - coordZ (r j)
      have hzH : |z| ≤ H := abs_coordZ_sub_le hr i j
      let Dij : ℝ := π / ξ - |2 * α * z| / 2
      have hDij_eq : Dij = α * (Lz - |z|) := by
        dsimp [Dij, ξ]
        rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hα]
        field_simp [hα.ne', hLz.ne', pi_pos.ne']
      have hDij_ge : D0 ≤ Dij := by
        rw [hDij_eq]; dsimp [D0]; exact mul_le_mul_of_nonneg_left (by linarith) hα.le
      have hDij_pos : 0 < Dij := (zero_lt_one.trans_le hDLz).trans_le hDij_ge
      have hω_min : 1 / ((m : ℝ) + 1) ≤ min 1 Dij :=
        le_min hω_le1 (hω_le1.trans (hDLz.trans hDij_ge))
      have hbd := norm_trapezoidalErrTerm_le_uniform_small_a hξ hω_pos hDij_pos hω_min
      calc
        |RCLike.re (trapezoidalErrTerm ξ (1 / ((m : ℝ) + 1)) (2 * α * z))|
            ≤ ‖trapezoidalErrTerm ξ (1 / ((m : ℝ) + 1)) (2 * α * z)‖ := by
              simpa only [RCLike.re_eq_complex_re] using Complex.abs_re_le_norm _
        _ ≤ 8 * π * (Real.exp (-Dij ^ 2) / (1 - Real.exp (-Dij ^ 2))) := hbd
        _ ≤ 8 * π * (2 * Real.exp (-D0 ^ 2)) :=
              mul_le_mul_of_nonneg_left (hfrac_D hDij_ge) (by positivity)
        _ = 16 * π * Real.exp (-D0 ^ 2) := by ring
    calc
      (1 / (2 * α * Lx * Ly)) * |∑ i, ∑ j, q i * q j *
          RCLike.re (trapezoidalErrTerm ξ (1 / ((m : ℝ) + 1))
            (2 * α * (coordZ (r i) - coordZ (r j))))|
          ≤ (1 / (2 * α * Lx * Ly)) *
              ∑ i, ∑ j, |q i| * |q j| * (16 * π * Real.exp (-D0 ^ 2)) := by
            gcongr
            refine (Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _).trans ?_)
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left (hij_bd i j) (by positivity)
      _ = (1 / (2 * α * Lx * Ly)) * (∑ i, |q i|) ^ 2 * (16 * π) * Real.exp (-D0 ^ 2) := by
            simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
            ring
  -- 2. Bound `|ewaldNonzeroModeQuadErr|`:
  let S_h : ℝ := ∑' n : {n : ℤ × ℤ // n ≠ 0},
    Real.exp (-(1 / (2 * α)) * ‖recipVec2D Lx Ly n.1‖) / ‖recipVec2D Lx Ly n.1‖
  have hs_Sh : Summable (fun n : {n : ℤ × ℤ // n ≠ 0} ↦
      Real.exp (-(1 / (2 * α)) * ‖recipVec2D Lx Ly n.1‖) / ‖recipVec2D Lx Ly n.1‖) :=
    summable_exp_neg_mul_recipVec2D_div_norm hLx hLy (by positivity)
  have hnonzero_le : |ewaldNonzeroModeQuadErr Lx Ly Lz α q r| ≤
      (1 / (2 * α * Lx * Ly)) * (∑ i, |q i|) ^ 2 *
        (8 * α * π * (Real.exp 1 + 1) * S_h) * Real.exp (-D0 ^ 2) := by
    rw [ewaldNonzeroModeQuadErr_def, abs_mul, abs_of_pos (by positivity)]
    have hij_bd : ∀ i j : Fin N,
        |∑' n : {n : ℤ × ℤ // n ≠ 0},
            let h := recipVec2D Lx Ly n.1
            RCLike.re (Complex.exp (Complex.I * (⟪h, r i - r j⟫ : ℂ)) *
              trapezoidalErrTerm ξ (‖h‖ / (2 * α)) (2 * α * (coordZ (r i) - coordZ (r j))))| ≤
          (8 * α * π * (Real.exp 1 + 1) * S_h) * Real.exp (-D0 ^ 2) := by
      intro i j
      let z := coordZ (r i) - coordZ (r j)
      have hzH : |z| ≤ H := abs_coordZ_sub_le hr i j
      have hzLz : |z| < Lz := by linarith
      let Dij : ℝ := π / ξ - |2 * α * z| / 2
      have hDij_eq : Dij = α * (Lz - |z|) := by
        dsimp [Dij, ξ]
        rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hα]
        field_simp [hα.ne', hLz.ne', pi_pos.ne']
      have hDij_ge : D0 ≤ Dij := by
        rw [hDij_eq]; dsimp [D0]; exact mul_le_mul_of_nonneg_left (by linarith) hα.le
      have hDij_1 : 1 ≤ Dij := hDLz.trans hDij_ge
      have hDij_pos : 0 < Dij := zero_lt_one.trans_le hDij_1
      have hs_ij := summable_nonzero_quad_err_modes hLx hLy hα hzLz (r i - r j)
      have hmode_le : ∀ n : {n : ℤ × ℤ // n ≠ 0},
          |RCLike.re (Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, r i - r j⟫ : ℂ)) *
              trapezoidalErrTerm ξ (‖recipVec2D Lx Ly n.1‖ / (2 * α)) (2 * α * z))| ≤
            (8 * α * π * (Real.exp 1 + 1) * Real.exp (-D0 ^ 2)) *
              (Real.exp (-(1 / (2 * α)) * ‖recipVec2D Lx Ly n.1‖) /
                ‖recipVec2D Lx Ly n.1‖) := by
        intro n
        let h := ‖recipVec2D Lx Ly n.1‖
        have hh : 0 < h := recipVec2D_norm_pos hLx hLy n.2
        have ha : 0 < h / (2 * α) := by positivity
        have hbd := norm_trapezoidalErrTerm_le hξ ha hDij_pos
        have hce : ‖Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, r i - r j⟫ : ℂ))‖ = 1 := by
          rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
        have hre_le :
            |RCLike.re (Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, r i - r j⟫ : ℂ)) *
            trapezoidalErrTerm ξ (h / (2 * α)) (2 * α * z))| ≤
            ‖trapezoidalErrTerm ξ (h / (2 * α)) (2 * α * z)‖ := by
          calc
            _ ≤ ‖Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, r i - r j⟫ : ℂ)) *
                  trapezoidalErrTerm ξ (h / (2 * α)) (2 * α * z)‖ := by
                  simpa only [RCLike.re_eq_complex_re] using Complex.abs_re_le_norm _
            _ = _ := by rw [norm_mul, hce, one_mul]
        have hexp1 : Real.exp (-(h / (2 * α)) ^ 2) ≤
            Real.exp 1 * Real.exp (-(1 / (2 * α)) * h) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr
            (by nlinarith [sq_nonneg (h / (2 * α) - 1 / 2),
              show (1 / (2 * α)) * h = h / (2 * α) by ring])
        have hexp2 : Real.exp (-(h / (2 * α)) * Dij) ≤ Real.exp (-(1 / (2 * α)) * h) :=
          Real.exp_le_exp.mpr
            (by nlinarith [mul_le_mul_of_nonneg_left hDij_1 ha.le,
              show (1 / (2 * α)) * h = h / (2 * α) by ring])
        have hden_Dij : 0 ≤ 1 - Real.exp (-Dij ^ 2) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
        calc
          |RCLike.re (Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, r i - r j⟫ : ℂ)) *
              trapezoidalErrTerm ξ (h / (2 * α)) (2 * α * z))|
              ≤ (π / (h / (2 * α))) *
                  (2 * Real.exp (-(h / (2 * α)) ^ 2) + 2 * Real.exp (-(h / (2 * α)) * Dij)) *
                  (Real.exp (-Dij ^ 2) / (1 - Real.exp (-Dij ^ 2))) := hre_le.trans hbd
          _ ≤ (π / (h / (2 * α))) *
                (2 * (Real.exp 1 * Real.exp (-(1 / (2 * α)) * h)) +
                  2 * Real.exp (-(1 / (2 * α)) * h)) *
                (2 * Real.exp (-D0 ^ 2)) := by
                have hp1 : 0 ≤ π / (h / (2 * α)) := by positivity
                exact mul_le_mul
                  (mul_le_mul_of_nonneg_left (by linarith) hp1)
                  (hfrac_D hDij_ge) (div_nonneg (Real.exp_pos _).le hden_Dij) (by positivity)
          _ = (8 * α * π * (Real.exp 1 + 1) * Real.exp (-D0 ^ 2)) *
                (Real.exp (-(1 / (2 * α)) * h) / h) := by
                field_simp [hα.ne', hh.ne']; ring
      calc
        |∑' n : {n : ℤ × ℤ // n ≠ 0}, _|
            ≤ ∑' n : {n : ℤ × ℤ // n ≠ 0},
                |RCLike.re (Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, r i - r j⟫ : ℂ)) *
                  trapezoidalErrTerm ξ (‖recipVec2D Lx Ly n.1‖ / (2 * α)) (2 * α * z))| := by
              simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_ij.norm
        _ ≤ ∑' n : {n : ℤ × ℤ // n ≠ 0},
              (8 * α * π * (Real.exp 1 + 1) * Real.exp (-D0 ^ 2)) *
                (Real.exp (-(1 / (2 * α)) * ‖recipVec2D Lx Ly n.1‖) /
                  ‖recipVec2D Lx Ly n.1‖) :=
              Summable.tsum_le_tsum hmode_le hs_ij.abs (hs_Sh.mul_left _)
        _ = (8 * α * π * (Real.exp 1 + 1) * S_h) * Real.exp (-D0 ^ 2) := by
              rw [tsum_mul_left]; dsimp [S_h]; ring
    calc
      (1 / (2 * α * Lx * Ly)) * |∑ i, ∑ j, q i * q j * _|
          ≤ (1 / (2 * α * Lx * Ly)) *
              ∑ i, ∑ j, |q i| * |q j| *
                ((8 * α * π * (Real.exp 1 + 1) * S_h) * Real.exp (-D0 ^ 2)) := by
            gcongr
            refine (Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _).trans ?_)
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left (hij_bd i j) (by positivity)
      _ = (1 / (2 * α * Lx * Ly)) * (∑ i, |q i|) ^ 2 *
            (8 * α * π * (Real.exp 1 + 1) * S_h) * Real.exp (-D0 ^ 2) := by
            simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
            ring
  -- Combine `hnonzero_le` and `hzero_le`:
  rw [ewaldReformulationErr_def]
  have hD0_rew : -D0 ^ 2 = -α ^ 2 * (Lz - H) ^ 2 := by dsimp [D0]; ring
  rw [hD0_rew] at hnonzero_le hzero_le
  calc
    |ewaldNonzeroModeQuadErr Lx Ly Lz α q r + ewaldZeroModeQuadErr Lx Ly Lz α q r|
        ≤ |ewaldNonzeroModeQuadErr Lx Ly Lz α q r| + |ewaldZeroModeQuadErr Lx Ly Lz α q r| :=
          abs_add_le _ _
    _ ≤ (1 / (2 * α * Lx * Ly)) * (∑ i, |q i|) ^ 2 *
          (8 * α * π * (Real.exp 1 + 1) * S_h) * Real.exp (-α ^ 2 * (Lz - H) ^ 2) +
        (1 / (2 * α * Lx * Ly)) * (∑ i, |q i|) ^ 2 * (16 * π) *
          Real.exp (-α ^ 2 * (Lz - H) ^ 2) := add_le_add hnonzero_le hzero_le
    _ = ((1 / (2 * α * Lx * Ly)) * (∑ i, |q i|) ^ 2 *
          (8 * α * π * (Real.exp 1 + 1) * S_h + 16 * π)) *
        Real.exp (-α ^ 2 * (Lz - H) ^ 2) := by ring

/-- Spectral decay rate $|U_{\mathrm{err}}| = \mathcal{O}(e^{-\alpha^2 (L_z - H)^2})$ as
$L_z \to \infty$ (`\label{eq::ELCerr}`, `new.tex:333`). -/
theorem ewaldReformulationErr_isBigO {Lx Ly H α : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hα : 0 < α)
    {N : ℕ} {q : Fin N → ℝ} (hq : IsChargeNeutral q)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hr : InClosedSlab H r) :
    (fun Lz : ℝ ↦ ewaldReformulationErr Lx Ly Lz α q r) =O[atTop]
      (fun Lz : ℝ ↦ Real.exp (-α ^ 2 * (Lz - H) ^ 2)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · refine IsBigO.of_bound 0 (Eventually.of_forall fun Lz ↦ ?_)
    simp [ewaldReformulationErr_def, ewaldNonzeroModeQuadErr_def, ewaldZeroModeQuadErr_def,
      ewald2DZeroMode_def, ewald3DZeroXYModes_def, structureFactor_def, ibcEnergy_def]
  have hH : 0 ≤ H := by
    have h0 := (inClosedSlab_iff H r).mp hr ⟨0, hN_pos⟩
    linarith
  rw [isBigO_iff]
  refine ⟨(1 / (2 * α * Lx * Ly)) * (∑ i, |q i|) ^ 2 *
    (8 * α * π * (Real.exp 1 + 1) *
      (∑' n : {n : ℤ × ℤ // n ≠ 0},
        Real.exp (-(1 / (2 * α)) * ‖recipVec2D Lx Ly n.1‖) / ‖recipVec2D Lx Ly n.1‖) +
      16 * π), ?_⟩
  filter_upwards [eventually_ge_atTop (H + 1 / α)] with Lz hLz
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hDLz : 1 ≤ α * (Lz - H) := by
    have : 1 / α ≤ Lz - H := by linarith
    have hm := mul_le_mul_of_nonneg_left this hα.le
    rwa [mul_one_div_cancel hα.ne'] at hm
  exact abs_ewaldReformulationErr_le hLx hLy hα hH hDLz hq hr

/-! ### 6. Theorem 2.1 and Remark 2.2 -/

/-- **Theorem 2.1** (`\label{thm::err}`, `new.tex:319--336`, Ewald2D reformulation and spectral
error estimate on the closed slab $[0, H]$): for $L_x, L_y, \alpha > 0$, charge-neutral $q$, and
$r$ confined to $[0, H]$:
1. For every $L_z > H$, $U_{\mathrm{Fourier}}(\Omega_{\mathrm{Q2D}}) =
   U_{\mathrm{Fourier}}(\Omega_{\mathrm{3D}}) + U_{\mathrm{IBC}} + U_{\mathrm{ELC}} +
   U_{\mathrm{err}}$.
2. As $L_z \to \infty$, $|U_{\mathrm{ELC}}| = \mathcal{O}(e^{-2\pi(L_z - H) / \max(L_x, L_y)})$
   and $|U_{\mathrm{err}}| = \mathcal{O}(e^{-\alpha^2 (L_z - H)^2})$. -/
theorem thm_err_ewald2d_reformulation {Lx Ly H α : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hα : 0 < α)
    {N : ℕ} {q : Fin N → ℝ} (hq : IsChargeNeutral q)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hr : InClosedSlab H r) :
    (∀ Lz : ℝ, H < Lz →
      ewald2DFourier Lx Ly α q r =
        ewald3DFourier Lx Ly Lz α q r + ibcEnergy Lx Ly Lz q r +
          elcEnergy Lx Ly Lz q r + ewaldReformulationErr Lx Ly Lz α q r) ∧
    ((fun Lz : ℝ ↦ elcEnergy Lx Ly Lz q r) =O[atTop]
      (fun Lz : ℝ ↦ Real.exp (-2 * π * (Lz - H) / max Lx Ly))) ∧
    ((fun Lz : ℝ ↦ ewaldReformulationErr Lx Ly Lz α q r) =O[atTop]
      (fun Lz : ℝ ↦ Real.exp (-α ^ 2 * (Lz - H) ^ 2))) :=
  ⟨fun _ hLz ↦ ewald2DFourier_eq_ewald3D_add_corrections hLx hLy hα hLz q hr,
    elcEnergy_isBigO hLx hLy q hr,
    ewaldReformulationErr_isBigO hLx hLy hα hq hr⟩

/-- Open-slab variant of Theorem 2.1 (`new.tex:320`): when particles are strictly inside the open
slab $z_i \in (0, H)$ (`InOpenSlab H r`) with $N \ge 1$, the exact decomposition Eq. (2.14) holds
for all $L_z \ge H$ including $L_z = H$, because $\max_{i,j} |z_i - z_j| < H \le L_z$. -/
theorem thm_err_ewald2d_open_slab {Lx Ly Lz H α : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hα : 0 < α)
    (hLz : H ≤ Lz) {N : ℕ} (q : Fin N → ℝ)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hr : InOpenSlab H r) :
    ewald2DFourier Lx Ly α q r =
      ewald3DFourier Lx Ly Lz α q r + ibcEnergy Lx Ly Lz q r +
        elcEnergy Lx Ly Lz q r + ewaldReformulationErr Lx Ly Lz α q r := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp [ewald2DFourier_def, ewald2DZeroMode_def, ewald3DFourier_def, structureFactor_def,
      ibcEnergy_def, elcEnergy_def, ewaldReformulationErr_def, ewaldNonzeroModeQuadErr_def,
      ewaldZeroModeQuadErr_def, ewald3DZeroXYModes_def]
  · have hr' := (inOpenSlab_iff H r).mp hr
    let zmax : ℝ := Finset.univ.sup' ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩ (fun i ↦ coordZ (r i))
    have hzmax_lt : zmax < H :=
      (Finset.sup'_lt_iff _).mpr fun i _ ↦ (hr' i).2
    -- Since `zmax < H ≤ Lz` and `0 ≤ coordZ (r i) ≤ zmax`, apply the closed-slab theorem at `zmax`:
    have hr_zmax : InClosedSlab zmax r := by
      rw [inClosedSlab_iff]
      exact fun i ↦ ⟨(hr' i).1.le, Finset.le_sup' (fun j ↦ coordZ (r j)) (Finset.mem_univ i)⟩
    exact ewald2DFourier_eq_ewald3D_add_corrections hLx hLy hα (hzmax_lt.trans_le hLz) q hr_zmax

/-- **Remark 2.2** (`new.tex:358--362`, Eq. 2.19): for $L_x, L_y, \alpha > 0$, $L_z \ge H$, and any
tolerance $\varepsilon \in (0, 1]$, both asymptotic decay factors in Eq. (2.16) are bounded by
$\varepsilon$ if and only if the vacuum-padded period $L_z$ satisfies
$L_z \ge H + \max\bigl(\frac{\max(L_x, L_y)}{2\pi} \log(1/\varepsilon),\;
\frac{1}{\alpha}\sqrt{\log(1/\varepsilon)}\bigr)$. -/
theorem vacuum_layer_rate_le_iff {Lx Ly Lz H α ε : ℝ} (hLx : 0 < Lx) (_hLy : 0 < Ly)
    (hα : 0 < α) (hLz : H ≤ Lz) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (Real.exp (-2 * π * (Lz - H) / max Lx Ly) ≤ ε ∧
      Real.exp (-α ^ 2 * (Lz - H) ^ 2) ≤ ε) ↔
    H + max ((max Lx Ly / (2 * π)) * Real.log (1 / ε))
        ((1 / α) * √(Real.log (1 / ε))) ≤ Lz := by
  have hmax : 0 < max Lx Ly := lt_max_of_lt_left hLx
  have hlog_inv : Real.log (1 / ε) = -Real.log ε := by
    rw [one_div, Real.log_inv]
  have hlog_nn : 0 ≤ Real.log (1 / ε) := by
    rw [hlog_inv]
    linarith [Real.log_nonpos hε0.le hε1]
  have hexp_eps : ∀ x : ℝ, Real.exp x ≤ ε ↔ x ≤ Real.log ε := fun x ↦ by
    conv_lhs => rw [← Real.exp_log hε0]
    exact Real.exp_le_exp
  rw [hexp_eps, hexp_eps]
  have h1_iff : -2 * π * (Lz - H) / max Lx Ly ≤ Real.log ε ↔
      (max Lx Ly / (2 * π)) * Real.log (1 / ε) ≤ Lz - H := by
    rw [hlog_inv, div_le_iff₀ hmax]
    constructor <;> intro h
    · have hm := mul_le_mul_of_nonneg_left (neg_le_neg h) (by positivity : 0 ≤ 1 / (2 * π))
      have hsimp : (1 / (2 * π)) * -(-2 * π * (Lz - H)) = Lz - H := by
        field_simp [pi_pos.ne']
      have hrhs : (1 / (2 * π)) * -(Real.log ε * max Lx Ly) =
          (max Lx Ly / (2 * π)) * -Real.log ε := by ring
      linarith
    · have hm := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * π)
      have hsimp : (2 * π) * ((max Lx Ly / (2 * π)) * -Real.log ε) = -Real.log ε * max Lx Ly := by
        field_simp [pi_pos.ne']
      linarith
  have h2_iff : -α ^ 2 * (Lz - H) ^ 2 ≤ Real.log ε ↔
      (1 / α) * √(Real.log (1 / ε)) ≤ Lz - H := by
    rw [hlog_inv]
    have hd_nn : 0 ≤ Lz - H := sub_nonneg.mpr hLz
    have ha_nn : 0 ≤ α * (Lz - H) := mul_nonneg hα.le hd_nn
    constructor <;> intro h
    · have hsq : -Real.log ε ≤ (α * (Lz - H)) ^ 2 := by nlinarith
      have hrt : √(-Real.log ε) ≤ α * (Lz - H) :=
        (Real.sqrt_le_iff).mpr ⟨ha_nn, hsq⟩
      have hm := mul_le_mul_of_nonneg_left hrt (by positivity : 0 ≤ 1 / α)
      have hsimp : (1 / α) * (α * (Lz - H)) = Lz - H := by field_simp [hα.ne']
      linarith
    · have hm := mul_le_mul_of_nonneg_left h hα.le
      have hsimp : α * ((1 / α) * √(-Real.log ε)) = √(-Real.log ε) := by field_simp [hα.ne']
      rw [hsimp] at hm
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hm 2
      rw [Real.sq_sqrt (by rwa [← hlog_inv])] at hsq
      nlinarith
  rw [h1_iff, h2_iff, ← max_le_iff]
  constructor <;> intro h <;> linarith

end Papers.arxiv_2405_06333

end

end
