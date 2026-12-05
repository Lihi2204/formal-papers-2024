module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yekun Ke, Xiaoyu Li, Yingyu Liang, Zhenmei
   Shi, Zhao Song, "Advancing the Understanding of Fixed Point Iterations in Deep Neural
   Networks: A Detailed Analytical Study", arXiv:2410.11279 (v1),
   https://arxiv.org/abs/2410.11279. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11279.LoopedNN

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Formalization Notes Counterexamples for Looped Neural Networks

Formalizes explicit counterexamples on genuine Euclidean, scalar, and looped neural network
carriers witnessing missing hypotheses and constant discrepancies in `arXiv:2410.11279v1`.

## Main declarations

- `Papers.«arxiv-2410.11279».erratum_general_theorem_missing_bias`:
  1D looped neural network counterexample showing that omitting the bias vector `b` in the
  derivative bound `|g'((W *ᵥ x) j + b j)| * ∑ k, |W j k| ≤ K` allows an everywhere
  differentiable self-map of `[0, 1]` with an unstable fixed point at `1 / 2`.
- `Papers.«arxiv-2410.11279».erratum_disconnected_closed_domain`:
  two-interval closed non-convex domain `[0, 1] ∪ [2, 3]` with a locally constant self-map having
  zero derivative everywhere on `D` and no fixed point.
- `Papers.«arxiv-2410.11279».erratum_robust_scalar_iterate_leaves_domain`:
  closed convex interval `[0, 1]` with an everywhere differentiable contraction `f` (`K = 0`) and
  arbitrarily small perturbation `h(x) = -1 / m` (`m > 0`) violating the two-step robustness bound
  when `f x + h x ∈ D` is omitted.
- `Papers.«arxiv-2410.11279».erratum_poly_derivative_and_decoupled_point`,
  `Papers.«arxiv-2410.11279».erratum_poly_decoupled_point_not_limit`:
  counterexamples to the derivative bound `|f'(x)| < 0.92` on `[p₂ - 0.1, p₂ + 0.1]` and to
  convergence toward the decoupled point `![0, p₂]` in the 2D polynomial network with nonzero
  off-diagonal coupling `1 / m ^ 2`.
- `Papers.«arxiv-2410.11279».erratum_exp_approx_constant_mismatch`:
  inequality between the shifted exponential activation at `C = -2.15` and
  `exp(x ^ 3 - 2 * x ^ 2) - 1`.
- `Papers.«arxiv-2410.11279».erratum_contractive_domain_typo`:
  map contractive on `D = [0, 1]` with constant `0` that is not globally Lipschitz on `ℝ`.

## Source correspondence

- `\label{thm:general_theorem}` (`4_main_res.tex`): `erratum_general_theorem_missing_bias`.
- `\label{lem:fix_point_thm_sca:informal}`, `\label{lem:fix_point_thm_vec:formal}`, matrix
  Banach lemma (`10_tools.tex`), and `\label{thm:robust_fix_point_thm_sca}` (`4_main_res.tex`):
  `erratum_disconnected_closed_domain`.
- `\label{thm:robust_fix_point_thm_sca}` (`4_main_res.tex`):
  `erratum_robust_scalar_iterate_leaves_domain`.
- `\label{lem:1d_fixed_point_polynomial}` (`12_app_poly.tex`) and `\label{thm:poly}` (`6_case.tex`):
  `erratum_poly_derivative_and_decoupled_point`, `erratum_poly_decoupled_point_not_limit`.
- `\label{lem:f1_exp_dummy}` (`13_app_exp.tex`) and `\label{thm:exponential}` (`6_case.tex`):
  `erratum_exp_approx_constant_mismatch`.
- `\label{def:contractive_rd}` (`3_preli.tex`) and `\label{def:contractive}` (`10_tools.tex`):
  `erratum_contractive_domain_typo`.
-/

open Filter Function Metric Set
open scoped Topology

@[expose] public section

namespace Papers.arxiv_2410_11279

private lemma hasDerivAt_cubic_spline :
    let g : ℝ → ℝ := fun z ↦ if z ≤ 1 then 1 else 1 - 3 * (z - 1) ^ 2 + 2 * (z - 1) ^ 3
    let g' : ℝ → ℝ := fun z ↦ if z ≤ 1 then 0 else -6 * (z - 1) + 6 * (z - 1) ^ 2
    ∀ z : ℝ, HasDerivAt g (g' z) z := by
  intro g g' z
  rcases lt_trichotomy z 1 with hz | rfl | hz
  · have hev : g =ᶠ[𝓝 z] fun _ : ℝ ↦ (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds hz] with y hy
      dsimp [g]
      split_ifs <;> [rfl; linarith [mem_Iio.mp hy]]
    have hg' : g' z = 0 := by
      dsimp [g']
      split_ifs <;> [rfl; linarith]
    rw [hg']
    exact (hasDerivAt_const z (1 : ℝ)).congr_of_eventuallyEq hev
  · have hg' : g' 1 = 0 := by dsimp [g']; split_ifs <;> linarith
    rw [hg', hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hcont : Continuous (fun t : ℝ ↦ 3 * ‖t‖ + 2 * ‖t‖ ^ 2) := by fun_prop
    have hlim : Tendsto (fun t : ℝ ↦ 3 * ‖t‖ + 2 * ‖t‖ ^ 2) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hcont.tendsto 0)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have hg1 : g 1 = 1 := by dsimp [g]; split_ifs <;> linarith
    rcases le_or_gt t 0 with ht_le | ht_gt
    · have hgt : g (1 + t) = 1 := by dsimp [g]; split_ifs <;> [rfl; linarith]
      rw [hgt, hg1, sub_self, smul_zero, norm_zero]
      positivity
    · have hgt : g (1 + t) = 1 - 3 * t ^ 2 + 2 * t ^ 3 := by
        dsimp [g]; split_ifs <;> [linarith; ring]
      have hslope : t⁻¹ • (g (1 + t) - g 1) = -3 * t + 2 * t ^ 2 := by
        rw [hgt, hg1, smul_eq_mul]; field_simp; ring
      rw [hslope]
      calc ‖-3 * t + 2 * t ^ 2‖
          ≤ ‖-3 * t‖ + ‖2 * t ^ 2‖ := norm_add_le _ _
        _ = 3 * ‖t‖ + 2 * ‖t‖ ^ 2 := by simp [norm_mul, norm_pow]
  · have hev : g =ᶠ[𝓝 z] fun y : ℝ ↦ 1 - 3 * (y - 1) ^ 2 + 2 * (y - 1) ^ 3 := by
      filter_upwards [Ioi_mem_nhds hz] with y hy
      dsimp [g]
      split_ifs <;> [linarith [mem_Ioi.mp hy]; rfl]
    have h1 : HasDerivAt (fun y : ℝ ↦ y - 1) 1 z := (hasDerivAt_id z).sub_const 1
    have hd : HasDerivAt (fun y : ℝ ↦ 1 - 3 * (y - 1) ^ 2 + 2 * (y - 1) ^ 3)
        (-6 * (z - 1) + 6 * (z - 1) ^ 2) z := by
      convert ((hasDerivAt_const z (1 : ℝ)).sub ((h1.pow 2).const_mul 3)).add
        ((h1.pow 3).const_mul 2) using 1
      ring
    have hg' : g' z = -6 * (z - 1) + 6 * (z - 1) ^ 2 := by
      dsimp [g']
      split_ifs <;> [linarith; rfl]
    rw [hg']
    exact hd.congr_of_eventuallyEq hev

private lemma cubic_unit_interval_bounds {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    0 ≤ 1 - 3 * t ^ 2 + 2 * t ^ 3 ∧ 1 - 3 * t ^ 2 + 2 * t ^ 3 ≤ 1 := by
  have h1 : 1 - 3 * t ^ 2 + 2 * t ^ 3 = (1 - t) ^ 2 * (1 + 2 * t) := by ring
  have h2 : 1 - (1 - 3 * t ^ 2 + 2 * t ^ 3) = t ^ 2 * (3 - 2 * t) := by ring
  constructor
  · rw [h1]
    exact mul_nonneg (sq_nonneg _) (by linarith)
  · have hsub : 0 ≤ 1 - (1 - 3 * t ^ 2 + 2 * t ^ 3) := by
      rw [h2]
      exact mul_nonneg (sq_nonneg _) (by linarith)
    linarith

private lemma cubic_outer_invariant {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hfar : 1 / 4 ≤ |t - 1 / 2|) :
    1 / 4 < |(1 - 3 * t ^ 2 + 2 * t ^ 3) - 1 / 2| := by
  let h : ℝ → ℝ := fun s ↦ 1 - 3 * s ^ 2 + 2 * s ^ 3
  have h_half : ∀ s : ℝ, 0 ≤ s → s ≤ 1 / 4 → 3 / 4 < h s := by
    intro s hs₀ hs₁
    have hsq : s ^ 2 ≤ 1 / 16 := by nlinarith
    have hcu : 0 ≤ s ^ 3 := pow_nonneg hs₀ 3
    dsimp [h]
    linarith
  rcases le_or_gt (t - 1 / 2) 0 with hle | hgt
  · have ht_quarter : t ≤ 1 / 4 := by
      rw [abs_of_nonpos hle] at hfar
      linarith
    have hval : 3 / 4 < h t := h_half t ht₀ ht_quarter
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · have ht_three_quarter : 3 / 4 ≤ t := by
      rw [abs_of_pos hgt] at hfar
      linarith
    have hsym : h t = 1 - h (1 - t) := by
      dsimp [h]
      ring
    have hval : 3 / 4 < h (1 - t) := h_half (1 - t) (by linarith) (by linarith)
    have hlt : h t < 1 / 4 := by linarith
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

private lemma cubic_inner_expansion {t : ℝ} (ht : |t - 1 / 2| ≤ 1 / 4) :
    (11 / 8 : ℝ) * |t - 1 / 2| ≤ |(1 - 3 * t ^ 2 + 2 * t ^ 3) - 1 / 2| := by
  set v : ℝ := t - 1 / 2
  have hfac : (1 - 3 * t ^ 2 + 2 * t ^ 3) - 1 / 2 = -v * (3 / 2 - 2 * v ^ 2) := by
    dsimp [v]
    ring
  have hvsq : v ^ 2 ≤ 1 / 16 := by
    have habs : - (1 / 4 : ℝ) ≤ v ∧ v ≤ 1 / 4 := abs_le.mp ht
    nlinarith
  have hpos : 0 ≤ 3 / 2 - 2 * v ^ 2 := by linarith
  rw [hfac, abs_mul, abs_neg, abs_of_nonneg hpos]
  calc (11 / 8 : ℝ) * |v|
      = |v| * (11 / 8) := mul_comm _ _
    _ ≤ |v| * (3 / 2 - 2 * v ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg v)

/-- Counterexample showing that omitting `+ b j` in the Jacobian row-sum condition allows an
everywhere differentiable looped neural network self-map of `[0, 1]` whose unshifted derivative
bound vanishes (`K = 0`), while possessing a fixed point `![1 / 2]` that is not locally
attracting. -/
theorem erratum_general_theorem_missing_bias :
    let W : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let b : Fin 1 → ℝ := ![1]
    let g : ℝ → ℝ := fun z ↦ if z ≤ 1 then 1 else 1 - 3 * (z - 1) ^ 2 + 2 * (z - 1) ^ 3
    let g' : ℝ → ℝ := fun z ↦ if z ≤ 1 then 0 else -6 * (z - 1) + 6 * (z - 1) ^ 2
    let D₀ : Set (Fin 1 → ℝ) := {x | x 0 ∈ Icc (0 : ℝ) 1}
    (∀ z : ℝ, HasDerivAt g (g' z) z) ∧
    D₀.Nonempty ∧ IsClosed D₀ ∧ Convex ℝ D₀ ∧
    MapsTo (loopLayer W b g) D₀ D₀ ∧
    (∀ x ∈ D₀, ∀ j : Fin 1, |g' ((W.mulVec x) j)| * (∑ k : Fin 1, |W j k|) ≤ (0 : ℝ)) ∧
    IsFixedPtOn D₀ (loopLayer W b g) ![1 / 2] ∧
    ¬ ∃ ε > (0 : ℝ), ∀ x₀ ∈ D₀, ‖x₀ - ![1 / 2]‖ ≤ ε →
      Tendsto (fun L ↦ loopedNN W b g L x₀) atTop (𝓝 ![1 / 2]) := by
  intro W b g g' D₀
  have hgDeriv : ∀ z : ℝ, HasDerivAt g (g' z) z := hasDerivAt_cubic_spline
  have hDne : D₀.Nonempty := ⟨![0], by simp [D₀]⟩
  have hDcl : IsClosed D₀ := isClosed_Icc.preimage (continuous_apply 0)
  have hDconv : Convex ℝ D₀ := by
    rw [convex_iff_forall_pos]
    intro x hx y hy a b ha hb hab
    exact convex_Icc (0 : ℝ) 1 hx hy ha.le hb.le hab
  have hmul : ∀ x : Fin 1 → ℝ, (W.mulVec x) 0 + b 0 = x 0 + 1 := by
    intro x
    simp [W, b, Matrix.mulVec, dotProduct]
  have hg_shift : ∀ t : ℝ, 0 ≤ t → g (t + 1) = 1 - 3 * t ^ 2 + 2 * t ^ 3 := by
    intro t ht
    dsimp [g]
    split_ifs
    · have ht0 : t = 0 := by linarith
      subst ht0
      norm_num
    · ring
  have hMap : MapsTo (loopLayer W b g) D₀ D₀ := by
    intro x hx
    change g ((W.mulVec x) 0 + b 0) ∈ Icc (0 : ℝ) 1
    rw [hmul x, hg_shift (x 0) hx.1]
    exact cubic_unit_interval_bounds hx.1 hx.2
  have hUnshifted :
      ∀ x ∈ D₀, ∀ j : Fin 1, |g' ((W.mulVec x) j)| * (∑ k : Fin 1, |W j k|) ≤ (0 : ℝ) := by
    intro x hx j
    fin_cases j
    have hwx : (W.mulVec x) 0 = x 0 := by
      simp [W, Matrix.mulVec, dotProduct]
    have hg0 : g' ((W.mulVec x) 0) = 0 := by
      rw [hwx]
      dsimp [g']
      split_ifs
      · rfl
      · linarith [hx.2]
    simp [hg0]
  have hFix : IsFixedPtOn D₀ (loopLayer W b g) ![1 / 2] := by
    rw [isFixedPtOn_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    ext j
    fin_cases j
    change loopLayer W b g ![1 / 2] 0 = (![1 / 2] : Fin 1 → ℝ) 0
    rw [loopLayer_apply, hmul]
    change g (1 / 2 + 1) = 1 / 2
    rw [hg_shift (1 / 2) (by norm_num)]
    norm_num
  refine ⟨hgDeriv, hDne, hDcl, hDconv, hMap, hUnshifted, hFix, ?_⟩
  rintro ⟨ε, hε, hConv⟩
  let δ : ℝ := min (ε / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_right _ _
  have hδ_le_eps : δ ≤ ε := le_trans (min_le_left _ _) (by linarith)
  let x₀ : Fin 1 → ℝ := ![1 / 2 + δ]
  have hx₀_mem : x₀ ∈ D₀ := by
    change 1 / 2 + δ ∈ Icc (0 : ℝ) 1
    exact ⟨by linarith, by linarith⟩
  have hx₀_norm : ‖x₀ - ![1 / 2]‖ ≤ ε := by
    refine le_trans ?_ hδ_le_eps
    rw [pi_norm_le_iff_of_nonneg hδ_pos.le]
    intro j
    fin_cases j
    simp only [Pi.sub_apply, x₀, Real.norm_eq_abs]
    change |(1 / 2 + δ) - 1 / 2| ≤ δ
    rw [show 1 / 2 + δ - 1 / 2 = δ by ring, abs_of_pos hδ_pos]
  have hLim : Tendsto (fun L ↦ loopedNN W b g L x₀ 0) atTop (𝓝 (1 / 2 : ℝ)) := by
    have h0 := (continuous_apply (0 : Fin 1)).continuousAt.tendsto.comp
      (hConv x₀ hx₀_mem hx₀_norm)
    exact h0
  let u : ℕ → ℝ := fun L ↦ loopedNN W b g L x₀ 0
  have hu_mem : ∀ L : ℕ, loopedNN W b g L x₀ ∈ D₀ := by
    intro L
    induction L with
    | zero => simpa using hx₀_mem
    | succ L ih =>
      rw [loopedNN_succ]
      exact hMap ih
  have hu_step : ∀ L : ℕ, u (L + 1) = 1 - 3 * (u L) ^ 2 + 2 * (u L) ^ 3 := by
    intro L
    dsimp [u]
    rw [loopedNN_succ, loopLayer_apply, hmul]
    exact hg_shift (loopedNN W b g L x₀ 0) (hu_mem L).1
  by_cases hEscape : ∃ L₀ : ℕ, 1 / 4 ≤ |u L₀ - 1 / 2|
  · obtain ⟨L₀, hL₀⟩ := hEscape
    have hStay : ∀ k : ℕ, 1 / 4 ≤ |u (L₀ + k) - 1 / 2| := by
      intro k
      induction k with
      | zero => simpa using hL₀
      | succ k ih =>
        rw [← add_assoc, hu_step (L₀ + k)]
        exact (cubic_outer_invariant (hu_mem (L₀ + k)).1 (hu_mem (L₀ + k)).2 ih).le
    have hLimShift : Tendsto (fun k ↦ |u (L₀ + k) - 1 / 2|) atTop (𝓝 (0 : ℝ)) := by
      have h1 : Tendsto (fun k ↦ u (L₀ + k)) atTop (𝓝 (1 / 2 : ℝ)) := by
        simpa [add_comm] using (tendsto_add_atTop_iff_nat L₀).mpr hLim
      simpa using (h1.sub_const (1 / 2 : ℝ)).abs
    have hContr : (1 / 4 : ℝ) ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hLimShift (Eventually.of_forall hStay)
    linarith
  · push Not at hEscape
    have hGrow : ∀ L : ℕ, (11 / 8 : ℝ) ^ L * δ ≤ |u L - 1 / 2| := by
      intro L
      induction L with
      | zero =>
        simp only [pow_zero, one_mul, u, loopedNN_zero, x₀, Matrix.cons_val_zero]
        rw [show 1 / 2 + δ - 1 / 2 = δ by ring, abs_of_pos hδ_pos]
      | succ L ih =>
        rw [hu_step L]
        have h1 : (11 / 8 : ℝ) * |u L - 1 / 2| ≤ |1 - 3 * u L ^ 2 + 2 * u L ^ 3 - 1 / 2| :=
          cubic_inner_expansion (hEscape L).le
        have h2 : (11 / 8 : ℝ) ^ (L + 1) * δ ≤ (11 / 8 : ℝ) * |u L - 1 / 2| := by
          calc (11 / 8 : ℝ) ^ (L + 1) * δ
              = (11 / 8) * ((11 / 8) ^ L * δ) := by ring
            _ ≤ (11 / 8) * |u L - 1 / 2| := mul_le_mul_of_nonneg_left ih (by norm_num)
        exact le_trans h2 h1
    obtain ⟨L, hL⟩ := exists_nat_gt (1 / (δ * (3 / 8)))
    have hBern : 1 + (L : ℝ) * (3 / 8) ≤ (11 / 8 : ℝ) ^ L := by
      have h := one_add_mul_le_pow (by norm_num : -(2 : ℝ) ≤ 3 / 8) L
      norm_num at h
      exact h
    have hδ38 : 0 < δ * (3 / 8) := by positivity
    have h1_lt : 1 < (1 + (L : ℝ) * (3 / 8)) * δ := by
      have hmul_lt : 1 < (L : ℝ) * (δ * (3 / 8)) := (div_lt_iff₀ hδ38).mp hL
      linarith
    have hPow_lt : (11 / 8 : ℝ) ^ L * δ < 1 / 4 := lt_of_le_of_lt (hGrow L) (hEscape L)
    have h1_le : 1 < (11 / 8 : ℝ) ^ L * δ :=
      lt_of_lt_of_le h1_lt (mul_le_mul_of_nonneg_right hBern hδ_pos.le)
    linarith

/-- Counterexample showing that differentiable contractions on a disconnected closed subset
`D = [0, 1] ∪ [2, 3]` need not admit a fixed point. -/
theorem erratum_disconnected_closed_domain :
    let D : Set ℝ := Icc (0 : ℝ) 1 ∪ Icc 2 3
    let f : ℝ → ℝ := fun x ↦ if x ≤ 3 / 2 then 2 else 0
    D.Nonempty ∧ IsClosed D ∧
    (∀ x ∈ D, HasDerivWithinAt f 0 D x) ∧
    MapsTo f D D ∧
    (∀ x ∈ D, |(0 : ℝ)| ≤ (0 : ℝ)) ∧
    ¬ ∃ p, IsFixedPtOn D f p := by
  intro D f
  refine ⟨⟨0, Or.inl ⟨le_rfl, zero_le_one⟩⟩, isClosed_Icc.union isClosed_Icc, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases hx with hx01 | hx23
    · have hev : f =ᶠ[𝓝 x] fun _ : ℝ ↦ (2 : ℝ) := by
        filter_upwards [Iio_mem_nhds (by linarith [hx01.2] : x < 3 / 2)] with y hy
        dsimp [f]
        split_ifs
        · rfl
        · linarith [mem_Iio.mp hy]
      exact ((hasDerivAt_const x (2 : ℝ)).congr_of_eventuallyEq hev).hasDerivWithinAt
    · have hev : f =ᶠ[𝓝 x] fun _ : ℝ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds (by linarith [hx23.1] : 3 / 2 < x)] with y hy
        dsimp [f]
        split_ifs
        · linarith [mem_Ioi.mp hy]
        · rfl
      exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev).hasDerivWithinAt
  · intro x _
    dsimp [f]
    split_ifs
    · exact Or.inr ⟨by norm_num, by norm_num⟩
    · exact Or.inl ⟨le_rfl, zero_le_one⟩
  · intro _ _
    norm_num
  · rintro ⟨p, hp⟩
    rw [isFixedPtOn_iff] at hp
    obtain ⟨_, hpFix⟩ := hp
    dsimp [f] at hpFix
    split_ifs at hpFix with hp_le
    · linarith
    · exact hp_le (by linarith)

private lemma hasDerivAt_neg_sq_left :
    let f : ℝ → ℝ := fun x ↦ if 0 ≤ x then 0 else -x ^ 2
    let f' : ℝ → ℝ := fun x ↦ if 0 ≤ x then 0 else -2 * x
    ∀ x : ℝ, HasDerivAt f (f' x) x := by
  intro f f' x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : f =ᶠ[𝓝 x] fun y : ℝ ↦ -y ^ 2 := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      dsimp [f]
      split_ifs <;> [linarith [mem_Iio.mp hy]; rfl]
    have hf' : f' x = -2 * x := by dsimp [f']; split_ifs <;> [linarith; rfl]
    rw [hf']
    have hd : HasDerivAt (fun y : ℝ ↦ -y ^ 2) (-2 * x) x := by
      convert (hasDerivAt_pow 2 x).neg using 1
      ring
    exact hd.congr_of_eventuallyEq hev
  · have hf' : f' 0 = 0 := by dsimp [f']; split_ifs <;> linarith
    rw [hf', hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun t : ℝ ↦ ‖t‖) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using continuous_norm.tendsto (0 : ℝ))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have hf0 : f 0 = 0 := by dsimp [f]; split_ifs <;> linarith
    rcases le_or_gt 0 t with ht_ge | ht_lt
    · have hft : f (0 + t) = 0 := by dsimp [f]; split_ifs <;> [rfl; linarith]
      rw [hft, hf0, sub_self, smul_zero, norm_zero]
      exact norm_nonneg t
    · have hft : f (0 + t) = -t ^ 2 := by dsimp [f]; split_ifs <;> [linarith; ring]
      have hslope : t⁻¹ • (f (0 + t) - f 0) = -t := by
        rw [hft, hf0, sub_zero, smul_eq_mul]; field_simp
      rw [hslope, norm_neg]
  · have hev : f =ᶠ[𝓝 x] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      dsimp [f]
      split_ifs <;> [rfl; linarith [mem_Ioi.mp hy]]
    have hf' : f' x = 0 := by dsimp [f']; split_ifs <;> [rfl; linarith]
    rw [hf']
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev

/-- Counterexample showing that omitting the perturbed invariance condition `f x + h x ∈ D`
allows a perturbed iterate to exit `D = [0, 1]` and violate the two-step robustness bound for
every `m > 0`. -/
theorem erratum_robust_scalar_iterate_leaves_domain :
    let D : Set ℝ := Icc (0 : ℝ) 1
    let f : ℝ → ℝ := fun x ↦ if 0 ≤ x then 0 else -x ^ 2
    let f' : ℝ → ℝ := fun x ↦ if 0 ≤ x then 0 else -2 * x
    (∀ x : ℝ, HasDerivAt f (f' x) x) ∧
    D.Nonempty ∧ IsClosed D ∧ Convex ℝ D ∧
    MapsTo f D D ∧
    (∀ x ∈ D, |f' x| ≤ (0 : ℝ)) ∧
    IsFixedPtOn D f 0 ∧
    ∀ m : ℝ, 0 < m →
      let h : ℝ → ℝ := fun _ ↦ -1 / m
      let x₀ : ℝ := 0
      let x₁ : ℝ := f x₀ + h x₀
      let x₂ : ℝ := f x₁ + h x₁
      (∀ x ∈ D, |h x| ≤ 1 / m) ∧ x₀ ∈ D ∧ ¬ (|x₂ - 0| ≤ 0 * |x₁ - 0| + 1 / m) := by
  intro D f f'
  refine ⟨hasDerivAt_neg_sq_left, ⟨0, left_mem_Icc.mpr zero_le_one⟩, isClosed_Icc,
    convex_Icc 0 1, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hfx : f x = 0 := by
      dsimp [f]
      split_ifs
      · rfl
      · exact absurd hx.1 (by assumption)
    rw [hfx]
    exact left_mem_Icc.mpr zero_le_one
  · intro x hx
    have hfx : f' x = 0 := by
      dsimp [f']
      split_ifs
      · rfl
      · exact absurd hx.1 (by assumption)
    simp [hfx]
  · rw [isFixedPtOn_iff]
    refine ⟨left_mem_Icc.mpr zero_le_one, ?_⟩
    dsimp [f]
    split_ifs <;> linarith
  · intro m hm h x₀ x₁ x₂
    have hx₁_neg : x₁ < 0 := by
      have hf0 : f 0 = 0 := by
        dsimp [f]
        split_ifs <;> linarith
      dsimp [x₁, x₀, h]
      rw [hf0, zero_add]
      exact div_neg_of_neg_of_pos (by norm_num) hm
    have hfx₁ : f x₁ = -x₁ ^ 2 := by
      dsimp [f]
      split_ifs
      · linarith
      · rfl
    refine ⟨?_, left_mem_Icc.mpr zero_le_one, ?_⟩
    · intro _ _
      dsimp [h]
      rw [show (-1 : ℝ) / m = -(1 / m) by ring, abs_neg, abs_of_pos (one_div_pos.mpr hm)]
    · have hx₂_eq : x₂ = -(x₁ ^ 2 + 1 / m) := by
        dsimp [x₂, h]
        rw [hfx₁]
        ring
      have hpos : 0 < x₁ ^ 2 + 1 / m := add_pos (sq_pos_of_ne_zero hx₁_neg.ne) (one_div_pos.mpr hm)
      rw [sub_zero, zero_mul, zero_add, hx₂_eq, abs_neg, abs_of_pos hpos]
      linarith [sq_pos_of_ne_zero hx₁_neg.ne]

private lemma poly_fixed_pt_lower_bound {p₂ : ℝ} (hp₂_lo : 140 / 100 ≤ p₂)
    (hp₂_eq : -(2 / 5) * p₂ ^ 4 + (3 / 2) * p₂ ^ 2 = p₂) :
    (561 / 400 : ℝ) < p₂ := by
  by_contra hle
  push Not at hle
  set δ : ℝ := 561 / 400 - p₂
  have hδ₀ : 0 ≤ δ := sub_nonneg.mpr hle
  have hδ₁ : δ ≤ 1 / 400 := by
    dsimp [δ]
    linarith
  have hp₂_sub : p₂ = 561 / 400 - δ := by
    dsimp [δ]
    ring
  have hpoly : 4 * p₂ ^ 3 - 15 * p₂ + 10 = 0 := by
    have hmul : p₂ * (4 * p₂ ^ 3 - 15 * p₂ + 10) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (by linarith)
  have hexpand : 4 * p₂ ^ 3 - 15 * p₂ + 10 =
      -(41519 / 16000000) - δ * (1376652 / 160000 - (1683 / 100) * δ + 4 * δ ^ 2) := by
    rw [hp₂_sub]
    ring
  have hbracket : 0 ≤ 1376652 / 160000 - (1683 / 100) * δ + 4 * δ ^ 2 := by
    have h1 : (1683 / 100 : ℝ) * δ ≤ 1683 / 40000 := by linarith
    have h2 : 0 ≤ 4 * δ ^ 2 := by positivity
    linarith
  have hprod : 0 ≤ δ * (1376652 / 160000 - (1683 / 100) * δ + 4 * δ ^ 2) :=
    mul_nonneg hδ₀ hbracket
  linarith

private lemma decoupled_poly_layer_zero {m p₂ : ℝ} (hm : 2 < m)
    (hp₂_lo : 140 / 100 ≤ p₂) (hp₂_hi : p₂ ≤ 141 / 100) :
    let W : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun j k : Fin 2 ↦ if j = k then (1 : ℝ) else 1 / m ^ 2
    let C : ℝ := Real.sqrt ((15 + Real.sqrt 65) / 8)
    let b : Fin 2 → ℝ := ![C, C]
    let g : ℝ → ℝ := fun z ↦
      -(2 / 5) * z ^ 4 + (8 / 5) * C * z ^ 3 + (3 / 2 - (12 / 5) * C ^ 2) * z ^ 2 +
        ((8 / 5) * C ^ 3 - 3 * C) * z + 1
    let q : Fin 2 → ℝ := ![0, p₂]
    0 < (loopLayer W b g q) 0 := by
  intro W C b g q
  have hs65_nonneg : 0 ≤ (15 + Real.sqrt 65) / 8 := by positivity
  have hC2 : C ^ 2 = (15 + Real.sqrt 65) / 8 := Real.sq_sqrt hs65_nonneg
  have hs65_sq : Real.sqrt 65 ^ 2 = 65 := Real.sq_sqrt (by norm_num)
  have hC_const : -(2 / 5) * C ^ 4 + (3 / 2) * C ^ 2 = 1 := by
    have hC4 : C ^ 4 = (C ^ 2) ^ 2 := by ring
    rw [hC4, hC2]
    linear_combination -(1 / 160 : ℝ) * hs65_sq
  have hg_shift : ∀ z : ℝ, g z = -(2 / 5) * (z - C) ^ 4 + (3 / 2) * (z - C) ^ 2 := by
    intro z
    dsimp [g]
    linear_combination -hC_const
  have hmul0 : (W.mulVec q) 0 + b 0 = p₂ / m ^ 2 + C := by
    simp [W, b, q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  rw [loopLayer_apply, hmul0, hg_shift (p₂ / m ^ 2 + C), add_sub_cancel_right]
  set u : ℝ := p₂ / m ^ 2
  have hm2 : 4 < m ^ 2 := by nlinarith
  have hu_pos : 0 < u := div_pos (by linarith) (by positivity)
  have hu_lt : u < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hu2_lt : u ^ 2 < 1 := by nlinarith
  have hfac : -(2 / 5) * u ^ 4 + (3 / 2) * u ^ 2 = u ^ 2 * (3 / 2 - (2 / 5) * u ^ 2) := by ring
  rw [hfac]
  exact mul_pos (sq_pos_of_pos hu_pos) (by linarith)

/-- Counterexamples to the derivative bound `|f'(x)| < 0.92` on `[p₂ - 0.1, p₂ + 0.1]` in the
1D polynomial analysis and to `![0, p₂]` being a fixed point in the 2D coupled polynomial
network. -/
theorem erratum_poly_derivative_and_decoupled_point :
    (let f : ℝ → ℝ := fun x ↦ -(2 / 5) * x ^ 4 + (3 / 2) * x ^ 2
     ∀ p₂ ∈ Icc (140 / 100 : ℝ) (141 / 100), f p₂ = p₂ →
       let x : ℝ := p₂ + 1 / 10
       |-(8 / 5) * x ^ 3 + 3 * x| > 92 / 100) ∧
    (∀ m : ℝ, 2 < m →
      let W : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun j k : Fin 2 ↦ if j = k then (1 : ℝ) else 1 / m ^ 2
      let C : ℝ := Real.sqrt ((15 + Real.sqrt 65) / 8)
      let b : Fin 2 → ℝ := ![C, C]
      let g : ℝ → ℝ := fun z ↦
        -(2 / 5) * z ^ 4 + (8 / 5) * C * z ^ 3 + (3 / 2 - (12 / 5) * C ^ 2) * z ^ 2 +
          ((8 / 5) * C ^ 3 - 3 * C) * z + 1
      ∀ p₂ ∈ Icc (140 / 100 : ℝ) (141 / 100),
        let q : Fin 2 → ℝ := ![0, p₂]
        loopLayer W b g q ≠ q) := by
  refine ⟨?_, ?_⟩
  · intro f p₂ hp₂ hfix x
    have hp₂_gt : (561 / 400 : ℝ) < p₂ := poly_fixed_pt_lower_bound hp₂.1 hfix
    have hpoly : 4 * p₂ ^ 3 = 15 * p₂ - 10 := by
      have hmul : p₂ * (4 * p₂ ^ 3 - (15 * p₂ - 10)) = 0 := by
        dsimp [f] at hfix
        linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (by linarith))
    have hquad : -(8 / 5) * x ^ 3 + 3 * x + 92 / 100 =
        (-(12 / 5) * p₂ ^ 2 - (381 / 25) * p₂ + 6523 / 250) / 5 := by
      dsimp [x]
      linear_combination -(2 / 5 : ℝ) * hpoly
    have hp₂_sq : (561 / 400 : ℝ) ^ 2 < p₂ ^ 2 := by nlinarith
    have hneg : -(8 / 5) * x ^ 3 + 3 * x + 92 / 100 < 0 := by
      rw [hquad]
      linarith
    have hlt : -(8 / 5) * x ^ 3 + 3 * x < -(92 / 100) := by linarith
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  · intro m hm W C b g p₂ hp₂ q heq
    have hpos : 0 < (loopLayer W b g q) 0 := decoupled_poly_layer_zero hm hp₂.1 hp₂.2
    have hq0 : (loopLayer W b g q) 0 = 0 := by
      simpa [q] using congr_fun heq 0
    linarith

/-- Non-convergence corollary for `erratum_poly_derivative_and_decoupled_point`: in the 2D
coupled polynomial network with `m > 2`, no initial point `x₀` converges under `loopedNN` to
`q = ![0, p₂]`. -/
theorem erratum_poly_decoupled_point_not_limit :
    ∀ m : ℝ, 2 < m →
      let W : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun j k : Fin 2 ↦ if j = k then (1 : ℝ) else 1 / m ^ 2
      let C : ℝ := Real.sqrt ((15 + Real.sqrt 65) / 8)
      let b : Fin 2 → ℝ := ![C, C]
      let g : ℝ → ℝ := fun z ↦
        -(2 / 5) * z ^ 4 + (8 / 5) * C * z ^ 3 + (3 / 2 - (12 / 5) * C ^ 2) * z ^ 2 +
          ((8 / 5) * C ^ 3 - 3 * C) * z + 1
      ∀ p₂ ∈ Icc (140 / 100 : ℝ) (141 / 100),
        let q : Fin 2 → ℝ := ![0, p₂]
        ∀ x₀ : Fin 2 → ℝ, ¬ Tendsto (fun L ↦ loopedNN W b g L x₀) atTop (𝓝 q) := by
  intro m hm W C b g p₂ hp₂ q x₀ hLim
  have hgCont : Continuous g := by
    dsimp [g]
    fun_prop
  have hLayerCont : Continuous (loopLayer W b g) := continuous_loopLayer W b hgCont
  have hShift : Tendsto (fun L ↦ loopedNN W b g (L + 1) x₀) atTop (𝓝 q) :=
    (tendsto_add_atTop_iff_nat 1).mpr hLim
  have hMapLim : Tendsto (fun L ↦ loopLayer W b g (loopedNN W b g L x₀)) atTop
      (𝓝 (loopLayer W b g q)) :=
    hLayerCont.continuousAt.tendsto.comp hLim
  have hFix : loopLayer W b g q = q :=
    tendsto_nhds_unique hMapLim (by simpa only [loopedNN_succ] using hShift)
  exact erratum_poly_derivative_and_decoupled_point.2 m hm p₂ hp₂ hFix

/-- Counterexample showing that substituting the decimal approximation `C = -2.15` into the
shifted exponential activation leaves a nonzero offset `C ^ 3 + 2 * C ^ 2 + log 2 < 0`. -/
theorem erratum_exp_approx_constant_mismatch :
    let C : ℝ := -2.15
    Real.exp ((0 + C) ^ 3 + (-2 - 3 * C) * (0 + C) ^ 2 + (3 * C ^ 2 + 4 * C) * (0 + C) +
      Real.log 2) - 1 ≠ Real.exp ((0 : ℝ) ^ 3 - 2 * (0 : ℝ) ^ 2) - 1 := by
  intro C
  have hexp_eq :
      (0 + C) ^ 3 + (-2 - 3 * C) * (0 + C) ^ 2 + (3 * C ^ 2 + 4 * C) * (0 + C) + Real.log 2 =
        C ^ 3 + 2 * C ^ 2 + Real.log 2 := by
    ring
  have hexp_lt :
      (0 + C) ^ 3 + (-2 - 3 * C) * (0 + C) ^ 2 + (3 * C ^ 2 + 4 * C) * (0 + C) + Real.log 2 <
        (0 : ℝ) ^ 3 - 2 * (0 : ℝ) ^ 2 := by
    rw [hexp_eq]
    have hlog : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    norm_num [C] at hlog ⊢
    linarith
  exact (sub_lt_sub_right (Real.exp_lt_exp.mpr hexp_lt) 1).ne

/-- Counterexample illustrating why contractivity on a subset `D = [0, 1]` must restrict
`x, y` to `D` rather than quantifying over all of `ℝ`. -/
theorem erratum_contractive_domain_typo :
    let D : Set ℝ := Icc (0 : ℝ) 1
    let f : ℝ → ℝ := fun x ↦ if x ∈ Icc (0 : ℝ) 1 then 0 else 2 * x
    IsContractiveOn D 0 f ∧ ¬ ∃ K < (1 : ℝ), ∀ x y : ℝ, |f x - f y| ≤ K * |x - y| := by
  intro D f
  rw [isContractiveOn_iff]
  refine ⟨⟨le_rfl, zero_lt_one, fun x hx y hy ↦ ?_⟩, ?_⟩
  · have hfx : f x = 0 := by
      dsimp [f]
      split_ifs
      · rfl
      · exact absurd hx (by assumption)
    have hfy : f y = 0 := by
      dsimp [f]
      split_ifs
      · rfl
      · exact absurd hy (by assumption)
    rw [hfx, hfy]
    simp
  · rintro ⟨K, hK, hLip⟩
    have hf2 : f 2 = 4 := by
      dsimp [f]
      split_ifs with h
      · norm_num at h
      · norm_num
    have hf3 : f 3 = 6 := by
      dsimp [f]
      split_ifs with h
      · norm_num at h
      · norm_num
    have h23 := hLip 2 3
    rw [hf2, hf3] at h23
    norm_num at h23
    linarith

end Papers.arxiv_2410_11279
