module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théophile Dolmaire, Juan J. L. Velázquez,
   "Properties of some dynamical systems for three collapsing inelastic particles",
   arXiv:2403.16905, https://arxiv.org/abs/2403.16905, DOI:
   https://doi.org/10.1016/j.physd.2024.134477. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2403_16905.LowEnergyDerivation

/-!
# Phase Portrait and Global Dynamics of the Low-Energy Limit

This module formalizes Section 5.2 of Théophile Dolmaire and Juan J. L. Velázquez, *Properties of
some dynamical systems for three collapsing inelastic particles* (`arXiv:2403.16905v1`), proved
under standard Lean axioms. For `lowEnergyMap R α`, we establish the fixed-point structure on
$Y = 0$, global exponential convergence on $[0, X^+) \times [0, \infty)$ when $C(R, \alpha) < 1$
(Theorem 3), vertical-ray invariance, exponential divergence of $Y_n$ when $C(R, \alpha) > 1$
(Remark 8), the sufficient bound $R^2 < \alpha^2 / 64$, and separatrix escape for $X_0 > X^+$
(Remark 9).

## Main declarations

* `Papers.arxiv_2403_16905.lowEnergyFixedMinus`, `Papers.arxiv_2403_16905.lowEnergyFixedPlus`,
  `Papers.arxiv_2403_16905.lowEnergyRateConst`, `Papers.arxiv_2403_16905.lowEnergyFixed_chain`,
  `Papers.arxiv_2403_16905.lowEnergyFstMap_fixed`: fixed-point abscissas $X^\pm$, vertical rate
  constant $C(R, \alpha)$, and ordering $0 < R < X^- < 1 / 2 < X^+ < 1 - R < 1$.
* `Papers.arxiv_2403_16905.lowEnergyMap_isFixedPt_snd_zero_iff`,
  `Papers.arxiv_2403_16905.lowEnergyFixedPlus_unstable_on_snd_zero`,
  `Papers.arxiv_2403_16905.lowEnergyMap_dynamics`,
  `Papers.arxiv_2403_16905.lowEnergyMap_mapsTo_vertical_minus`,
  `Papers.arxiv_2403_16905.lowEnergyMap_mapsTo_vertical_plus`: Theorem 3 global dynamics and
  invariant manifolds.
* `Papers.arxiv_2403_16905.lowEnergyMap_snd_tendsto_atTop_of_one_lt`,
  `Papers.arxiv_2403_16905.lowEnergyRateConst_lt_one_of_sq_lt`,
  `Papers.arxiv_2403_16905.lowEnergyMap_escapes_of_gt_fixedPlus`: Remarks 8 and 9.

## Source correspondence

* Section 5.2 (`Article_formel.tex:1375-1419`), Theorem 3
  and Remarks 8–9: all declarations in this module.

## Formalization Notes

* In Section 5.2 of `arXiv:2403.16905v1` (`Article_formel.tex:1393-1394`), Theorem 3 writes
  $(X_0, Y_0) \in [0, 1[ \times [0, +\infty[$ for the basin of convergence to $(X^-, 0)$. As noted
  in Remark 9 (`Article_formel.tex:1412-1413`), $X = X^+ \in (1 / 2, 1)$ is a separatrix:
  $(X^+, 0)$ is fixed, $X_0 = 1 - R$ is singular, and $X_0 > X^+$ with $Y_0 > 0$ hits a singular
  denominator or leaves $[0, \infty)^2$ (`erratum_thm3_initial_interval_counterexample`,
  `lowEnergyMap_escapes_of_gt_fixedPlus`). The exact basin is $[0, X^+) \times [0, \infty)$
  (`lowEnergyMap_dynamics`).
-/

public section

namespace Papers.arxiv_2403_16905

/-! ### Fixed points `X⁻`, `X⁺`, rate constant `C(R, α)`, and phase-portrait dynamics -/

/-- Smaller fixed-point abscissa `X⁻ = (1 - √(1 - 4 R)) / 2` of `lowEnergyFstMap R`. -/
noncomputable def lowEnergyFixedMinus (R : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - 4 * R)) / 2

theorem lowEnergyFixedMinus_def :
    lowEnergyFixedMinus = fun R ↦ (1 - Real.sqrt (1 - 4 * R)) / 2 := by rfl

theorem lowEnergyFixedMinus_eq (R : ℝ) :
    lowEnergyFixedMinus R = (1 - Real.sqrt (1 - 4 * R)) / 2 := by rfl

/-- Larger fixed-point abscissa `X⁺ = (1 + √(1 - 4 R)) / 2` of `lowEnergyFstMap R`. -/
noncomputable def lowEnergyFixedPlus (R : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - 4 * R)) / 2

theorem lowEnergyFixedPlus_def :
    lowEnergyFixedPlus = fun R ↦ (1 + Real.sqrt (1 - 4 * R)) / 2 := by rfl

theorem lowEnergyFixedPlus_eq (R : ℝ) :
    lowEnergyFixedPlus R = (1 + Real.sqrt (1 - 4 * R)) / 2 := by rfl

/-- Vertical contraction/expansion factor `C(R, α) = (R / α²) X⁻ / ((1 - X⁻)(1 - X⁻ - R)²)` of the
second coordinate along `X = X⁻`. -/
noncomputable def lowEnergyRateConst (R α : ℝ) : ℝ :=
  (R / α ^ 2) * lowEnergyFixedMinus R /
    ((1 - lowEnergyFixedMinus R) * (1 - lowEnergyFixedMinus R - R) ^ 2)

theorem lowEnergyRateConst_def :
    lowEnergyRateConst = fun R α ↦
      (R / α ^ 2) * lowEnergyFixedMinus R /
        ((1 - lowEnergyFixedMinus R) * (1 - lowEnergyFixedMinus R - R) ^ 2) := by
  rfl

theorem lowEnergyRateConst_eq (R α : ℝ) :
    lowEnergyRateConst R α =
      (R / α ^ 2) * lowEnergyFixedMinus R /
        ((1 - lowEnergyFixedMinus R) * (1 - lowEnergyFixedMinus R - R) ^ 2) := by
  rfl

/-- Sum and product relations for `lowEnergyFixedMinus R` and `lowEnergyFixedPlus R` when
`R ≤ 1 / 4`. -/
theorem lowEnergyFixed_sum_mul {R : ℝ} (hR : R ≤ 1 / 4) :
    lowEnergyFixedMinus R + lowEnergyFixedPlus R = 1 ∧
      lowEnergyFixedMinus R * lowEnergyFixedPlus R = R := by
  rw [lowEnergyFixedMinus_eq, lowEnergyFixedPlus_eq]
  exact ⟨by ring, by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 - 4 * R)]⟩

/-- Ordering `0 < R < X⁻ < 1 / 2 < X⁺ < 1 - R < 1` for `0 < R < 1 / 4`. -/
theorem lowEnergyFixed_chain {R : ℝ} (hR₀ : 0 < R) (hR₁ : R < 1 / 4) :
    0 < R ∧ R < lowEnergyFixedMinus R ∧ lowEnergyFixedMinus R < 1 / 2 ∧
      1 / 2 < lowEnergyFixedPlus R ∧ lowEnergyFixedPlus R < 1 - R ∧ 1 - R < 1 := by
  obtain ⟨hsum, hmul⟩ := lowEnergyFixed_sum_mul hR₁.le
  have hs_pos : 0 < Real.sqrt (1 - 4 * R) := Real.sqrt_pos.mpr (by linarith)
  have hs_lt : Real.sqrt (1 - 4 * R) < 1 := by
    simpa using Real.sqrt_lt_sqrt (by linarith) (by linarith : 1 - 4 * R < 1)
  have hxm_lt : lowEnergyFixedMinus R < 1 / 2 := by rw [lowEnergyFixedMinus_eq]; linarith
  have hxp_gt : 1 / 2 < lowEnergyFixedPlus R := by rw [lowEnergyFixedPlus_eq]; linarith
  have hxm_pos : 0 < lowEnergyFixedMinus R := by rw [lowEnergyFixedMinus_eq]; linarith
  have hR_lt_xm : R < lowEnergyFixedMinus R := by nlinarith [hsum, hmul, sq_pos_of_pos hxm_pos]
  exact ⟨hR₀, hR_lt_xm, hxm_lt, hxp_gt, by linarith, by linarith⟩

/-- Strict positivity of `lowEnergyRateConst R α` for `0 < R < 1 / 4` and `α ≠ 0`. -/
theorem lowEnergyRateConst_pos {R α : ℝ} (hR₀ : 0 < R) (hR₁ : R < 1 / 4) (hα : α ≠ 0) :
    0 < lowEnergyRateConst R α := by
  obtain ⟨_, hR_xm, hxm_half, _, _, _⟩ := lowEnergyFixed_chain hR₀ hR₁
  have hxm_pos : 0 < lowEnergyFixedMinus R := lt_trans hR₀ hR_xm
  have h1m : 0 < 1 - lowEnergyFixedMinus R := by linarith
  have h1mR : 0 < 1 - lowEnergyFixedMinus R - R := by linarith
  rw [lowEnergyRateConst_eq]; positivity

/-- Both `X⁻` and `X⁺` are fixed points of `lowEnergyFstMap R` for `0 < R < 1 / 4`. -/
theorem lowEnergyFstMap_fixed {R : ℝ} (hR₀ : 0 < R) (hR₁ : R < 1 / 4) :
    Function.IsFixedPt (lowEnergyFstMap R) (lowEnergyFixedMinus R) ∧
      Function.IsFixedPt (lowEnergyFstMap R) (lowEnergyFixedPlus R) := by
  obtain ⟨hsum, hmul⟩ := lowEnergyFixed_sum_mul hR₁.le
  obtain ⟨_, hR_xm, _, _, hxp_lt, _⟩ := lowEnergyFixed_chain hR₀ hR₁
  refine ⟨?_, ?_⟩
  · rw [Function.IsFixedPt, lowEnergyFstMap_apply, div_eq_iff (by linarith)]
    nlinarith [hsum, hmul]
  · rw [Function.IsFixedPt, lowEnergyFstMap_apply, div_eq_iff (by linarith)]
    nlinarith [hsum, hmul]

/-- Complete characterization of fixed points of `lowEnergyMap R α` on the horizontal line `Y = 0`
for `R ∈ (0, 1 / 4)`: they are precisely `(X⁻, 0)` and `(X⁺, 0)`. -/
theorem lowEnergyMap_isFixedPt_snd_zero_iff {R α x : ℝ} (hR₀ : 0 < R) (hR₁ : R < 1 / 4) :
    Function.IsFixedPt (lowEnergyMap R α) (x, 0) ↔
      x = lowEnergyFixedMinus R ∨ x = lowEnergyFixedPlus R := by
  obtain ⟨hsum, hmul⟩ := lowEnergyFixed_sum_mul hR₁.le
  obtain ⟨hfix_m, hfix_p⟩ := lowEnergyFstMap_fixed hR₀ hR₁
  constructor
  · intro hfix
    have hx : lowEnergyFstMap R x = x := by
      simpa [lowEnergyMap_snd_zero] using congr_arg Prod.fst hfix
    rw [lowEnergyFstMap_apply] at hx
    by_cases hden : 1 - x - R = 0
    · rw [hden, div_zero] at hx; linarith
    · rw [div_eq_iff hden] at hx
      have hquad : (x - lowEnergyFixedMinus R) * (x - lowEnergyFixedPlus R) = 0 := by
        linear_combination hx - x * hsum + hmul
      exact (mul_eq_zero.mp hquad).imp sub_eq_zero.mp sub_eq_zero.mp
  · rintro (rfl | rfl) <;> (ext <;> simp [lowEnergyMap_snd_zero, hfix_m.eq, hfix_p.eq])

private theorem lowEnergyFstMap_diff_identities {R x : ℝ} (hR₁ : R ≤ 1 / 4)
    (hden : 1 - x - R ≠ 0) :
    lowEnergyFstMap R x - lowEnergyFixedMinus R =
        lowEnergyFixedMinus R ^ 2 * (x - lowEnergyFixedMinus R) / (1 - x - R) ∧
      lowEnergyFixedPlus R - lowEnergyFstMap R x =
        lowEnergyFixedPlus R ^ 2 * (lowEnergyFixedPlus R - x) / (1 - x - R) := by
  obtain ⟨hsum, hmul⟩ := lowEnergyFixed_sum_mul hR₁
  rw [lowEnergyFstMap_apply]
  refine ⟨?_, ?_⟩
  · field_simp [hden]
    linear_combination (x - 1 - lowEnergyFixedMinus R) * hmul -
      lowEnergyFixedMinus R * (x - 1 - lowEnergyFixedMinus R) * hsum
  · field_simp [hden]
    linear_combination (1 - x + lowEnergyFixedPlus R) * hmul -
      lowEnergyFixedPlus R * (1 - x + lowEnergyFixedPlus R) * hsum

private theorem lowEnergyFstMap_mapsTo_Ico {R : ℝ} (hR₀ : 0 < R) (hR₁ : R < 1 / 4) :
    Set.MapsTo (lowEnergyFstMap R) (Set.Ico 0 (lowEnergyFixedPlus R))
      (Set.Ico 0 (lowEnergyFixedPlus R)) := by
  obtain ⟨_, _, _, hhalf_xp, hxp_lt, _⟩ := lowEnergyFixed_chain hR₀ hR₁
  intro x hx
  have h1x : 0 < 1 - x := by linarith [hx.2]
  have hden : 0 < 1 - x - R := by linarith [hx.2]
  obtain ⟨_, hdiff_p⟩ := lowEnergyFstMap_diff_identities hR₁.le hden.ne'
  have hxp_pos : 0 < lowEnergyFixedPlus R := by linarith
  have hsub : 0 < lowEnergyFixedPlus R - x := sub_pos.mpr hx.2
  exact ⟨by rw [lowEnergyFstMap_apply]; positivity,
    sub_pos.mp (by rw [hdiff_p]; positivity)⟩

private theorem lowEnergyFstMap_iterate_ratio {R x₀ : ℝ} (hR₀ : 0 < R) (hR₁ : R < 1 / 4)
    (hx₀ : x₀ ∈ Set.Ico 0 (lowEnergyFixedPlus R)) (n : ℕ) :
    let xm := lowEnergyFixedMinus R
    let xp := lowEnergyFixedPlus R
    let xn := (lowEnergyFstMap R)^[n] x₀
    xn ∈ Set.Ico 0 xp ∧
      (xn - xm) / (xp - xn) = ((xm / xp) ^ 2) ^ n * ((x₀ - xm) / (xp - x₀)) := by
  intro xm xp
  induction n with
  | zero => exact ⟨hx₀, by simp⟩
  | succ n ih =>
    obtain ⟨hxn_mem, hxn_eq⟩ := ih
    refine ⟨by rw [Function.iterate_succ_apply']; exact lowEnergyFstMap_mapsTo_Ico hR₀ hR₁ hxn_mem,
      ?_⟩
    rw [Function.iterate_succ_apply']
    set xn := (lowEnergyFstMap R)^[n] x₀
    obtain ⟨_, _, _, hhalf_xp, hxp_lt, _⟩ := lowEnergyFixed_chain hR₀ hR₁
    have hden : 0 < 1 - xn - R := by linarith [hxn_mem.2]
    have hxp_pos : 0 < xp := by linarith
    have hxp_sub : xp - xn ≠ 0 := (sub_pos.mpr hxn_mem.2).ne'
    obtain ⟨hdiff_m, hdiff_p⟩ := lowEnergyFstMap_diff_identities hR₁.le hden.ne'
    have hdiff_m' : lowEnergyFstMap R xn - xm = xm ^ 2 * (xn - xm) / (1 - xn - R) := hdiff_m
    have hdiff_p' : xp - lowEnergyFstMap R xn = xp ^ 2 * (xp - xn) / (1 - xn - R) := hdiff_p
    have hstep :
        (lowEnergyFstMap R xn - xm) / (xp - lowEnergyFstMap R xn) =
          (xm / xp) ^ 2 * ((xn - xm) / (xp - xn)) := by
      rw [hdiff_m', hdiff_p']; field_simp [hden.ne', hxp_pos.ne', hxp_sub]
    rw [hstep, hxn_eq, pow_succ']; ring

private theorem lowEnergyFstMap_iterate_dist_le {R x₀ : ℝ} (hR₀ : 0 < R) (hR₁ : R < 1 / 4)
    (hx₀ : x₀ ∈ Set.Ico 0 (lowEnergyFixedPlus R)) (n : ℕ) :
    let xm := lowEnergyFixedMinus R
    let xp := lowEnergyFixedPlus R
    |(lowEnergyFstMap R)^[n] x₀ - xm| ≤
      xp * (((xm / xp) ^ 2) ^ n * (|x₀ - xm| / (xp - x₀))) := by
  intro xm xp
  obtain ⟨hxn_mem, hratio⟩ := lowEnergyFstMap_iterate_ratio hR₀ hR₁ hx₀ n
  set xn := (lowEnergyFstMap R)^[n] x₀
  have hxp_sub : 0 < xp - xn := sub_pos.mpr hxn_mem.2
  have hxp_sub₀ : 0 < xp - x₀ := sub_pos.mpr hx₀.2
  have h := congr_arg abs hratio
  rw [abs_div, abs_of_pos hxp_sub, div_eq_iff hxp_sub.ne'] at h
  calc
    |xn - xm| = (xp - xn) * (((xm / xp) ^ 2) ^ n * (|x₀ - xm| / (xp - x₀))) := by
      rw [h, abs_mul, abs_of_nonneg (pow_nonneg (sq_nonneg _) n), abs_div, abs_of_pos hxp_sub₀]
      ring
    _ ≤ xp * (((xm / xp) ^ 2) ^ n * (|x₀ - xm| / (xp - x₀))) :=
      mul_le_mul_of_nonneg_right (by linarith [hxn_mem.1]) (by positivity)

private theorem lowEnergyFixed_ratio_sq {R : ℝ} (hR₀ : 0 < R) (hR₄ : R < 1 / 4) :
    0 < (lowEnergyFixedMinus R / lowEnergyFixedPlus R) ^ 2 ∧
      (lowEnergyFixedMinus R / lowEnergyFixedPlus R) ^ 2 < 1 := by
  obtain ⟨_, hR_xm, hxm_half, hhalf_xp, _, _⟩ := lowEnergyFixed_chain hR₀ hR₄
  have hdiv_pos : 0 < lowEnergyFixedMinus R / lowEnergyFixedPlus R :=
    div_pos (lt_trans hR₀ hR_xm) (by linarith)
  have hdiv_lt : lowEnergyFixedMinus R / lowEnergyFixedPlus R < 1 :=
    (div_lt_one (by linarith)).mpr (by linarith)
  exact ⟨sq_pos_of_pos hdiv_pos, by nlinarith⟩

private theorem lowEnergyMap_tendsto_sndFactor {R α : ℝ} {p₀ : ℝ × ℝ}
    (hR₀ : 0 < R) (hR₄ : R < 1 / 4) (hx₀ : p₀.1 ∈ Set.Ico 0 (lowEnergyFixedPlus R)) :
    Filter.Tendsto
      (fun n ↦ (R / α ^ 2) * ((lowEnergyMap R α)^[n] p₀).1 /
        ((1 - ((lowEnergyMap R α)^[n] p₀).1) * (1 - ((lowEnergyMap R α)^[n] p₀).1 - R) ^ 2))
      Filter.atTop (nhds (lowEnergyRateConst R α)) := by
  obtain ⟨_, hR_xm, hxm_half, hhalf_xp, _, _⟩ := lowEnergyFixed_chain hR₀ hR₄
  obtain ⟨hq₁_pos, hq₁_lt⟩ := lowEnergyFixed_ratio_sq hR₀ hR₄
  set xm := lowEnergyFixedMinus R
  set xp := lowEnergyFixedPlus R
  set q₁ := (xm / xp) ^ 2
  set K₁ := xp * (|p₀.1 - xm| / (xp - p₀.1)) + 1
  have hx_tend : Filter.Tendsto (fun n ↦ ((lowEnergyMap R α)^[n] p₀).1)
      Filter.atTop (nhds xm) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n ↦ K₁ * q₁ ^ n) (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · rw [Real.norm_eq_abs, lowEnergyMap_iterate_fst]
      calc
        |(lowEnergyFstMap R)^[n] p₀.1 - xm|
            ≤ (xp * (|p₀.1 - xm| / (xp - p₀.1))) * q₁ ^ n := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using
            lowEnergyFstMap_iterate_dist_le hR₀ hR₄ hx₀ n
        _ ≤ K₁ * q₁ ^ n :=
          mul_le_mul_of_nonneg_right (by dsimp only [K₁]; linarith) (pow_nonneg hq₁_pos.le n)
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq₁_pos.le hq₁_lt).const_mul K₁
  set g : ℝ → ℝ := fun x ↦ (R / α ^ 2) * x / ((1 - x) * (1 - x - R) ^ 2)
  have hg_cont : ContinuousAt g xm := by
    have hden_ne : (1 - xm) * (1 - xm - R) ^ 2 ≠ 0 :=
      mul_ne_zero (by linarith) (pow_ne_zero 2 (by linarith))
    fun_prop (disch := assumption)
  rw [lowEnergyRateConst_eq]
  exact hg_cont.tendsto.comp hx_tend

/-- Counterexample on genuine parameters (`R = 7 / 64 ∈ (0, 1 / 4)`, `α = 9 / 10 ∈ (0, 1)`) showing
that `C(R, α) < 1` holds while the initial point `(X⁺, 0) ∈ [0, 1) × [0, ∞)` is fixed and therefore
does not converge to `(X⁻, 0)`. -/
theorem erratum_thm3_initial_interval_counterexample :
    let R : ℝ := 7 / 64
    let α : ℝ := 9 / 10
    let p₀ : ℝ × ℝ := (lowEnergyFixedPlus R, 0)
    R ∈ Set.Ioo 0 (1 / 4) ∧
      α ∈ Set.Ioo 0 1 ∧
      lowEnergyRateConst R α < 1 ∧
      p₀.1 ∈ Set.Ico 0 1 ∧ 0 ≤ p₀.2 ∧
      (∀ n : ℕ, (lowEnergyMap R α)^[n] p₀ = p₀) ∧
      ¬ Filter.Tendsto (fun n ↦ (lowEnergyMap R α)^[n] p₀)
          Filter.atTop (nhds (lowEnergyFixedMinus R, 0)) := by
  intro R α p₀
  have hsqrt : Real.sqrt (1 - 4 * R) = 3 / 4 := by
    rw [show (1 : ℝ) - 4 * R = (3 / 4) ^ 2 by norm_num [R], Real.sqrt_sq (by norm_num)]
  have hxm : lowEnergyFixedMinus R = 1 / 8 := by rw [lowEnergyFixedMinus_eq, hsqrt]; norm_num
  have hxp : lowEnergyFixedPlus R = 7 / 8 := by rw [lowEnergyFixedPlus_eq, hsqrt]; norm_num
  have hR : R ∈ Set.Ioo 0 (1 / 4) := by norm_num [R]
  have hα : α ∈ Set.Ioo 0 1 := by norm_num [α]
  have hC : lowEnergyRateConst R α < 1 := by rw [lowEnergyRateConst_eq, hxm]; norm_num [R, α]
  have hp₀_fix : Function.IsFixedPt (lowEnergyMap R α) p₀ :=
    (lowEnergyMap_isFixedPt_snd_zero_iff hR.1 hR.2).mpr (Or.inr rfl)
  have hiter : ∀ n : ℕ, (lowEnergyMap R α)^[n] p₀ = p₀ := fun n ↦ hp₀_fix.iterate n
  refine ⟨hR, hα, hC, by dsimp only [p₀]; rw [hxp]; norm_num, by norm_num [p₀], hiter, ?_⟩
  intro htend
  have hconst : Filter.Tendsto (fun _ : ℕ ↦ p₀) Filter.atTop (nhds p₀) := tendsto_const_nhds
  have heq : p₀ = (lowEnergyFixedMinus R, 0) :=
    tendsto_nhds_unique (by simpa [hiter] using htend) hconst |>.symm
  have h1 := congr_arg Prod.fst heq
  dsimp only [p₀] at h1; rw [hxp, hxm] at h1; norm_num at h1

/-- Instability of `X⁺` along the invariant horizontal manifold `Y = 0`: every point in
`(X⁻, X⁺)` arbitrarily close to `X⁺` converges to `X⁻ ≠ X⁺` under `lowEnergyFstMap R`. -/
theorem lowEnergyFixedPlus_unstable_on_snd_zero {R : ℝ} (hR₀ : 0 < R) (hR₁ : R < 1 / 4) :
    ∃ ε > 0, ∀ δ > 0, ∃ x₀ ∈ Set.Ico 0 (lowEnergyFixedPlus R),
      |x₀ - lowEnergyFixedPlus R| < δ ∧
        ∃ n : ℕ, ε ≤ |(lowEnergyFstMap R)^[n] x₀ - lowEnergyFixedPlus R| := by
  obtain ⟨_, _, hxm_half, hhalf_xp, _, _⟩ := lowEnergyFixed_chain hR₀ hR₁
  obtain ⟨hq_pos, hq_lt_one⟩ := lowEnergyFixed_ratio_sq hR₀ hR₁
  set xm := lowEnergyFixedMinus R
  set xp := lowEnergyFixedPlus R
  have hgap : 0 < (xp - xm) / 2 := by linarith
  refine ⟨(xp - xm) / 2, hgap, fun δ hδ ↦ ?_⟩
  set η := min (δ / 2) ((xp - xm) / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ) hgap
  set x₀ := xp - η
  have hx₀_mem : x₀ ∈ Set.Ico 0 xp := ⟨by linarith [min_le_right (δ / 2) ((xp - xm) / 2)],
    by linarith⟩
  refine ⟨x₀, hx₀_mem, ?_, ?_⟩
  · rw [show x₀ - xp = -η by ring, abs_neg, abs_of_pos hη_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  · have htend : Filter.Tendsto (fun n : ℕ ↦ xp * (((xm / xp) ^ 2) ^ n * (|x₀ - xm| / (xp - x₀))))
        Filter.atTop (nhds 0) := by
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt_one
      simpa using (hpow.mul_const (|x₀ - xm| / (xp - x₀))).const_mul xp
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hgap)).exists
    have hlt_gap := lt_of_le_of_lt (lowEnergyFstMap_iterate_dist_le hR₀ hR₁ hx₀_mem n) hn
    rw [abs_lt] at hlt_gap
    exact ⟨n, le_abs.mpr (Or.inr (by linarith [hlt_gap.2]))⟩

/-- Global dynamics of `lowEnergyMap R α` on `[0, X⁺) × [0, ∞)` when `R, α ∈ (0, 1)`, `R < 1 / 4`,
and `lowEnergyRateConst R α < 1`: the entire forward orbit remains in `[0, X⁺) × [0, ∞)` with
nonzero denominators and converges exponentially fast to `(X⁻, 0)`. -/
theorem lowEnergyMap_dynamics {R α : ℝ} {p₀ : ℝ × ℝ}
    (hR : R ∈ Set.Ioo 0 1) (hα : α ∈ Set.Ioo 0 1) (hR₄ : R < 1 / 4)
    (hC : lowEnergyRateConst R α < 1)
    (hx₀ : p₀.1 ∈ Set.Ico 0 (lowEnergyFixedPlus R)) (hy₀ : 0 ≤ p₀.2) :
    (∀ n : ℕ,
      let q := (lowEnergyMap R α)^[n] p₀
      q.1 ∈ Set.Ico 0 (lowEnergyFixedPlus R) ∧ 0 ≤ q.2 ∧
        1 - q.1 ≠ 0 ∧ 1 - q.1 - R ≠ 0) ∧
    (∃ M > 0, ∃ ρ ∈ Set.Ioo 0 1, ∀ n : ℕ,
      ‖(lowEnergyMap R α)^[n] p₀ - (lowEnergyFixedMinus R, 0)‖ ≤ M * ρ ^ n) ∧
    Filter.Tendsto (fun n ↦ (lowEnergyMap R α)^[n] p₀)
      Filter.atTop (nhds (lowEnergyFixedMinus R, 0)) := by
  obtain ⟨_, hR_xm, hxm_half, hhalf_xp, hxp_lt, _⟩ := lowEnergyFixed_chain hR.1 hR₄
  obtain ⟨hq₁_pos, hq₁_lt⟩ := lowEnergyFixed_ratio_sq hR.1 hR₄
  set xm := lowEnergyFixedMinus R
  set xp := lowEnergyFixedPlus R
  have hxp_pos : 0 < xp := by linarith
  have hy_nonneg : ∀ n : ℕ, 0 ≤ ((lowEnergyMap R α)^[n] p₀).2 := by
    intro n
    induction n with
    | zero => exact hy₀
    | succ n ih =>
      rw [Function.iterate_succ_apply', lowEnergyMap_snd, lowEnergyMap_iterate_fst]
      obtain ⟨hxn, _⟩ := lowEnergyFstMap_iterate_ratio hR.1 hR₄ hx₀ n
      have h1 : 0 < 1 - (lowEnergyFstMap R)^[n] p₀.1 := by linarith [hxn.2]
      have h2 : 0 < 1 - (lowEnergyFstMap R)^[n] p₀.1 - R := by linarith [hxn.2]
      have hxn₀ : 0 ≤ (lowEnergyFstMap R)^[n] p₀.1 := hxn.1
      have hR₀ : 0 < R := hR.1
      positivity
  have horbit : ∀ n : ℕ,
      let q := (lowEnergyMap R α)^[n] p₀
      q.1 ∈ Set.Ico 0 xp ∧ 0 ≤ q.2 ∧ 1 - q.1 ≠ 0 ∧ 1 - q.1 - R ≠ 0 := fun n ↦ by
    dsimp only; rw [lowEnergyMap_iterate_fst]
    obtain ⟨hxn, _⟩ := lowEnergyFstMap_iterate_ratio hR.1 hR₄ hx₀ n
    exact ⟨hxn, hy_nonneg n, by linarith [hxn.2], by linarith [hxn.2]⟩
  set q₁ := (xm / xp) ^ 2
  set K₁ := xp * (|p₀.1 - xm| / (xp - p₀.1)) + 1
  have hxp_sub₀ : 0 < xp - p₀.1 := sub_pos.mpr hx₀.2
  have hK₁_pos : 0 < K₁ := by positivity
  have hx_bound : ∀ n : ℕ, |((lowEnergyMap R α)^[n] p₀).1 - xm| ≤ K₁ * q₁ ^ n := fun n ↦ by
    rw [lowEnergyMap_iterate_fst]
    calc
      |(lowEnergyFstMap R)^[n] p₀.1 - xm|
          ≤ (xp * (|p₀.1 - xm| / (xp - p₀.1))) * q₁ ^ n := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          lowEnergyFstMap_iterate_dist_le hR.1 hR₄ hx₀ n
      _ ≤ K₁ * q₁ ^ n :=
        mul_le_mul_of_nonneg_right (by dsimp only [K₁]; linarith) (pow_nonneg hq₁_pos.le n)
  set g : ℝ → ℝ := fun x ↦ (R / α ^ 2) * x / ((1 - x) * (1 - x - R) ^ 2)
  have hg_tend : Filter.Tendsto (fun n ↦ g ((lowEnergyMap R α)^[n] p₀).1)
      Filter.atTop (nhds (lowEnergyRateConst R α)) :=
    lowEnergyMap_tendsto_sndFactor hR.1 hR₄ hx₀
  have hC_pos : 0 < lowEnergyRateConst R α := lowEnergyRateConst_pos hR.1 hR₄ hα.1.ne'
  set q₂ := (lowEnergyRateConst R α + 1) / 2
  have hq₂_pos : 0 < q₂ := by dsimp only [q₂]; linarith
  have hq₂_lt : q₂ < 1 := by dsimp only [q₂]; linarith
  have hC_lt_q₂ : lowEnergyRateConst R α < q₂ := by dsimp only [q₂]; linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hg_tend.eventually (gt_mem_nhds hC_lt_q₂))
  have hy_step : ∀ n : ℕ,
      ((lowEnergyMap R α)^[n + 1] p₀).2 =
        g ((lowEnergyMap R α)^[n] p₀).1 * ((lowEnergyMap R α)^[n] p₀).2 := by
    intro n
    rw [Function.iterate_succ_apply', lowEnergyMap_snd]
    dsimp only [g]; ring
  have hy_tail : ∀ k : ℕ,
      ((lowEnergyMap R α)^[N + k] p₀).2 ≤ ((lowEnergyMap R α)^[N] p₀).2 * q₂ ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_succ, hy_step (N + k)]
      have hg_le : g ((lowEnergyMap R α)^[N + k] p₀).1 ≤ q₂ :=
        (hN (N + k) (Nat.le_add_right N k)).le
      calc
        g ((lowEnergyMap R α)^[N + k] p₀).1 * ((lowEnergyMap R α)^[N + k] p₀).2
            ≤ q₂ * (((lowEnergyMap R α)^[N] p₀).2 * q₂ ^ k) :=
          mul_le_mul hg_le ih (hy_nonneg (N + k)) hq₂_pos.le
        _ = ((lowEnergyMap R α)^[N] p₀).2 * q₂ ^ (k + 1) := by ring
  set ρ := max q₁ q₂
  have hρ_pos : 0 < ρ := lt_max_of_lt_left hq₁_pos
  have hρ_lt : ρ < 1 := max_lt hq₁_lt hq₂_lt
  set S_init : Finset ℝ := (Finset.range (N + 1)).image
    (fun m ↦ ((lowEnergyMap R α)^[m] p₀).2 / ρ ^ m)
  have hS_nonempty : S_init.Nonempty :=
    ⟨((lowEnergyMap R α)^[0] p₀).2 / ρ ^ 0,
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N), rfl⟩⟩
  set K₂ := max (S_init.max' hS_nonempty) 1
  have hK₂_pos : 0 < K₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hy_bound : ∀ n : ℕ, |((lowEnergyMap R α)^[n] p₀).2| ≤ K₂ * ρ ^ n := by
    intro n
    rw [abs_of_nonneg (hy_nonneg n)]
    by_cases hn : n ≤ N
    · have hmem : ((lowEnergyMap R α)^[n] p₀).2 / ρ ^ n ∈ S_init :=
        Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), rfl⟩
      exact (div_le_iff₀ (pow_pos hρ_pos n)).mp
        (le_trans (Finset.le_max' S_init _ hmem) (le_max_left _ _))
    · push Not at hn
      obtain ⟨k, rfl⟩ : ∃ k, n = N + k := ⟨n - N, (Nat.add_sub_of_le hn.le).symm⟩
      have hmemN : ((lowEnergyMap R α)^[N] p₀).2 / ρ ^ N ∈ S_init :=
        Finset.mem_image.mpr ⟨N, Finset.mem_range.mpr (Nat.lt_succ_self N), rfl⟩
      have hN_le : ((lowEnergyMap R α)^[N] p₀).2 ≤ K₂ * ρ ^ N :=
        (div_le_iff₀ (pow_pos hρ_pos N)).mp
          (le_trans (Finset.le_max' S_init _ hmemN) (le_max_left _ _))
      have hq₂_ρ : q₂ ^ k ≤ ρ ^ k := pow_le_pow_left₀ hq₂_pos.le (le_max_right q₁ q₂) k
      calc
        ((lowEnergyMap R α)^[N + k] p₀).2
            ≤ ((lowEnergyMap R α)^[N] p₀).2 * q₂ ^ k := hy_tail k
        _ ≤ (K₂ * ρ ^ N) * ρ ^ k :=
          mul_le_mul hN_le hq₂_ρ (pow_nonneg hq₂_pos.le k) (by positivity)
        _ = K₂ * ρ ^ (N + k) := by rw [mul_assoc, ← pow_add]
  set M := K₁ + K₂
  have hM_pos : 0 < M := add_pos hK₁_pos hK₂_pos
  have hnorm_bound : ∀ n : ℕ,
      ‖(lowEnergyMap R α)^[n] p₀ - (xm, 0)‖ ≤ M * ρ ^ n := by
    intro n
    have hq₁_ρ : q₁ ^ n ≤ ρ ^ n := pow_le_pow_left₀ hq₁_pos.le (le_max_left q₁ q₂) n
    have hx_n : |((lowEnergyMap R α)^[n] p₀).1 - xm| ≤ K₁ * ρ ^ n :=
      le_trans (hx_bound n) (mul_le_mul_of_nonneg_left hq₁_ρ hK₁_pos.le)
    have hy_n : |((lowEnergyMap R α)^[n] p₀).2 - 0| ≤ K₂ * ρ ^ n := by simpa using hy_bound n
    rw [Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
    calc
      max |((lowEnergyMap R α)^[n] p₀).1 - xm| |((lowEnergyMap R α)^[n] p₀).2 - 0|
          ≤ max (K₁ * ρ ^ n) (K₂ * ρ ^ n) := max_le_max hx_n hy_n
      _ ≤ K₁ * ρ ^ n + K₂ * ρ ^ n :=
        max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
      _ = M * ρ ^ n := by dsimp only [M]; ring
  have htend_full : Filter.Tendsto (fun n ↦ (lowEnergyMap R α)^[n] p₀)
      Filter.atTop (nhds (xm, 0)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_bound ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt).const_mul M
  exact ⟨horbit, ⟨M, hM_pos, ρ, ⟨hρ_pos, hρ_lt⟩, hnorm_bound⟩, htend_full⟩

/-- Forward invariance and explicit iterate formula on the vertical line `X = X⁻`. -/
theorem lowEnergyMap_mapsTo_vertical_minus {R α : ℝ} (hR₀ : 0 < R) (hR₁ : R < 1 / 4) :
    Set.MapsTo (lowEnergyMap R α)
      {p : ℝ × ℝ | p.1 = lowEnergyFixedMinus R ∧ 0 ≤ p.2}
      {p : ℝ × ℝ | p.1 = lowEnergyFixedMinus R ∧ 0 ≤ p.2} ∧
    ∀ y : ℝ, ∀ n : ℕ,
      (lowEnergyMap R α)^[n] (lowEnergyFixedMinus R, y) =
        (lowEnergyFixedMinus R, (lowEnergyRateConst R α) ^ n * y) := by
  obtain ⟨hfix_m, _⟩ := lowEnergyFstMap_fixed hR₀ hR₁
  obtain ⟨_, hR_xm, hxm_half, _, _, _⟩ := lowEnergyFixed_chain hR₀ hR₁
  have hstep : ∀ y : ℝ,
      lowEnergyMap R α (lowEnergyFixedMinus R, y) =
        (lowEnergyFixedMinus R, lowEnergyRateConst R α * y) := by
    intro y
    ext
    · simp [lowEnergyMap_fst, hfix_m.eq]
    · rw [lowEnergyMap_snd, lowEnergyRateConst_eq]; ring
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨rfl, hy⟩
    rw [hstep]
    have hxm_pos : 0 < lowEnergyFixedMinus R := lt_trans hR₀ hR_xm
    have h1 : 0 < 1 - lowEnergyFixedMinus R := by linarith
    have h2 : 0 < 1 - lowEnergyFixedMinus R - R := by linarith
    have hC_nn : 0 ≤ lowEnergyRateConst R α := by rw [lowEnergyRateConst_eq]; positivity
    exact ⟨rfl, mul_nonneg hC_nn hy⟩
  · intro y n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, hstep, pow_succ']
      ext <;> simp [mul_assoc]

/-- Forward invariance of the vertical separatrix ray `X = X⁺, Y ≥ 0`. -/
theorem lowEnergyMap_mapsTo_vertical_plus {R α : ℝ} (hR₀ : 0 < R) (hR₁ : R < 1 / 4) :
    Set.MapsTo (lowEnergyMap R α)
      {p : ℝ × ℝ | p.1 = lowEnergyFixedPlus R ∧ 0 ≤ p.2}
      {p : ℝ × ℝ | p.1 = lowEnergyFixedPlus R ∧ 0 ≤ p.2} := by
  obtain ⟨_, hfix_p⟩ := lowEnergyFstMap_fixed hR₀ hR₁
  obtain ⟨_, _, _, hhalf_xp, hxp_lt, _⟩ := lowEnergyFixed_chain hR₀ hR₁
  rintro ⟨x, y⟩ ⟨rfl, hy⟩
  refine ⟨by simp [lowEnergyMap_fst, hfix_p.eq], ?_⟩
  rw [lowEnergyMap_snd]
  have hxp_pos : 0 < lowEnergyFixedPlus R := by linarith
  have h1 : 0 < 1 - lowEnergyFixedPlus R := by linarith
  have h2 : 0 < 1 - lowEnergyFixedPlus R - R := by linarith
  positivity

/-! ### Remarks 8 and 9: exponential divergence for `C(R, α) > 1`, explicit sufficient bound, and
separatrix escape -/

/-- When `1 < lowEnergyRateConst R α`, every orbit starting in the interior `(0, X⁺) × (0, ∞)` has
second coordinate `Y_n → +∞` exponentially fast. -/
theorem lowEnergyMap_snd_tendsto_atTop_of_one_lt {R α : ℝ} {p₀ : ℝ × ℝ}
    (hR : R ∈ Set.Ioo 0 1) (hα : α ∈ Set.Ioo 0 1) (hR₄ : R < 1 / 4)
    (hC : 1 < lowEnergyRateConst R α)
    (hx₀ : p₀.1 ∈ Set.Ioo 0 (lowEnergyFixedPlus R)) (hy₀ : 0 < p₀.2) :
    (∃ c > 0, ∃ γ > 1, ∀ᶠ n in Filter.atTop,
      c * γ ^ n ≤ ((lowEnergyMap R α)^[n] p₀).2) ∧
    Filter.Tendsto (fun n ↦ ((lowEnergyMap R α)^[n] p₀).2) Filter.atTop Filter.atTop := by
  obtain ⟨_, _, _, _, hxp_lt, _⟩ := lowEnergyFixed_chain hR.1 hR₄
  have hxy_pos : ∀ n : ℕ,
      0 < ((lowEnergyMap R α)^[n] p₀).1 ∧ 0 < ((lowEnergyMap R α)^[n] p₀).2 := by
    intro n
    induction n with
    | zero => exact ⟨hx₀.1, hy₀⟩
    | succ n ih =>
      obtain ⟨hxn₀, hyn₀⟩ := ih
      obtain ⟨hxn, _⟩ := lowEnergyFstMap_iterate_ratio hR.1 hR₄ ⟨hx₀.1.le, hx₀.2⟩ n
      rw [← lowEnergyMap_iterate_fst R α n p₀] at hxn
      have h1 : 0 < 1 - ((lowEnergyMap R α)^[n] p₀).1 := by linarith [hxn.2]
      have h2 : 0 < 1 - ((lowEnergyMap R α)^[n] p₀).1 - R := by linarith [hxn.2]
      have hR₀ : 0 < R := hR.1
      have hα₀ : 0 < α := hα.1
      rw [Function.iterate_succ_apply', lowEnergyMap_fst, lowEnergyFstMap_apply, lowEnergyMap_snd]
      exact ⟨by positivity, by positivity⟩
  set g : ℝ → ℝ := fun x ↦ (R / α ^ 2) * x / ((1 - x) * (1 - x - R) ^ 2)
  have hg_tend : Filter.Tendsto (fun n ↦ g ((lowEnergyMap R α)^[n] p₀).1)
      Filter.atTop (nhds (lowEnergyRateConst R α)) :=
    lowEnergyMap_tendsto_sndFactor hR.1 hR₄ ⟨hx₀.1.le, hx₀.2⟩
  set γ := (lowEnergyRateConst R α + 1) / 2
  have hγ_gt : 1 < γ := by dsimp only [γ]; linarith
  have hγ_lt_C : γ < lowEnergyRateConst R α := by dsimp only [γ]; linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hg_tend.eventually (lt_mem_nhds hγ_lt_C))
  have hy_tail : ∀ k : ℕ,
      ((lowEnergyMap R α)^[N] p₀).2 * γ ^ k ≤ ((lowEnergyMap R α)^[N + k] p₀).2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', lowEnergyMap_snd]
      have hg_ge : γ ≤ g ((lowEnergyMap R α)^[N + k] p₀).1 :=
        (hN (N + k) (Nat.le_add_right N k)).le
      have hstep_eq :
          (R / α ^ 2) * ((lowEnergyMap R α)^[N + k] p₀).1 * ((lowEnergyMap R α)^[N + k] p₀).2 /
            ((1 - ((lowEnergyMap R α)^[N + k] p₀).1) *
              (1 - ((lowEnergyMap R α)^[N + k] p₀).1 - R) ^ 2) =
          g ((lowEnergyMap R α)^[N + k] p₀).1 * ((lowEnergyMap R α)^[N + k] p₀).2 := by
        dsimp only [g]; ring
      rw [hstep_eq]
      calc
        ((lowEnergyMap R α)^[N] p₀).2 * γ ^ (k + 1)
            = γ * (((lowEnergyMap R α)^[N] p₀).2 * γ ^ k) := by ring
        _ ≤ g ((lowEnergyMap R α)^[N + k] p₀).1 * ((lowEnergyMap R α)^[N + k] p₀).2 := by
          have hγ_pos : 0 < γ := by linarith
          exact mul_le_mul hg_ge ih
            (mul_pos (hxy_pos N).2 (pow_pos hγ_pos k)).le (le_trans hγ_pos.le hg_ge)
  set c := ((lowEnergyMap R α)^[N] p₀).2 / γ ^ N
  have hc_pos : 0 < c := div_pos (hxy_pos N).2 (pow_pos (by linarith) N)
  have hev : ∀ᶠ n in Filter.atTop, c * γ ^ n ≤ ((lowEnergyMap R α)^[n] p₀).2 := by
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = N + k := ⟨n - N, (Nat.add_sub_of_le hn).symm⟩
    have hmul : c * γ ^ (N + k) = ((lowEnergyMap R α)^[N] p₀).2 * γ ^ k := by
      dsimp only [c]
      rw [pow_add]
      have hγN : γ ^ N ≠ 0 := pow_ne_zero N (by linarith)
      field_simp [hγN]
    rw [hmul]
    exact hy_tail k
  have htend_top : Filter.Tendsto (fun n : ℕ ↦ c * γ ^ n) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc_pos (tendsto_pow_atTop_atTop_of_one_lt hγ_gt)
  exact ⟨⟨c, hc_pos, γ, hγ_gt, hev⟩, Filter.tendsto_atTop_mono' Filter.atTop hev htend_top⟩

/-- Explicit sufficient condition `R ^ 2 < α ^ 2 / 64` ensuring both `R < 1 / 4` and
`lowEnergyRateConst R α < 1` for `R, α ∈ (0, 1)`. -/
theorem lowEnergyRateConst_lt_one_of_sq_lt {R α : ℝ}
    (hR : R ∈ Set.Ioo 0 1) (hα : α ∈ Set.Ioo 0 1) (hsq : R ^ 2 < α ^ 2 / 64) :
    R < 1 / 4 ∧ lowEnergyRateConst R α < 1 := by
  have hR_sq_lt : R ^ 2 < (1 / 8 : ℝ) ^ 2 := by nlinarith [hα.1, hα.2]
  have hR_lt_eight : R < 1 / 8 := by nlinarith [hR.1]
  have hR₄ : R < 1 / 4 := by linarith
  refine ⟨hR₄, ?_⟩
  obtain ⟨hsum, hmul⟩ := lowEnergyFixed_sum_mul hR₄.le
  have hs_gt : (1 / 2 : ℝ) < Real.sqrt (1 - 4 * R) := by
    calc
      (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt (1 - 4 * R) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hxp_gt : (3 / 4 : ℝ) < lowEnergyFixedPlus R := by rw [lowEnergyFixedPlus_eq]; linarith
  have hxm_lt : lowEnergyFixedMinus R < 2 * R := by
    obtain ⟨_, hR_xm, _, _, _, _⟩ := lowEnergyFixed_chain hR.1 hR₄
    have hxm_pos : 0 < lowEnergyFixedMinus R := lt_trans hR.1 hR_xm
    nlinarith
  have h1m : (3 / 4 : ℝ) < 1 - lowEnergyFixedMinus R := by linarith
  have h1mR : (5 / 8 : ℝ) < 1 - lowEnergyFixedMinus R - R := by linarith
  have hden_gt : (1 / 32 : ℝ) <
      (1 - lowEnergyFixedMinus R) * (1 - lowEnergyFixedMinus R - R) ^ 2 := by
    have hsq_gt : (5 / 8 : ℝ) ^ 2 < (1 - lowEnergyFixedMinus R - R) ^ 2 := by nlinarith
    nlinarith
  have hnum_lt : (R / α ^ 2) * lowEnergyFixedMinus R < 1 / 32 := by
    have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα.1
    have h1 : (R / α ^ 2) * lowEnergyFixedMinus R < (R / α ^ 2) * (2 * R) :=
      mul_lt_mul_of_pos_left hxm_lt (div_pos hR.1 hα2)
    have h2 : (R / α ^ 2) * (2 * R) < 1 / 32 := by
      rw [show (R / α ^ 2) * (2 * R) = 2 * R ^ 2 / α ^ 2 by ring, div_lt_iff₀ hα2]
      linarith
    exact lt_trans h1 h2
  rw [lowEnergyRateConst_eq, div_lt_one (by linarith)]
  exact lt_trans hnum_lt hden_gt

/-- Separatrix property to the right of `X = X⁺`: for every initial point `p₀` in the open first
quadrant with `p₀.1 > X⁺` and `p₀.2 > 0`, the forward orbit under `lowEnergyMap R α` either hits a
singular denominator `(1 - X_n)(1 - X_n - R) = 0` or leaves the closed first quadrant `[0, ∞)²`
after finitely many steps. -/
theorem lowEnergyMap_escapes_of_gt_fixedPlus {R α : ℝ} {p₀ : ℝ × ℝ}
    (hR : R ∈ Set.Ioo 0 1) (hα : α ∈ Set.Ioo 0 1) (hR₄ : R < 1 / 4)
    (hx₀ : lowEnergyFixedPlus R < p₀.1) (hy₀ : 0 < p₀.2) :
    ∃ n : ℕ,
      (1 - ((lowEnergyMap R α)^[n] p₀).1) * (1 - ((lowEnergyMap R α)^[n] p₀).1 - R) = 0 ∨
        ((lowEnergyMap R α)^[n + 1] p₀).1 < 0 ∨
        ((lowEnergyMap R α)^[n + 1] p₀).2 < 0 := by
  obtain ⟨_, hR_xm, hxm_half, hhalf_xp, hxp_lt, _⟩ := lowEnergyFixed_chain hR.1 hR₄
  set xm := lowEnergyFixedMinus R
  set xp := lowEnergyFixedPlus R
  have hxm_pos : 0 < xm := lt_trans hR.1 hR_xm
  have hxp_pos : 0 < xp := by linarith
  obtain ⟨hsum, hmul⟩ := lowEnergyFixed_sum_mul hR₄.le
  have h1_xp_R : 1 - xp - R = xm ^ 2 := by nlinarith [hsum, hmul]
  set γ := (xp / xm) ^ 2
  have hγ_gt : 1 < γ := by
    have hdiv : 1 < xp / xm := (one_lt_div hxm_pos).mpr (by linarith)
    dsimp only [γ]; nlinarith
  by_contra! hall
  have hlt_1R_step : ∀ m : ℕ,
      0 < ((lowEnergyMap R α)^[m] p₀).1 → 0 < ((lowEnergyMap R α)^[m] p₀).2 →
        ((lowEnergyMap R α)^[m] p₀).1 < 1 - R := by
    intro m hqx hqy
    set q := (lowEnergyMap R α)^[m] p₀
    by_contra! hge
    obtain ⟨hden_ne, hnext_x_nn, hnext_y_nn⟩ := hall m
    rcases eq_or_lt_of_le hge with heq | hgt
    · apply hden_ne
      change (1 - q.1) * (1 - q.1 - R) = 0
      rw [← heq]; ring
    · rcases lt_trichotomy q.1 1 with hlt1 | heq1 | hgt1
      · rw [Function.iterate_succ_apply', lowEnergyMap_fst, lowEnergyFstMap_apply] at hnext_x_nn
        linarith [div_neg_of_pos_of_neg (mul_pos hR.1 (by linarith : 0 < 1 - q.1))
          (by linarith : 1 - q.1 - R < 0)]
      · apply hden_ne
        change (1 - q.1) * (1 - q.1 - R) = 0
        rw [heq1]; ring
      · rw [Function.iterate_succ_apply', lowEnergyMap_snd] at hnext_y_nn
        have hnum_pos : 0 < (R / α ^ 2) * q.1 * q.2 := by
          have hR₀ : 0 < R := hR.1
          have hα₀ : 0 < α := hα.1
          positivity
        have hden_neg : (1 - q.1) * (1 - q.1 - R) ^ 2 < 0 :=
          mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero (by linarith))
        linarith [div_neg_of_pos_of_neg hnum_pos hden_neg]
  have hstay : ∀ n : ℕ,
      let q := (lowEnergyMap R α)^[n] p₀
      xp + γ ^ n * (p₀.1 - xp) ≤ q.1 ∧ q.1 < 1 - R ∧ 0 < q.2 := by
    intro n
    induction n with
    | zero =>
      dsimp only [Function.iterate_zero_apply]
      exact ⟨by simp, hlt_1R_step 0 (lt_trans hxp_pos hx₀) hy₀, hy₀⟩
    | succ n ih =>
      obtain ⟨hlow_n, hlt_n, hqn_y⟩ := ih
      set qn := (lowEnergyMap R α)^[n] p₀
      have hqn_gt : xp < qn.1 := by
        have hpos : 0 < γ ^ n * (p₀.1 - xp) := mul_pos (pow_pos (by linarith) n) (sub_pos.mpr hx₀)
        linarith
      have hden_pos : 0 < 1 - qn.1 - R := by linarith
      have hden_lt : 1 - qn.1 - R < xm ^ 2 := by linarith [h1_xp_R]
      obtain ⟨_, hdiff_p⟩ := lowEnergyFstMap_diff_identities hR₄.le hden_pos.ne'
      have hnext_x : ((lowEnergyMap R α)^[n + 1] p₀).1 = lowEnergyFstMap R qn.1 := by
        rw [Function.iterate_succ_apply', lowEnergyMap_fst]
      have hsub_eq : lowEnergyFstMap R qn.1 - xp =
          xp ^ 2 * (qn.1 - xp) / (1 - qn.1 - R) := by linear_combination -hdiff_p
      have hlow_next : xp + γ ^ (n + 1) * (p₀.1 - xp) ≤ ((lowEnergyMap R α)^[n + 1] p₀).1 := by
        rw [hnext_x]
        have hstep_gt : γ * (qn.1 - xp) ≤ lowEnergyFstMap R qn.1 - xp := by
          rw [hsub_eq, le_div_iff₀ hden_pos]
          have hqn_sub : 0 < qn.1 - xp := sub_pos.mpr hqn_gt
          have hγ_xm : γ * xm ^ 2 = xp ^ 2 := by dsimp only [γ]; field_simp [hxm_pos.ne']
          calc
            γ * (qn.1 - xp) * (1 - qn.1 - R)
                ≤ γ * (qn.1 - xp) * xm ^ 2 :=
              (mul_lt_mul_of_pos_left hden_lt (mul_pos (by linarith) hqn_sub)).le
            _ = (γ * xm ^ 2) * (qn.1 - xp) := by ring
            _ = xp ^ 2 * (qn.1 - xp) := by rw [hγ_xm]
        have hmono : γ ^ (n + 1) * (p₀.1 - xp) ≤ γ * (qn.1 - xp) := by
          rw [pow_succ']; nlinarith [hlow_n, hγ_gt]
        linarith
      have hy_next : 0 < ((lowEnergyMap R α)^[n + 1] p₀).2 := by
        rw [Function.iterate_succ_apply', lowEnergyMap_snd]
        have h1_pos : 0 < 1 - qn.1 := by linarith [hR.1]
        have hqn_x_pos : 0 < qn.1 := lt_trans hxp_pos hqn_gt
        have hR₀ : 0 < R := hR.1
        have hα₀ : 0 < α := hα.1
        positivity
      have hnext_x_pos : 0 < ((lowEnergyMap R α)^[n + 1] p₀).1 := by
        have hpos : 0 < γ ^ (n + 1) * (p₀.1 - xp) :=
          mul_pos (pow_pos (by linarith) (n + 1)) (sub_pos.mpr hx₀)
        linarith
      exact ⟨hlow_next, hlt_1R_step (n + 1) hnext_x_pos hy_next, hy_next⟩
  have htend : Filter.Tendsto (fun n : ℕ ↦ xp + γ ^ n * (p₀.1 - xp))
      Filter.atTop Filter.atTop := by
    have hpow := Filter.Tendsto.atTop_mul_const (sub_pos.mpr hx₀)
      (tendsto_pow_atTop_atTop_of_one_lt hγ_gt)
    exact Filter.tendsto_atTop_add_const_left Filter.atTop xp hpow
  obtain ⟨N, hN⟩ := (htend.eventually (Filter.eventually_gt_atTop (1 - R))).exists
  obtain ⟨hlow_N, hlt_N, _⟩ := hstay N
  linarith

end Papers.arxiv_2403_16905
