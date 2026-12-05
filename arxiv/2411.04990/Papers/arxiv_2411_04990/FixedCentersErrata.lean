module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Karagodin, Yury Polyanskiy, Philippe
   Rigollet, "Clustering in Causal Attention Masking", arXiv:2411.04990 (v1),
   https://arxiv.org/abs/2411.04990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04990.FixedCentersTheorem

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Non-Vacuity and Source Discrepancy Witnesses for `Theorem \ref{thm:fixed_centers}` and
`Remark \ref{rem:interaction}`

Provides unconditional non-vacuity and concrete counterexample witnesses for Section 5.2 of
Karagodin, Polyanskiy, and Rigollet (`arXiv:2411.04990v1`, `main_arxiv.tex:721-746, 781-794`):

1. `Papers.«arxiv-2411.04990».thm_fixed_centers_nonvacuity`: unconditional joint-hypothesis witness
   showing that all hypotheses of `thm_fixed_centers` hold simultaneously on a non-degenerate
   2-center, 2-particle system on $\mathbb{S}^1$.
2. `Papers.«arxiv-2411.04990».thm_fixed_centers_missing_minus_sign_witness`: witness showing that
   the literal inequality `N * g((c - 2 * ε) * β ^ (-1 / 2)) < g(ε * β ^ (-1 / 2))` in
   `main_arxiv.tex:740` (missing the minus sign present in `main_arxiv.tex:1028, 1747`) holds at
   `β = 20, c = 7, N = 3, ε = tauStar 20 * √20` while `-N * g(...) < g(...)` fails.
3. `Papers.«arxiv-2411.04990».thm_fixed_centers_raw_angle_separation_counterexample`: witness
   showing that raw real separation `|θ i - θ j| > c * β ^ (-1 / 2)` without circular wrapping
   allows coincident points on $\mathbb{S}^1$ (`θ = ![0, 2 * π]`).
4. `Papers.«arxiv-2411.04990».remark_interaction_numerical_witness_and_erratum`: exact verification
   of the thresholds in `Remark \ref{rem:interaction}` (`main_arxiv.tex:793`), showing why `β = 14`
   and `N = 700` at `ε = 0.1, c = 6.5` fall outside the analytical bound `(5.3)^2 / 2 = 14.045` and
   `(0.1 / 5.5) * exp(3 * 5.3^2 / 8) < 695`, whereas `β = 15, N = 682` satisfies all inequalities.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_04990

open Filter MeasureTheory Metric Real Set Topology
open scoped BigOperators NNReal

section FixedCentersWitnessesAndDiscrepancies

private lemma sqrt_fifteen_gt_three : (3 : ℝ) < Real.sqrt 15 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma rpow_neg_half_fifteen_lt_third : (15 : ℝ) ^ (-1 / 2 : ℝ) < 1 / 3 := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num),
    ← Real.sqrt_eq_rpow]
  exact inv_lt_of_inv_lt₀ (by norm_num) (by norm_num; exact sqrt_fifteen_gt_three)

private lemma rpow_neg_half_twenty_bounds :
    (1 / 5 : ℝ) < (20 : ℝ) ^ (-1 / 2 : ℝ) ∧ (20 : ℝ) ^ (-1 / 2 : ℝ) < 1 / 4 := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num),
    ← Real.sqrt_eq_rpow]
  have h1 : (4 : ℝ) < Real.sqrt 20 := lt_sqrt_of_sq_lt (by norm_num)
  have h2 : Real.sqrt 20 < (5 : ℝ) := sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [one_div]; exact inv_lt_inv₀ (by norm_num) (by positivity) |>.mpr h2
  · rw [one_div]; exact inv_lt_inv₀ (by positivity) (by norm_num) |>.mpr h1

private lemma exp_one_gt_two_seven : (27 / 10 : ℝ) < Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

private lemma exp_one_lt_upper : Real.exp 1 < (27183 / 10000 : ℝ) := by
  linarith [Real.exp_one_lt_d9]

private lemma exp_ten_gt_thousand : (1000 : ℝ) < Real.exp 10 := by
  calc
    (1000 : ℝ) < (27 / 10 : ℝ) ^ 10 := by norm_num
    _ < (Real.exp 1) ^ 10 := pow_lt_pow_left₀ exp_one_gt_two_seven (by norm_num) (by norm_num)
    _ = Real.exp (10 * 1) := (Real.exp_nat_mul 1 10).symm
    _ = Real.exp 10 := by ring_nf

private lemma exp_ten_lt : Real.exp 10 < (22030 : ℝ) := by
  calc
    Real.exp 10 = Real.exp ((10 : ℕ) * 1) := by ring_nf
    _ = (Real.exp 1) ^ 10 := Real.exp_nat_mul 1 10
    _ < (27183 / 10000 : ℝ) ^ 10 := pow_lt_pow_left₀ exp_one_lt_upper
        (Real.exp_pos 1).le (by norm_num)
    _ < 22030 := by norm_num

/-- **Unconditional non-vacuity witness for `Theorem \ref{thm:fixed_centers}`**:
on a non-degenerate 2-center, 2-particle system (`θ = ![0, π]`, `a = ![1, 1]`, `ε = 1/10`,
`c = 13/2`, `β = 15`, `μ₀ = sphereCircleTorusMeasure 2`), every hypothesis of
`thm_fixed_centers` holds simultaneously, yielding almost-sure exponential convergence to an
`ε * β ^ (-1 / 2)`-clustered strongly stable equilibrium. -/
theorem thm_fixed_centers_nonvacuity :
    let m : ℕ := 2
    let n : ℕ := 2
    let θ : Fin m → ℝ := ![0, Real.pi]
    let a : Fin m → ℝ := ![1, 1]
    let ε : ℝ := 1 / 10
    let c : ℝ := 13 / 2
    let β : ℝ := 15
    let μ₀ : Measure (Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      sphereCircleTorusMeasure n
    (0 < m) ∧ (0 < β) ∧ (0 < ε) ∧ (∀ j : Fin m, 1 ≤ a j) ∧
      (∀ i j : Fin m, i ≠ j → c * β ^ (-1 / 2 : ℝ) < |wrapAngle (θ i - θ j)|) ∧
      (2 + 2 * ε < c) ∧
      (((n : ℝ) + ∑ j : Fin m, a j) *
          interactionH β ((c - 1 - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
        interactionH β (ε * β ^ (-1 / 2 : ℝ))) ∧
      (-((n : ℝ) + ∑ j : Fin m, a j) *
          interactionG β ((c - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
        interactionG β (ε * β ^ (-1 / 2 : ℝ))) ∧
      (μ₀ ≪ sphereCircleTorusMeasure n) ∧
      (∀ᵐ x₀ : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∂μ₀,
        ∀ φ₀ : Fin n → ℝ,
          (∀ k : Fin n, (polarSphere2D (φ₀ k) : EuclideanSpace ℝ (Fin 2)) =
            (x₀ k : EuclideanSpace ℝ (Fin 2))) →
          ∃ φ_star : Fin n → ℝ, IsStronglyStableCritPt (fixedCentersField β θ a) φ_star ∧
            (∀ k : Fin n, ∃ j : Fin m,
              |wrapAngle (φ_star k - θ j)| < ε * β ^ (-1 / 2 : ℝ) ∧
              Metric.sphericalDist 1 (polarSphere2D (φ_star k)) (polarSphere2D (θ j)) <
                ε * β ^ (-1 / 2 : ℝ)) ∧
            ∃ C > 0, ∃ α > 0, ∀ φ : ℝ → Fin n → ℝ, φ 0 = φ₀ →
              (∀ t ∈ Ici (0 : ℝ), ∀ k : Fin n,
                HasDerivWithinAt (fun s : ℝ ↦ φ s k)
                  (fixedCentersField β θ a (φ t) k) (Ici 0) t) →
              (∀ t : ℝ, 0 ≤ t → ‖φ t - φ_star‖ ≤ C * Real.exp (-α * t)) ∧
              Filter.Tendsto (fun t : ℝ ↦ fun k : Fin n ↦ polarSphere2D (φ t k))
                Filter.atTop (𝓝 (fun k : Fin n ↦ polarSphere2D (φ_star k)))) := by
  dsimp only
  let θ : Fin 2 → ℝ := ![0, Real.pi]
  let a : Fin 2 → ℝ := ![1, 1]
  have ha : ∀ j : Fin 2, 1 ≤ a j := fun j ↦ by fin_cases j <;> norm_num [a]
  have hsep : ∀ i j : Fin 2, i ≠ j →
      (13 / 2 : ℝ) * (15 : ℝ) ^ (-1 / 2 : ℝ) < |wrapAngle (θ i - θ j)| := by
    intro i j hij
    have habs : |wrapAngle (θ i - θ j)| = Real.pi := by
      have hdist : |wrapAngle (θ i - θ j)| =
          Metric.sphericalDist 1 (polarSphere2D (θ i)) (polarSphere2D (θ j)) :=
        (sphericalDist_polarSphere2D_eq_abs_wrapAngle (θ i) (θ j)).symm
      rw [hdist, sphericalDist_polarSphere2D_eq_arccos_cos]
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp [θ]
      · simp [θ]
      · exact absurd rfl hij
    rw [habs]
    have hlt : (13 / 2 : ℝ) * (15 : ℝ) ^ (-1 / 2 : ℝ) < 13 / 6 := by
      nlinarith [rpow_neg_half_fifteen_lt_third]
    linarith [Real.pi_gt_three]
  have hN_le : ((2 : ℝ) + ∑ j : Fin 2, a j) ≤
      ((1 / 10 : ℝ) / ((13 / 2 : ℝ) - 1)) *
        Real.exp (3 * ((13 / 2 : ℝ) - 1 - 2 * (1 / 10)) ^ 2 / 8) := by
    have hsum : ∑ j : Fin 2, a j = 2 := by norm_num [a]
    rw [hsum]
    have hexp_ge : Real.exp 10 ≤
        Real.exp (3 * ((13 / 2 : ℝ) - 1 - 2 * (1 / 10)) ^ 2 / 8) :=
      Real.exp_le_exp.mpr (by norm_num)
    have hexp_gt : (1000 : ℝ) <
        Real.exp (3 * ((13 / 2 : ℝ) - 1 - 2 * (1 / 10)) ^ 2 / 8) :=
      exp_ten_gt_thousand.trans_le hexp_ge
    nlinarith
  obtain ⟨hβ_pos, hc_gt, hineq_h, hineq_g, hae⟩ :=
    remark_interaction_sufficient (by decide : 0 < 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) θ a ha hN_le hsep (sphereCircleTorusMeasure 2)
      Measure.AbsolutelyContinuous.rfl
  exact ⟨by decide, hβ_pos, by norm_num, ha, hsep, hc_gt, hineq_h, hineq_g,
    Measure.AbsolutelyContinuous.rfl, hae⟩

/-- **Discrepancy witness for missing minus sign in `Theorem \ref{thm:fixed_centers}`
(`main_arxiv.tex:740`)**: at `β = 20, c = 7, N = 3, ε = tauStar 20 * √20`, the parameters satisfy
`ε > 0`, `c > 2 + 2 * ε`, `N * h((c - 1 - 2 * ε) * β ^ (-1 / 2)) < h(ε * β ^ (-1 / 2))`, and
the literal line-740 inequality `N * g((c - 2 * ε) * β ^ (-1 / 2)) < g(ε * β ^ (-1 / 2))`
(without minus sign), yet the proof's required inequality
`-N * g((c - 2 * ε) * β ^ (-1 / 2)) < g(ε * β ^ (-1 / 2))` (`main_arxiv.tex:1028, 1747`) fails
because `g(ε * β ^ (-1 / 2)) = g(tauStar 20) = 0`. -/
theorem thm_fixed_centers_missing_minus_sign_witness :
    let β : ℝ := 20
    let c : ℝ := 7
    let N : ℝ := 3
    let ε : ℝ := tauStar 20 * Real.sqrt 20
    0 < ε ∧ 2 + 2 * ε < c ∧
      N * interactionH β ((c - 1 - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
        interactionH β (ε * β ^ (-1 / 2 : ℝ)) ∧
      N * interactionG β ((c - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
        interactionG β (ε * β ^ (-1 / 2 : ℝ)) ∧
      ¬ (-N * interactionG β ((c - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
        interactionG β (ε * β ^ (-1 / 2 : ℝ))) := by
  dsimp only
  set β : ℝ := 20
  set c : ℝ := 7
  set N : ℝ := 3
  set ε : ℝ := tauStar 20 * Real.sqrt 20
  have hβ_pos : 0 < β := by norm_num
  have hs20_pos : 0 < Real.sqrt 20 := Real.sqrt_pos.mpr (by norm_num)
  have hrpow_eq : (20 : ℝ) ^ (-1 / 2 : ℝ) = (Real.sqrt 20)⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow]
  have heps_rpow : ε * (20 : ℝ) ^ (-1 / 2 : ℝ) = tauStar 20 := by
    rw [hrpow_eq]
    dsimp [ε]
    field_simp [hs20_pos.ne']
  have htau_pos : 0 < tauStar 20 := (tauStar_mem_Ioo hβ_pos).1
  have htau_lt : tauStar 20 < (Real.sqrt 20)⁻¹ := tauStar_lt_inv_sqrt (by norm_num)
  have heps_pos : 0 < ε := mul_pos htau_pos hs20_pos
  have heps_lt_one : ε < 1 := by
    dsimp [ε]
    rwa [← lt_div_iff₀ hs20_pos, one_div]
  have hc_gt : 2 + 2 * ε < c := by dsimp [c]; linarith
  obtain ⟨hr20_lo, hr20_hi⟩ := rpow_neg_half_twenty_bounds
  have hg_tau : interactionG 20 (tauStar 20) = 0 := by
    rw [interactionG_eq_cos, cos_tauStar]
    set S := Real.sqrt (4 * (20 : ℝ) ^ 2 + 1)
    have hsq : S ^ 2 = 4 * (20 : ℝ) ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have hzero : (20 : ℝ) * ((-1 + S) / (2 * 20)) ^ 2 + (-1 + S) / (2 * 20) - 20 = 0 := by
      field_simp
      nlinarith
    rw [hzero, mul_zero]
  set x₂ : ℝ := (7 - 2 * ε) * (20 : ℝ) ^ (-1 / 2 : ℝ)
  have hx₂_gt : tauStar 20 < x₂ := by
    dsimp [x₂]
    have h1 : 1 < 7 - 2 * ε := by linarith
    have h2 : tauStar 20 < 1 * (20 : ℝ) ^ (-1 / 2 : ℝ) := by rw [one_mul, hrpow_eq]; exact htau_lt
    exact h2.trans (mul_lt_mul_of_pos_right h1 (by positivity))
  have hx₂_lt_pi : x₂ < Real.pi := by
    dsimp [x₂]
    have h1 : (7 - 2 * ε) * (20 : ℝ) ^ (-1 / 2 : ℝ) < 7 * (1 / 4 : ℝ) :=
      mul_lt_mul' (by linarith) hr20_hi (by positivity) (by norm_num)
    linarith [Real.pi_gt_three]
  have hg₂_neg : interactionG 20 x₂ < 0 := interactionG_neg_of_Ioo_tauStar_pi ⟨hx₂_gt, hx₂_lt_pi⟩
  have hh_lt : 3 * interactionH 20 ((7 - 1 - 2 * ε) * (20 : ℝ) ^ (-1 / 2 : ℝ)) <
      interactionH 20 (tauStar 20) := by
    set x₁ : ℝ := (7 - 1 - 2 * ε) * (20 : ℝ) ^ (-1 / 2 : ℝ)
    have hx₁_gt : 4 / 5 < x₁ := by
      dsimp [x₁]
      have h1 : 4 < 7 - 1 - 2 * ε := by linarith
      nlinarith
    have hx₁_lt_pi : x₁ < Real.pi := by
      dsimp [x₁]
      have h1 : (7 - 1 - 2 * ε) * (20 : ℝ) ^ (-1 / 2 : ℝ) < 6 * (1 / 4 : ℝ) :=
        mul_lt_mul' (by linarith) hr20_hi (by positivity) (by norm_num)
      linarith [Real.pi_gt_three]
    have hcos_ub : Real.cos x₁ < 1 - 2 * (48 / 125 : ℝ) ^ 2 := by
      have hcos_anti := Real.strictAntiOn_cos
        ⟨by norm_num, by norm_num; linarith [Real.pi_gt_three]⟩
        ⟨by linarith, hx₁_lt_pi.le⟩ hx₁_gt
      have hsin_gt : (48 / 125 : ℝ) < Real.sin (2 / 5 : ℝ) := by
        have hsg := sin_gt_sub_cube (by norm_num : (0 : ℝ) < 2 / 5)
        linarith
      have hcos_45 : Real.cos (4 / 5 : ℝ) < 1 - 2 * (48 / 125 : ℝ) ^ 2 := by
        rw [show (4 / 5 : ℝ) = 2 * (2 / 5 : ℝ) by ring, Real.cos_two_mul, Real.cos_sq']
        nlinarith only [hsin_gt]
      exact hcos_anti.trans hcos_45
    have hexp_ub : Real.exp (20 * (Real.cos x₁ - 1)) < 1 / 140 := by
      have harg : 20 * (Real.cos x₁ - 1) < -5 := by linarith
      have hexp5 : Real.exp (-5 : ℝ) < 1 / 140 := by
        have hpow5 : (140 : ℝ) < Real.exp 5 := by
          calc
            (140 : ℝ) < (27 / 10 : ℝ) ^ 5 := by norm_num
            _ < (Real.exp 1) ^ 5 :=
              pow_lt_pow_left₀ exp_one_gt_two_seven (by norm_num) (by norm_num)
            _ = Real.exp ((5 : ℕ) * 1) := (Real.exp_nat_mul 1 5).symm
            _ = Real.exp 5 := by ring_nf
        rw [show (-5 : ℝ) = -(5 : ℝ) by ring, Real.exp_neg, one_div,
          inv_lt_inv₀ (Real.exp_pos 5) (by norm_num)]
        exact hpow5
      exact (Real.exp_lt_exp.mpr harg).trans hexp5
    have hlhs_ub : 3 * interactionH 20 x₁ < 3 / 140 := by
      rw [interactionH_apply]
      have hsin_le : Real.sin x₁ ≤ 1 := Real.sin_le_one x₁
      have hexp_pos : 0 < Real.exp (20 * (Real.cos x₁ - 1)) := Real.exp_pos _
      nlinarith only [hsin_le, hexp_pos, hexp_ub]
    have hrhs_lb : (1 / 20 : ℝ) < interactionH 20 (tauStar 20) := by
      set a₀ : ℝ := (Real.sqrt (20 + 1 / 2))⁻¹
      have ha₀_pos : 0 < a₀ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
      have ha₀_lt : a₀ < tauStar 20 := inv_sqrt_add_half_lt_tauStar (by norm_num)
      have ha₀_ge : (1 / 5 : ℝ) < a₀ := by
        dsimp [a₀]
        have hsq : Real.sqrt (20 + 1 / 2) < 5 := sqrt_lt' (by norm_num) |>.mpr (by norm_num)
        rw [one_div]
        exact inv_lt_inv₀ (by positivity) (by norm_num) |>.mpr hsq
      have ha₀_le_half : a₀ ≤ 1 / 2 := by
        dsimp [a₀]
        have hsq : (2 : ℝ) ≤ Real.sqrt (20 + 1 / 2) := le_sqrt_of_sq_le (by norm_num)
        conv_rhs => rw [one_div]
        exact inv_le_inv₀ (by positivity) (by norm_num) |>.mpr hsq
      have hh_mono : interactionH 20 a₀ < interactionH 20 (tauStar 20) :=
        strictMonoOn_interactionH_Icc_tauStar 20 ⟨ha₀_pos.le, ha₀_lt.le⟩
          ⟨(tauStar_mem_Ioo hβ_pos).1.le, le_rfl⟩ ha₀_lt
      have hh_a0 : (1 / 20 : ℝ) < interactionH 20 a₀ := by
        have hlb := lemma_interaction_lower_of_mem_Ioc (by norm_num : (0 : ℝ) ≤ 20)
          ⟨ha₀_pos, ha₀_le_half.trans (by linarith [Real.pi_gt_three])⟩
        have hexp_ge : (1 / 3 : ℝ) < Real.exp (-20 * a₀ ^ 2 / 2) := by
          have harg : (-1 : ℝ) < -20 * a₀ ^ 2 / 2 := by
            have ha₀_sq : a₀ ^ 2 = (20 + 1 / 2)⁻¹ := by
              dsimp [a₀]; rw [inv_pow, Real.sq_sqrt (by norm_num)]
            rw [ha₀_sq]; norm_num
          linarith [Real.exp_neg_one_gt_d9, Real.exp_lt_exp.mpr harg]
        have ha₀_sq_le : a₀ ^ 2 ≤ 1 / 4 := by nlinarith only [ha₀_ge, ha₀_le_half]
        have hcube : a₀ ^ 3 = a₀ * a₀ ^ 2 := by ring
        have hpoly_gt : (1 / 6 : ℝ) < a₀ - a₀ ^ 3 / 6 := by
          nlinarith only [ha₀_ge, ha₀_sq_le, hcube]
        nlinarith only [hlb, hexp_ge, hpoly_gt]
      exact hh_a0.trans hh_mono
    linarith only [hlhs_ub, hrhs_lb]
  dsimp only [β, c, N, ε]
  refine ⟨heps_pos, hc_gt, ?_, ?_, ?_⟩
  · rw [heps_rpow]
    exact hh_lt
  · rw [heps_rpow, hg_tau]
    linarith only [hg₂_neg]
  · rw [heps_rpow, hg_tau]
    linarith only [hg₂_neg]

/-- **Discrepancy witness for circular geodesic vs. unwrapped real angle separation
(`main_arxiv.tex:723`)**: interpreting $|\theta_i - \theta_j| > c \beta^{-1/2}$ as raw real
difference allows distinct angles `θ 0 = 0` and `θ 1 = 2 * π` to satisfy
`|θ 0 - θ 1| = 2 * π > c * β ^ (-1 / 2)` while representing the identical point
`polarSphere2D (θ 0) = polarSphere2D (θ 1)` on $\mathbb{S}^1$ (`|wrapAngle (θ 0 - θ 1)| = 0`). -/
theorem thm_fixed_centers_raw_angle_separation_counterexample :
    let θ : Fin 2 → ℝ := ![0, 2 * Real.pi]
    let β : ℝ := 15
    let c : ℝ := 13 / 2
    c * β ^ (-1 / 2 : ℝ) < |θ 0 - θ 1| ∧
      polarSphere2D (θ 0) = polarSphere2D (θ 1) ∧
      |wrapAngle (θ 0 - θ 1)| = 0 := by
  dsimp only
  have h1 : (13 / 2 : ℝ) * (15 : ℝ) ^ (-1 / 2 : ℝ) <
      |![(0 : ℝ), 2 * Real.pi] 0 - ![0, 2 * Real.pi] 1| := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, abs_neg,
      abs_of_pos Real.two_pi_pos]
    have hlt : (13 / 2 : ℝ) * (15 : ℝ) ^ (-1 / 2 : ℝ) < 13 / 6 := by
      nlinarith [rpow_neg_half_fifteen_lt_third]
    linarith [Real.pi_gt_three]
  refine ⟨h1, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [polarSphere2D_def]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub]
    have hwrap0 : wrapAngle (-(2 * Real.pi)) = 0 := by
      rw [wrapAngle_def]
      have hdiv : (-(2 * Real.pi) + Real.pi) / (2 * Real.pi) = -1 / 2 := by
        field_simp; ring
      rw [hdiv, show ⌊(-1 / 2 : ℝ)⌋ = (-1 : ℤ) by norm_num]
      push_cast; ring
    rw [hwrap0, abs_zero]

/-- **Numerical threshold discrepancy witness for `Remark \ref{rem:interaction}`
(`main_arxiv.tex:793`)**: at `ε = 1 / 10` and `c = 13 / 2`:
1. The exact lower threshold `(c - 1 - 2 * ε) ^ 2 / 2` equals `2809 / 200` (`14.045`), so `β = 14`
   violates `(c - 1 - 2 * ε) ^ 2 / 2 ≤ β` and `N = 700` violates
   `N ≤ (ε / (c - 1)) * exp (3 * (c - 1 - 2 * ε) ^ 2 / 8)`.
2. For any `β ≥ 2809 / 200` and `N ≤ 682`, all inequalities of `Remark \ref{rem:interaction}`
   hold. -/
theorem remark_interaction_numerical_witness_and_erratum :
    let ε : ℝ := 1 / 10
    let c : ℝ := 13 / 2
    (c - 1 - 2 * ε) ^ 2 / 2 = 2809 / 200 ∧
      ¬ ((c - 1 - 2 * ε) ^ 2 / 2 ≤ (14 : ℝ)) ∧
      ¬ ((700 : ℝ) ≤ (ε / (c - 1)) * Real.exp (3 * (c - 1 - 2 * ε) ^ 2 / 8)) ∧
      (∀ β N : ℝ, 2809 / 200 ≤ β → N ≤ 682 →
        (c - 1 - 2 * ε) ^ 2 / 2 ≤ β ∧
        N ≤ (ε / (c - 1)) * Real.exp (3 * (c - 1 - 2 * ε) ^ 2 / 8) ∧
        N * interactionH β ((c - 1 - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
          interactionH β (ε * β ^ (-1 / 2 : ℝ)) ∧
        -N * interactionG β ((c - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
          interactionG β (ε * β ^ (-1 / 2 : ℝ))) := by
  dsimp only
  have hthresh : ((13 / 2 : ℝ) - 1 - 2 * (1 / 10)) ^ 2 / 2 = 2809 / 200 := by norm_num
  have hnot_beta : ¬ (((13 / 2 : ℝ) - 1 - 2 * (1 / 10)) ^ 2 / 2 ≤ (14 : ℝ)) := by norm_num
  have hexp_ub : Real.exp (3 * ((13 / 2 : ℝ) - 1 - 2 * (1 / 10)) ^ 2 / 8) < 38500 := by
    have harg : 3 * ((13 / 2 : ℝ) - 1 - 2 * (1 / 10)) ^ 2 / 8 < 10 + 11 / 20 := by norm_num
    have hexp_half : Real.exp (11 / 20 : ℝ) < (174 / 100 : ℝ) := by
      have hexp11 : Real.exp 11 < (27183 / 10000 : ℝ) ^ 11 := by
        rw [show (11 : ℝ) = (11 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ exp_one_lt_upper (Real.exp_pos 1).le (by norm_num)
      have hpow20 : (Real.exp (11 / 20 : ℝ)) ^ 20 < (174 / 100 : ℝ) ^ 20 := by
        rw [← Real.exp_nat_mul]
        have h20 : Real.exp ((20 : ℕ) * (11 / 20 : ℝ)) = Real.exp 11 := by ring_nf
        rw [h20]
        exact hexp11.trans (by norm_num)
      exact lt_of_pow_lt_pow_left₀ 20 (by norm_num) hpow20
    calc
      Real.exp (3 * ((13 / 2 : ℝ) - 1 - 2 * (1 / 10)) ^ 2 / 8)
          < Real.exp (10 + 11 / 20 : ℝ) := Real.exp_lt_exp.mpr harg
      _ = Real.exp 10 * Real.exp (11 / 20 : ℝ) := Real.exp_add 10 (11 / 20)
      _ < 22030 * (174 / 100 : ℝ) :=
        mul_lt_mul'' exp_ten_lt hexp_half (Real.exp_pos 10).le (Real.exp_pos _).le
      _ < 38500 := by norm_num
  have hnot_N : ¬ ((700 : ℝ) ≤ ((1 / 10 : ℝ) / ((13 / 2 : ℝ) - 1)) *
      Real.exp (3 * ((13 / 2 : ℝ) - 1 - 2 * (1 / 10)) ^ 2 / 8)) := by
    have hcoeff : ((1 / 10 : ℝ) / ((13 / 2 : ℝ) - 1)) = 1 / 55 := by norm_num
    rw [hcoeff]
    linarith
  refine ⟨hthresh, hnot_beta, hnot_N, fun β N hβ hN ↦ ?_⟩
  have hβ' : ((13 / 2 : ℝ) - 1 - 2 * (1 / 10)) ^ 2 / 2 ≤ β := by linarith
  have hexp_lb : (37510 : ℝ) < Real.exp (3 * ((13 / 2 : ℝ) - 1 - 2 * (1 / 10)) ^ 2 / 8) := by
    have harg : (10 + 533 / 1000 : ℝ) ≤
        3 * ((13 / 2 : ℝ) - 1 - 2 * (1 / 10)) ^ 2 / 8 := by norm_num
    have hexp_frac : (17036 / 10000 : ℝ) < Real.exp (533 / 1000 : ℝ) := by
      have h1 : (17036 / 10000 : ℝ) <
          ∑ k ∈ Finset.range 5, (533 / 1000 : ℝ) ^ k / ↑(Nat.factorial k) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
        norm_num [Nat.factorial]
      exact h1.trans_le (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 533 / 1000) 5)
    have hexp10' : (220264 / 10 : ℝ) < Real.exp 10 := by
      calc
        (220264 / 10 : ℝ) < (27182818 / 10000000 : ℝ) ^ 10 := by norm_num
        _ < (Real.exp 1) ^ 10 := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9])
            (by norm_num) (by norm_num)
        _ = Real.exp ((10 : ℕ) * 1) := (Real.exp_nat_mul 1 10).symm
        _ = Real.exp 10 := by ring_nf
    calc
      (37510 : ℝ) < (220264 / 10 : ℝ) * (17036 / 10000 : ℝ) := by norm_num
      _ < Real.exp 10 * Real.exp (533 / 1000 : ℝ) :=
        mul_lt_mul'' hexp10' hexp_frac (by norm_num) (by norm_num)
      _ = Real.exp (10 + 533 / 1000 : ℝ) := (Real.exp_add 10 (533 / 1000)).symm
      _ ≤ Real.exp (3 * ((13 / 2 : ℝ) - 1 - 2 * (1 / 10)) ^ 2 / 8) := Real.exp_le_exp.mpr harg
  have hN' : N ≤ ((1 / 10 : ℝ) / ((13 / 2 : ℝ) - 1)) *
      Real.exp (3 * ((13 / 2 : ℝ) - 1 - 2 * (1 / 10)) ^ 2 / 8) := by
    have hcoeff : ((1 / 10 : ℝ) / ((13 / 2 : ℝ) - 1)) = 1 / 55 := by norm_num
    rw [hcoeff]
    linarith
  obtain ⟨hh, hg⟩ := lem_interaction_eq_bound (by norm_num) (by norm_num) (by norm_num) hβ' hN'
  exact ⟨hβ', hN', hh, hg⟩

end FixedCentersWitnessesAndDiscrepancies

end Papers.arxiv_2411_04990
