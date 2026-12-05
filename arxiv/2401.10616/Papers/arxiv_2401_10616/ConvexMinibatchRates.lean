module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitesh Kumar Singh, Ion Necoara, Vyacheslav
   Kungurtsev, "Mini-batch stochastic subgradient for functional constrained optimization",
   arXiv:2401.10616v1, https://arxiv.org/abs/2401.10616, DOI:
   https://doi.org/10.1080/02331934.2023.2189015. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10616.ConvexConvergence
public import Papers.arxiv_2401_10616.StochasticReformulation

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Unconditional Convex Feasibility and Section 4.1 Mini-Batch Convergence Rates

Formalization of the unconstrained domain lower bound (`objFun_sub_Fstar_ge_neg_B_infDist`,
`objFun_ge_Fstar_of_B_zero`), unconditional Theorem 4.4 feasibility convergence
(`nonstrong_convex_feasibility_unconditional`), polynomial stepsizes (`polyStepsize`), Eq. (20),
Case 1, Case 2, partition/nice-sampling mini-batch specializations, and zero-noise (`B = 0`)
interpolation rates of *Mini-batch stochastic subgradient for functional constrained optimization*
(`arXiv:2401.10616v1`, Section 4.1), proved under standard Lean axioms.

## Main declarations

- `objFun_sub_Fstar_ge_neg_B_infDist`, `objFun_ge_Fstar_of_B_zero`: domain lower bounds.
- `nonstrong_convex_feasibility_unconditional`: unconditional Theorem 4.4 feasibility rate.
- `polyStepsize`, `sum_sq_polyStepsize_le_of_gt_half`, `sum_sq_polyStepsize_half_le`,
  `convStepWeightSum_polyStepsize_ge`: polynomial stepsizes and sum estimates.
- `polyStepsize_convergence_rates`, `polyStepsize_half_convergence_rates`, `case1_rates`,
  `case2_rates`, `case1_minibatch_rates`, `case2_half_subcase_minibatch_rates`,
  `case2_smooth_subcase_minibatch_rates`, `zero_noise_minibatch_rates`,
  `zero_noise_const_stepsize_rates`: Section 4.1 convergence and mini-batch rate specializations.

## Source correspondence

- `minibatch_subgradient2022.tex`, Section 4.1, lines 550–668:
  Theorem 4.4, Eq. (20), Cases 1–2, and
  zero-noise (`B = 0`) rates.

## Formalization Notes

- For general objective functions `F` that may drop below `F^*` on `Y \ X`, Theorem 4.4's literal
  feasibility estimate fails without `∀ y ∈ Y, F^* ≤ F(y)` (see
  `thm4_4_infeasible_obj_counterexample`); `nonstrong_convex_feasibility_unconditional` provides the
  unconditional Young-inequality repair for all `q ≥ 1`. See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2401_10616

open MeasureTheory Set
open scoped BigOperators InnerProductSpace ENNReal

public section

/-! ### 1. Domain Lower Bound & Unconditional Theorem 4.4 Feasibility -/

private lemma sum_Icc_one_eq_sum_range' {M : Type*} [AddCommMonoid M] (f : ℕ → M) (k : ℕ) :
    ∑ t ∈ Finset.Icc 1 k, f t = ∑ t ∈ Finset.range k, f (t + 1) := by
  rw [← Finset.Ico_succ_right_eq_Icc 1 k, Order.succ_eq_add_one, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]; exact Finset.sum_congr rfl fun t _ ↦ congrArg f (Nat.add_comm 1 t)

private lemma weight_le_lt_one_of_open {L_cal : ℝ} {α : ℕ → ℝ} (hα₀_pos : 0 < α 0)
    (hα₀ : (L_cal = 0 ∧ α 0 < 1 / 2) ∨
      (0 < L_cal ∧ α 0 < (1 - √(max 0 (1 - L_cal))) / L_cal)) :
    0 < α 0 ∧ α 0 ≤ convStepWeight L_cal α 0 ∧ convStepWeight L_cal α 0 < 1 := by
  have hL : 0 ≤ L_cal := hα₀.elim (fun h ↦ h.1.ge) (fun h ↦ h.1.le)
  obtain ⟨h1, h2, h3⟩ := (stepsize_weight_lt_one_iff hL (α 0)).mpr
    (hα₀.elim (fun ⟨h0, hub⟩ ↦ Or.inl ⟨h0, hα₀_pos, hub⟩)
      (fun ⟨hp, hub⟩ ↦ Or.inr ⟨hp, hα₀_pos, hub⟩))
  rw [convStepWeight_def]; exact ⟨h1, h2.le, h3⟩

private lemma stepsize_weight_bounds_of_antitone' {L_cal : ℝ} (hL : 0 ≤ L_cal) {α : ℕ → ℝ}
    (hα_anti : Antitone α) (hα_pos : ∀ t, 0 < α t)
    (hα₀ : 0 < α 0 ∧ α 0 ≤ convStepWeight L_cal α 0 ∧ convStepWeight L_cal α 0 < 1)
    (t : ℕ) : 0 < α t ∧ α t ≤ convStepWeight L_cal α t ∧ convStepWeight L_cal α t < 1 := by
  have ht_le : α t ≤ α 0 := hα_anti (Nat.zero_le t)
  rw [convStepWeight_def] at hα₀ ⊢
  rcases (stepsize_weight_le_lt_one_iff hL (α 0)).mp hα₀ with
    ⟨rfl, _, hub⟩ | ⟨hLp, hL1, _, hub⟩ | ⟨hL1, _, hub⟩
  · exact (stepsize_weight_le_lt_one_iff hL (α t)).mpr
      (Or.inl ⟨rfl, hα_pos t, ht_le.trans_lt hub⟩)
  · exact (stepsize_weight_le_lt_one_iff hL (α t)).mpr
      (Or.inr (Or.inl ⟨hLp, hL1, hα_pos t, ht_le.trans_lt hub⟩))
  · exact (stepsize_weight_le_lt_one_iff hL (α t)).mpr
      (Or.inr (Or.inr ⟨hL1, hα_pos t, ht_le.trans hub⟩))

private lemma convexOn_infDist_rpow' {n : ℕ} {X : Set (Vec n)} (hX_ne : X.Nonempty)
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ univ (fun z : Vec n ↦ (Metric.infDist z X) ^ p) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  set y₁ := Optimization.metricProj X z₁; set y₂ := Optimization.metricProj X z₂
  have hy₁ := Optimization.metricProj_mem hX_ne hX_closed hX_conv z₁
  have hy₂ := Optimization.metricProj_mem hX_ne hX_closed hX_conv z₂
  have hdist : Metric.infDist (a • z₁ + b • z₂) X ≤
      a * Metric.infDist z₁ X + b * Metric.infDist z₂ X := by
    refine (?_ : _ ≤ ‖a • (z₁ - y₁) + b • (z₂ - y₂)‖).trans ((norm_add_le _ _).trans_eq ?_)
    · rw [show a • (z₁ - y₁) + b • (z₂ - y₂) = (a • z₁ + b • z₂) - (a • y₁ + b • y₂) by module,
        ← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem (hX_conv hy₁ hy₂ ha hb hab)
    · rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
        infDist_eq_norm_sub_metricProj hX_ne hX_closed hX_conv z₁,
        infDist_eq_norm_sub_metricProj hX_ne hX_closed hX_conv z₂]
  have hconv := @(convexOn_rpow hp).2 (Metric.infDist z₁ X) Metric.infDist_nonneg
    (Metric.infDist z₂ X) Metric.infDist_nonneg a b ha hb hab
  simp only [smul_eq_mul] at hconv ⊢
  exact (Real.rpow_le_rpow Metric.infDist_nonneg hdist (by linarith)).trans hconv

/-- Suboptimality lower bound `-B * dist(x, X) ≤ F(x) - F^*` from optimality of `xStar`. -/
theorem objFun_sub_Fstar_ge_neg_B_infDist {n N m : ℕ} {Y : Set (Vec n)} (hY_closed : IsClosed Y)
    (hY_conv : Convex ℝ Y) {f g : Fin N → Vec n → ℝ} (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hg : ∀ i, ConvexOn ℝ univ (g i)) {h : Fin m → Vec n → ℝ} (hh : ∀ j, ConvexOn ℝ univ (h j))
    {Fstar B L : ℝ} (hbdd : HasBoundedObjGrad Y f g Fstar B L) {xStar : Vec n}
    (hxStar : xStar ∈ optimalSet Y f g h Fstar) (x : Vec n) :
    -B * Metric.infDist x (feasibleSet Y h) ≤ objFun f g x - Fstar := by
  have hB_nn : 0 ≤ B := (hasBoundedObjGrad_def Y f g Fstar B L ▸ hbdd).1
  have hxStar' := isOptimalSol_iff.mp (mem_optimalSet_iff.mp hxStar)
  by_cases hN : N = 0
  · subst hN; have hx0 : objFun f g x = 0 := by simp [objFun_apply]
    have hs0 : Fstar = 0 := by rw [← hxStar'.2.1]; simp [objFun_apply]
    rw [hx0, hs0, sub_zero]; nlinarith [Metric.infDist_nonneg (x := x) (s := feasibleSet Y h)]
  · have : NeZero N := ⟨hN⟩; set X := feasibleSet Y h; have hX_ne : X.Nonempty := ⟨xStar, hxStar'.1⟩
    have hX_closed := isClosed_feasibleSet hY_closed hh
    have hX_conv := convex_feasibleSet hY_conv hh
    obtain ⟨sStar, hsStar_er, hns⟩ :=
      (Optimization.isMinOn_iff_exists_neg_mem_normalCone_of_finiteDimensional hX_conv
        (convexOn_objFun hf hg) hxStar'.1).mp (fun z hz ↦ hxStar'.2.1 ▸ hxStar'.2.2 z hz)
    have hsStar : sStar ∈ Optimization.hilbertSubdiff (objFun f g) xStar :=
      Optimization.hilbertSubdiff_def (objFun f g) xStar ▸ hsStar_er
    have hs_norm : ‖sStar‖ ≤ B := optPoint_grad_norm_le hf hg hbdd hxStar hsStar
    set w := Optimization.metricProj X x
    have hnc : 0 ≤ ⟪sStar, w - xStar⟫_ℝ := by
      have hle := (Optimization.mem_normalCone_iff.mp hns).2 w
        (Optimization.metricProj_mem hX_ne hX_closed hX_conv x)
      rwa [inner_neg_left, neg_nonpos] at hle
    have hcs : -B * ‖x - w‖ ≤ ⟪sStar, x - w⟫_ℝ := by
      have h1 := real_inner_le_norm (-sStar) (x - w); rw [inner_neg_left, norm_neg] at h1
      linarith [mul_le_mul_of_nonneg_right hs_norm (norm_nonneg (x - w))]
    rw [infDist_eq_norm_sub_metricProj hX_ne hX_closed hX_conv x]
    linarith [Optimization.mem_hilbertSubdiff_iff.mp hsStar x, hxStar'.2.1,
      show ⟪sStar, x - xStar⟫_ℝ = ⟪sStar, x - w⟫_ℝ + ⟪sStar, w - xStar⟫_ℝ by
        rw [← inner_add_right, sub_add_sub_cancel]]

/-- In the zero-noise regime (`B = 0`), `F^* ≤ F(y)` holds automatically across `Y`. -/
theorem objFun_ge_Fstar_of_B_zero {n N m : ℕ} {Y : Set (Vec n)} (hY_closed : IsClosed Y)
    (hY_conv : Convex ℝ Y) {f g : Fin N → Vec n → ℝ} (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hg : ∀ i, ConvexOn ℝ univ (g i)) {h : Fin m → Vec n → ℝ} (hh : ∀ j, ConvexOn ℝ univ (h j))
    {Fstar L : ℝ} (hbdd : HasBoundedObjGrad Y f g Fstar 0 L) {xStar : Vec n}
    (hxStar : xStar ∈ optimalSet Y f g h Fstar) : ∀ y ∈ Y, Fstar ≤ objFun f g y := fun y _ ↦ by
  linarith [objFun_sub_Fstar_ge_neg_B_infDist hY_closed hY_conv hf hg hh hbdd hxStar y]

private lemma young_infDist_bound {q C w B d : ℝ} (hq : 1 ≤ q) (hC : 0 < C)
    (hw : 0 ≤ w) (hB : 0 ≤ B) (hd : 0 ≤ d) :
    w * B * d ≤ (1 / 2) * C * d ^ (2 * q) + ((2 * q - 1) / (2 * q)) *
      (1 / (q * C)) ^ (1 / (2 * q - 1)) * (w * B) ^ (2 * q / (2 * q - 1)) := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq; have h2q_pos : 0 < 2 * q := by linarith
  have h2qm1_pos : 0 < 2 * q - 1 := (by linarith); have hqC_pos : 0 < q * C := mul_pos hq_pos hC
  set θ₁ : ℝ := 1 / (2 * q); set θ₂ : ℝ := (2 * q - 1) / (2 * q); set p₁ : ℝ := q * C * d ^ (2 * q)
  set p₂ : ℝ := (1 / (q * C)) ^ (1 / (2 * q - 1)) * (w * B) ^ (2 * q / (2 * q - 1))
  have hamgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := θ₁) (w₂ := θ₂) (p₁ := p₁) (p₂ := p₂)
    (div_nonneg zero_le_one h2q_pos.le) (div_nonneg h2qm1_pos.le h2q_pos.le)
    (mul_nonneg hqC_pos.le (Real.rpow_nonneg hd _))
    (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (mul_nonneg hw hB) _))
    (by change 1 / (2 * q) + (2 * q - 1) / (2 * q) = 1; field_simp [h2q_pos.ne']; ring)
  have hp₁_pow : p₁ ^ θ₁ = (q * C) ^ θ₁ * d := by
    dsimp only [p₁, θ₁]; rw [Real.mul_rpow hqC_pos.le (Real.rpow_nonneg hd _),
      ← Real.rpow_mul hd, mul_one_div_cancel h2q_pos.ne', Real.rpow_one]
  have hp₂_pow : p₂ ^ θ₂ = (1 / (q * C)) ^ θ₁ * (w * B) := by
    dsimp only [p₂, θ₁, θ₂]; rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (mul_nonneg hw hB) _), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (mul_nonneg hw hB), show (1 / (2 * q - 1)) * ((2 * q - 1) / (2 * q)) =
        1 / (2 * q) by field_simp [h2qm1_pos.ne', h2q_pos.ne'],
      show (2 * q / (2 * q - 1)) * ((2 * q - 1) / (2 * q)) = 1 by
        field_simp [h2qm1_pos.ne', h2q_pos.ne'], Real.rpow_one]
  have hc : (q * C) ^ θ₁ * (1 / (q * C)) ^ θ₁ = 1 := by
    rw [← Real.mul_rpow hqC_pos.le (by positivity), mul_one_div_cancel hqC_pos.ne', Real.one_rpow]
  have hlhs : p₁ ^ θ₁ * p₂ ^ θ₂ = w * B * d := by
    rw [hp₁_pow, hp₂_pow, show (q * C) ^ θ₁ * d * ((1 / (q * C)) ^ θ₁ * (w * B)) =
      ((q * C) ^ θ₁ * (1 / (q * C)) ^ θ₁) * (w * B * d) by ring, hc, one_mul]
  have hrhs1 : θ₁ * p₁ = (1 / 2) * C * d ^ (2 * q) := by
    dsimp only [θ₁, p₁]; field_simp [hq_pos.ne']
  rw [hlhs, hrhs1] at hamgm; dsimp only [θ₂, p₂] at hamgm; linarith

/-! ### 2. Polynomial Stepsize Schedule & Sum Bounds (Section 4.1) -/

/-- Polynomial stepsize schedule `α_k = α₀ / (k + 1)^γ`. -/
noncomputable def polyStepsize (α₀ γ : ℝ) (k : ℕ) : ℝ := α₀ / ((k : ℝ) + 1) ^ γ

/-- Definitional unfolding of `polyStepsize`. -/
theorem polyStepsize_def (α₀ γ : ℝ) (k : ℕ) :
    polyStepsize α₀ γ k = α₀ / ((k : ℝ) + 1) ^ γ := by rfl

/-- Initial value `polyStepsize α₀ γ 0 = α₀`. -/
@[simp, grind =] theorem polyStepsize_zero (α₀ γ : ℝ) : polyStepsize α₀ γ 0 = α₀ := by
  rw [polyStepsize_def, Nat.cast_zero, zero_add, Real.one_rpow, div_one]

/-- Positivity of `polyStepsize α₀ γ k` when `0 < α₀`. -/
theorem polyStepsize_pos {α₀ : ℝ} (hα₀ : 0 < α₀) (γ : ℝ) (k : ℕ) : 0 < polyStepsize α₀ γ k := by
  rw [polyStepsize_def]; exact div_pos hα₀ (Real.rpow_pos_of_pos (by positivity) γ)

/-- Monotonicity (`Antitone`) of `polyStepsize α₀ γ` when `0 < α₀` and `0 ≤ γ`. -/
theorem polyStepsize_antitone {α₀ γ : ℝ} (hα₀ : 0 < α₀) (hγ : 0 ≤ γ) :
    Antitone (polyStepsize α₀ γ) := fun a b hab ↦ by
  rw [polyStepsize_def, polyStepsize_def]
  exact div_le_div_of_nonneg_left hα₀.le (Real.rpow_pos_of_pos (by positivity) γ)
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1) hγ)

/-- Lower bound on `∑_{t=1}^k α_t` and `convStepWeightSum L_cal (polyStepsize α₀ γ) k`. -/
theorem convStepWeightSum_polyStepsize_ge {L_cal α₀ γ : ℝ} (hα₀_pos : 0 < α₀)
    (hα₀ : (L_cal = 0 ∧ α₀ < 1 / 2) ∨ (0 < L_cal ∧ α₀ < (1 - √(max 0 (1 - L_cal))) / L_cal))
    (hγ : 0 ≤ γ) {k : ℕ} (hk : 1 ≤ k) :
    α₀ * (k : ℝ) ^ (1 - γ) / (2 : ℝ) ^ γ ≤ ∑ t ∈ Finset.Icc 1 k, polyStepsize α₀ γ t ∧
      ∑ t ∈ Finset.Icc 1 k, polyStepsize α₀ γ t ≤
        convStepWeightSum L_cal (polyStepsize α₀ γ) k := by
  refine ⟨?_, ?_⟩
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)
    have hsum := Finset.sum_le_sum fun t (ht : t ∈ Finset.Icc 1 k) ↦ show
        α₀ / ((2 : ℝ) ^ γ * (k : ℝ) ^ γ) ≤ polyStepsize α₀ γ t by
      rw [polyStepsize_def]
      have ht_le : (t : ℝ) + 1 ≤ 2 * (k : ℝ) := by
        linarith [Nat.cast_le (α := ℝ).mpr (Finset.mem_Icc.mp ht).2,
          Nat.one_le_cast (α := ℝ).mpr hk]
      exact div_le_div_of_nonneg_left hα₀_pos.le (Real.rpow_pos_of_pos (by positivity) γ)
        ((Real.rpow_le_rpow (by positivity) ht_le hγ).trans_eq
          (Real.mul_rpow zero_le_two hk_pos.le))
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ γ := Real.rpow_pos_of_pos zero_lt_two γ
    have hkγ_pos : (0 : ℝ) < (k : ℝ) ^ γ := Real.rpow_pos_of_pos hk_pos γ
    exact (show α₀ * (k : ℝ) ^ (1 - γ) / (2 : ℝ) ^ γ =
      (k : ℝ) * (α₀ / ((2 : ℝ) ^ γ * (k : ℝ) ^ γ)) by
        rw [Real.rpow_sub hk_pos, Real.rpow_one]
        field_simp [h2_pos.ne', hkγ_pos.ne']).trans_le hsum
  · have hL : 0 ≤ L_cal := hα₀.elim (fun h ↦ h.1.ge) (fun h ↦ h.1.le)
    have hα₀' : 0 < polyStepsize α₀ γ 0 ∧
        polyStepsize α₀ γ 0 ≤ convStepWeight L_cal (polyStepsize α₀ γ) 0 ∧
        convStepWeight L_cal (polyStepsize α₀ γ) 0 < 1 := by
      rw [convStepWeight_def, polyStepsize_zero]
      exact weight_le_lt_one_of_open (L_cal := L_cal) (α := fun _ ↦ α₀) hα₀_pos hα₀
    have hw := stepsize_weight_bounds_of_antitone' hL (polyStepsize_antitone hα₀_pos hγ)
      (polyStepsize_pos hα₀_pos γ) hα₀'
    rw [convStepWeightSum_def]; exact Finset.sum_le_sum fun t _ ↦ (hw t).2.1

private lemma convStepWeightSum_polyStepsize_ge_half {L_cal α₀ γ : ℝ} (hα₀_pos : 0 < α₀)
    (hα₀ : (L_cal = 0 ∧ α₀ < 1 / 2) ∨ (0 < L_cal ∧ α₀ < (1 - √(max 0 (1 - L_cal))) / L_cal))
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {k : ℕ} (hk : 1 ≤ k) :
    α₀ * (k : ℝ) ^ (1 - γ) / 2 ≤ convStepWeightSum L_cal (polyStepsize α₀ γ) k := by
  have hk_rpow_pos : 0 < (k : ℝ) ^ (1 - γ) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)) _
  have h2 := convStepWeightSum_polyStepsize_ge hα₀_pos hα₀ hγ₀ hk
  exact (div_le_div_of_nonneg_left (mul_nonneg hα₀_pos.le hk_rpow_pos.le)
    (Real.rpow_pos_of_pos zero_lt_two γ)
    ((Real.rpow_le_rpow_of_exponent_le one_le_two hγ₁.le).trans_eq (Real.rpow_one 2))).trans
    (h2.1.trans h2.2)

private lemma inv_add_one_le_log_sub {u : ℝ} (hu : 0 < u) :
    1 / (u + 1) ≤ Real.log (u + 1) - Real.log u := by
  have hu1 : 0 < u + 1 := by positivity
  have hexp := Real.add_one_le_exp (-1 / (u + 1))
  rw [show -1 / (u + 1) + 1 = u / (u + 1) by field_simp [hu1.ne']; ring] at hexp
  have hlog := (Real.log_le_log (div_pos hu hu1) hexp).trans_eq (Real.log_exp _)
  rw [Real.log_div hu.ne' hu1.ne', neg_div] at hlog; linarith

/-- Uniform `O(1)` bound `∑_{t=1}^k α_t^2 ≤ α₀^2 / (2γ - 1)` for `γ > 1 / 2`. -/
theorem sum_sq_polyStepsize_le_of_gt_half (α₀ : ℝ) {γ : ℝ} (hγ : 1 / 2 < γ) (k : ℕ) :
    ∑ t ∈ Finset.range k, (polyStepsize α₀ γ (t + 1)) ^ 2 ≤ α₀ ^ 2 / (2 * γ - 1) := by
  set p : ℝ := 2 * γ - 1; have hp : 0 < p := by dsimp only [p]; linarith
  have hstep (t : ℕ) : (polyStepsize α₀ γ (t + 1)) ^ 2 ≤
      (α₀ ^ 2 / p) * (1 / ((t : ℝ) + 1) ^ p - 1 / (((t + 1 : ℕ) : ℝ) + 1) ^ p) := by
    set u : ℝ := (t : ℝ) + 1; have hu : 0 < u := by dsimp only [u]; positivity
    have hu1 : 0 < u + 1 := (by positivity); have hup : 0 < u ^ p := Real.rpow_pos_of_pos hu p
    have hu1p : 0 < (u + 1) ^ p := Real.rpow_pos_of_pos hu1 p
    rw [polyStepsize_def, show ((t + 1 : ℕ) : ℝ) + 1 = u + 1 by dsimp only [u]; push_cast; ring,
      div_pow, ← Real.rpow_natCast ((u + 1) ^ γ) 2, ← Real.rpow_mul hu1.le, Nat.cast_ofNat,
      show γ * 2 = p + 1 by dsimp only [p]; ring, Real.rpow_add_one hu1.ne' p]
    have hlog := mul_le_mul_of_nonneg_right (inv_add_one_le_log_sub hu) hp.le
    rw [← Real.log_div hu1.ne' hu.ne', one_div_mul_eq_div] at hlog
    have hexp := (Real.add_one_le_exp (p / (u + 1))).trans (Real.exp_le_exp.mpr hlog)
    rw [← Real.rpow_def_of_pos (div_pos hu1 hu) p, Real.div_rpow hu1.le hu.le] at hexp
    have htel := (mul_le_mul_of_nonneg_left (by linarith : p / (u + 1) ≤ (u + 1) ^ p / u ^ p - 1)
      (one_div_nonneg.mpr hu1p.le)).trans_eq (by field_simp [hup.ne', hu1p.ne'] :
        (1 / (u + 1) ^ p) * ((u + 1) ^ p / u ^ p - 1) = 1 / u ^ p - 1 / (u + 1) ^ p)
    have htel' : 1 / ((u + 1) ^ p * (u + 1)) ≤ (1 / u ^ p - 1 / (u + 1) ^ p) / p :=
      (le_div_iff₀ hp).mpr ((show 1 / ((u + 1) ^ p * (u + 1)) * p =
        (1 / (u + 1) ^ p) * (p / (u + 1)) by field_simp [hu1p.ne', hu1.ne']).trans_le htel)
    exact (show α₀ ^ 2 / ((u + 1) ^ p * (u + 1)) =
      α₀ ^ 2 * (1 / ((u + 1) ^ p * (u + 1))) by ring).trans_le
        ((mul_le_mul_of_nonneg_left htel' (sq_nonneg α₀)).trans_eq (by ring))
  have hsum := (Finset.sum_le_sum fun t (_ : t ∈ Finset.range k) ↦ hstep t).trans_eq
    (by rw [← Finset.mul_sum, Finset.sum_range_sub' (fun t : ℕ ↦ 1 / ((t : ℝ) + 1) ^ p) k];
        simp [Real.one_rpow] :
      ∑ t ∈ Finset.range k, (α₀ ^ 2 / p) *
        (1 / ((t : ℝ) + 1) ^ p - 1 / (((t + 1 : ℕ) : ℝ) + 1) ^ p) =
        (α₀ ^ 2 / p) * (1 - 1 / ((k : ℝ) + 1) ^ p))
  exact hsum.trans (by
    nlinarith [div_nonneg (sq_nonneg α₀) hp.le, (by positivity : 0 ≤ 1 / ((k : ℝ) + 1) ^ p)])

/-- Logarithmic bound `∑_{t=1}^k α_t^2 ≤ α₀^2 log(k + 1)` at `γ = 1 / 2`. -/
theorem sum_sq_polyStepsize_half_le (α₀ : ℝ) (k : ℕ) :
    ∑ t ∈ Finset.range k, (polyStepsize α₀ (1 / 2) (t + 1)) ^ 2 ≤
      α₀ ^ 2 * Real.log ((k : ℝ) + 1) := by
  have hstep (t : ℕ) : (polyStepsize α₀ (1 / 2) (t + 1)) ^ 2 ≤
      α₀ ^ 2 * (Real.log (((t + 1 : ℕ) : ℝ) + 1) - Real.log ((t : ℝ) + 1)) := by
    set u : ℝ := (t : ℝ) + 1; have hu : 0 < u := by dsimp only [u]; positivity
    have hu1 : 0 < u + 1 := by positivity
    rw [polyStepsize_def, show ((t + 1 : ℕ) : ℝ) + 1 = u + 1 by dsimp only [u]; push_cast; ring,
      div_pow, ← Real.rpow_natCast ((u + 1) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hu1.le,
      Nat.cast_ofNat, show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
    exact (show α₀ ^ 2 / (u + 1) = α₀ ^ 2 * (1 / (u + 1)) by ring).trans_le
      (mul_le_mul_of_nonneg_left (inv_add_one_le_log_sub hu) (sq_nonneg α₀))
  exact (Finset.sum_le_sum fun t (_ : t ∈ Finset.range k) ↦ hstep t).trans_eq (by
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun t : ℕ ↦ Real.log ((t : ℝ) + 1)) k]; simp)

/-! ### 3. Unconditional Feasibility, Eq. (20), Case 1, Case 2 & Mini-Batch Rates -/

private lemma noise_sq_rate_simplify {E α₀ B_cal γ C k_pow q W : ℝ} (hE : 0 ≤ E) (hα₀ : 0 < α₀)
    (hC : 0 < C) (hk : 0 < k_pow) (hq : 0 < q) (hγ₀ : 1 / 2 < γ) (hγ₁ : γ < 1)
    (hW : α₀ ^ 2 * B_cal ^ 2 ≤ W) :
    2 * (E / α₀ + α₀ * B_cal ^ 2 / (2 * γ - 1)) / k_pow ≤
        (2 / (2 * γ - 1)) * (E + W) / (α₀ * k_pow) ∧
      (2 / (C * α₀ * k_pow)) ^ (1 / q) *
          (E ^ (1 / q) + (α₀ ^ 2 * B_cal ^ 2 / (2 * γ - 1)) ^ (1 / q)) ≤
        ((2 / (2 * γ - 1)) / (C * α₀ * k_pow)) ^ (1 / q) * (E ^ (1 / q) + W ^ (1 / q)) := by
  have hp_pos : 0 < 2 * γ - 1 := by linarith
  have h1p : 1 ≤ 1 / (2 * γ - 1) := one_le_one_div hp_pos (by linarith)
  constructor
  · have hdiv := div_le_div_of_nonneg_right hW hα₀.le
    rw [show α₀ ^ 2 * B_cal ^ 2 / α₀ = α₀ * B_cal ^ 2 by field_simp [hα₀.ne']] at hdiv
    have h1 : α₀ * B_cal ^ 2 / (2 * γ - 1) ≤ (1 / (2 * γ - 1)) * (W / α₀) := by
      rw [show α₀ * B_cal ^ 2 / (2 * γ - 1) = (1 / (2 * γ - 1)) * (α₀ * B_cal ^ 2) by ring]
      exact mul_le_mul_of_nonneg_left hdiv (by positivity)
    have hnum : E / α₀ + α₀ * B_cal ^ 2 / (2 * γ - 1) ≤ (1 / (2 * γ - 1)) * ((E + W) / α₀) := by
      rw [add_div, mul_add]; linarith [le_mul_of_one_le_left (div_nonneg hE hα₀.le) h1p]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum zero_le_two) hk.le).trans_eq
      (by field_simp [hp_pos.ne', hα₀.ne', hk.ne'])
  · have hsum_q : E ^ (1 / q) + (α₀ ^ 2 * B_cal ^ 2 / (2 * γ - 1)) ^ (1 / q) ≤
        (1 / (2 * γ - 1)) ^ (1 / q) * (E ^ (1 / q) + W ^ (1 / q)) := by
      have hle1 : (α₀ ^ 2 * B_cal ^ 2 / (2 * γ - 1)) ^ (1 / q) ≤
          (1 / (2 * γ - 1)) ^ (1 / q) * W ^ (1 / q) := by
        rw [div_eq_mul_one_div, Real.mul_rpow (by positivity) (by positivity), mul_comm]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hW (one_div_nonneg.mpr hq.le)) (by positivity)
      linarith [le_mul_of_one_le_left (Real.rpow_nonneg hE (1 / q))
        (Real.one_le_rpow h1p (one_div_nonneg.mpr hq.le))]
    refine (mul_le_mul_of_nonneg_left hsum_q (by positivity)).trans_eq ?_
    rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 2; field_simp [hC.ne', hα₀.ne', hk.ne', hp_pos.ne']

section GeneralStochasticRates

variable {n N m : ℕ} {Ω₁ Ω₂ : Type*}
  [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
  [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
  (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
  {Y : Set (Vec n)} {f g : Fin N → Vec n → ℝ} {h : Fin m → Vec n → ℝ}
  {Fstar B L cbar q : ℝ} {B_h : Fin m → ℝ}
  {zeta : Ω₁ → Fin N → ℝ} {xi : Ω₂ → Fin m → ℝ} {xiBar : ℝ}

private lemma int_sspIter {α : ℕ → ℝ} {β : ℝ} {x₀ : Vec n} {k t : ℕ} (ht : t ≤ k)
    (φ : Vec n → ℝ) :
    Integrable (fun ω ↦ φ (sspIter Y f g h zeta xi α β x₀ ω t)) (trajMeasure P₁ P₂) :=
  integrable_trajMeasure_of_prefix P₁ P₂ k fun _ _ hω ↦ by
    rw [sspIter_congr_prefix Y f g h zeta xi α β x₀ t fun s hs ↦ hω s (lt_of_lt_of_le hs ht)]

private lemma int_convErgodicAvg (L_cal : ℝ) (α : ℕ → ℝ) (β : ℝ) (x₀ : Vec n) (k : ℕ)
    (φ : Vec n → ℝ) :
    Integrable (fun ω ↦ φ (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k))
      (trajMeasure P₁ P₂) :=
  integrable_trajMeasure_of_prefix P₁ P₂ k fun _ _ hω ↦ by
    congr 1; rw [convErgodicAvg_def, convErgodicAvg_def]; congr 1
    exact Finset.sum_congr rfl fun t ht ↦ by
      rw [sspIter_congr_prefix Y f g h zeta xi α β x₀ t fun s hs ↦
        hω s (lt_of_lt_of_le hs (Finset.mem_Icc.mp ht).2)]

variable [NeZero m]

/-- Unconditional convex feasibility convergence bound without any domain lower-bound hypothesis
on `objFun`: absorbing negative objective gaps via the normal-cone inequality and Young's
inequality yields sublinear convergence for all `q ≥ 1` and `k ≥ 1`. -/
theorem nonstrong_convex_feasibility_unconditional (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hf : ∀ i, ConvexOn ℝ univ (f i)) (hg : ∀ i, ConvexOn ℝ univ (g i))
    (hh : ∀ j, ConvexOn ℝ univ (h j)) (hbdd : HasBoundedObjGrad Y f g Fstar B L)
    (hbdd_h : HasBoundedConstrSubgrad Y h B_h) (hhold : HasHolderianGrowth Y h cbar q)
    (hzeta : IsUnbiasedObjSample P₁ zeta) (hxi : IsPositiveConstrSample P₂ xi xiBar)
    {α : ℕ → ℝ} (hα_anti : Antitone α) (hα_pos : ∀ t, 0 < α t)
    (hα₀ : 0 < α 0 ∧ α 0 ≤ convStepWeight (stochGradL P₁ zeta L) α 0 ∧
      convStepWeight (stochGradL P₁ zeta L) α 0 < 1)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2) {x₀ : Vec n} (hx₀ : x₀ ∈ Y)
    {xStar : Vec n} (hxStar : xStar ∈ optimalSet Y f g h Fstar) {k : ℕ} (hk : 1 ≤ k) :
    let X := feasibleSet Y h; let Xstar := optimalSet Y f g h Fstar; let μ := trajMeasure P₁ P₂
    let L_cal := stochGradL P₁ zeta L; let B_cal := stochGradB P₁ zeta B
    let C := constrStepsizeConst β (stochHolderConst P₂ xi cbar) (stochConstrB B_h xiBar)
    let S_k := convStepWeightSum L_cal α k
    let E_v0 := ∫ ω, ‖sspV Y f g h zeta xi α β x₀ ω 0 -
        Optimization.metricProj Xstar (sspV Y f g h zeta xi α β x₀ ω 0)‖ ^ 2 ∂μ
    ∫ ω, (Metric.infDist (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) X) ^ 2
        ∂μ ≤ (2 / (C * S_k)) ^ (1 / q) *
        (E_v0 + B_cal ^ 2 * ∑ t ∈ Finset.range k, (α (t + 1)) ^ 2 +
          ((2 * q - 1) / (2 * q)) * (1 / (q * C)) ^ (1 / (2 * q - 1)) *
            B ^ (2 * q / (2 * q - 1)) *
            ∑ t ∈ Finset.Icc 1 k, (convStepWeight L_cal α t) ^ (2 * q / (2 * q - 1))) ^
          (1 / q) := by
  intro X Xstar μ L_cal B_cal C S_k E_v0
  have hbdd' := hasBoundedObjGrad_def Y f g Fstar B L ▸ hbdd; have hB_nn : 0 ≤ B := hbdd'.1
  have hq : 1 ≤ q := (hasHolderianGrowth_def Y h cbar q ▸ hhold).2.1
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hL_nn : 0 ≤ L_cal := by
    dsimp only [L_cal]; rw [stochGradL_def, stochGradSqFactor_def]
    exact mul_nonneg (mul_nonneg (by positivity)
      (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hbdd'.2.1
  have hw_bd := stepsize_weight_bounds_of_antitone' hL_nn hα_anti hα_pos hα₀
  have hw_pos : ∀ t, 0 < convStepWeight L_cal α t := fun t ↦ (hw_bd t).1.trans_le (hw_bd t).2.1
  have hSk_pos : 0 < S_k := by
    dsimp only [S_k]; rw [convStepWeightSum_def]
    exact Finset.sum_pos (fun t _ ↦ hw_pos t) (Finset.nonempty_Icc.mpr hk)
  have hxi' := isPositiveConstrSample_def P₂ xi xiBar ▸ hxi
  obtain ⟨hc_pos, _, _⟩ :=
    stoch_holderian_growth P₂ hhold (fun ω₂ j ↦ (hxi'.1 ω₂ j).1) hxi'.2
  have hC_pos : 0 < C := constrStepsizeConst_pos hβ₀ hβ₂ hc_pos (stochConstrB_pos P₂ hbdd_h hxi)
  set r_exp : ℝ := 2 * q / (2 * q - 1)
  set K_q : ℝ := ((2 * q - 1) / (2 * q)) * (1 / (q * C)) ^ (1 / (2 * q - 1)) * B ^ r_exp
  have hKq_nn : 0 ≤ K_q := mul_nonneg (mul_nonneg (div_nonneg (by linarith) (by positivity))
    (Real.rpow_nonneg (by positivity) _)) (Real.rpow_nonneg hB_nn _)
  have htel (m_step : ℕ) :
      (∫ ω, ‖sspV Y f g h zeta xi α β x₀ ω m_step -
          Optimization.metricProj Xstar (sspV Y f g h zeta xi α β x₀ ω m_step)‖ ^ 2 ∂μ) +
        ((1 / 2) * C) * (∑ t ∈ Finset.range m_step, convStepWeight L_cal α (t + 1) *
          ∫ ω, (Metric.infDist (sspIter Y f g h zeta xi α β x₀ ω (t + 1)) X) ^ (2 * q) ∂μ) ≤
        E_v0 + B_cal ^ 2 * ∑ t ∈ Finset.range m_step, (α (t + 1)) ^ 2 +
          K_q * ∑ t ∈ Finset.range m_step, (convStepWeight L_cal α (t + 1)) ^ r_exp := by
    induction m_step with
    | zero => simp [E_v0]
    | succ s ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        mul_add, mul_add, mul_add]
      have hdesc := spg_basic_descent P₁ P₂ hY_closed hY_conv hf hg hh hbdd hzeta xi β hx₀ hxStar
        (s + 1) (hα_pos (s + 1))
      have hrec := iter_opt_dist_recurrence P₁ P₂ hY_closed hY_conv hf hg hh hbdd_h hhold zeta hxi
        α hβ₀ hβ₂ hx₀ hxStar (k := s + 1) (Nat.succ_pos s)
      dsimp only at hdesc hrec
      rw [Nat.add_sub_cancel] at hrec; rw [← convStepWeight_def L_cal α (s + 1)] at hdesc
      set w := convStepWeight L_cal α (s + 1); have hw_nn : 0 ≤ w := (hw_pos (s + 1)).le
      have hpt (ω : ℕ → Ω₁ × Ω₂) :
          -((1 / 2) * C * (Metric.infDist (sspIter Y f g h zeta xi α β x₀ ω (s + 1)) X) ^ (2 * q) +
            K_q * w ^ r_exp) ≤
            w * (objFun f g (sspIter Y f g h zeta xi α β x₀ ω (s + 1)) - Fstar) := by
        set d := Metric.infDist (sspIter Y f g h zeta xi α β x₀ ω (s + 1)) X
        have hfg := mul_le_mul_of_nonneg_left (objFun_sub_Fstar_ge_neg_B_infDist hY_closed hY_conv
          hf hg hh hbdd hxStar (sspIter Y f g h zeta xi α β x₀ ω (s + 1))) hw_nn
        have hy := young_infDist_bound hq hC_pos hw_nn hB_nn Metric.infDist_nonneg (w := w) (d := d)
        have hKq_eq : ((2 * q - 1) / (2 * q)) * (1 / (q * C)) ^ (1 / (2 * q - 1)) *
            (w * B) ^ r_exp = K_q * w ^ r_exp := by
          rw [Real.mul_rpow hw_nn hB_nn]; dsimp only [K_q]; ring
        change w * (-B * d) ≤ _ at hfg; linarith
      have hint_d := int_sspIter P₁ P₂ (f := f) (g := g) (h := h) (Y := Y) (zeta := zeta)
        (xi := xi) (α := α) (β := β) (x₀ := x₀) (le_refl (s + 1))
        (fun z ↦ (Metric.infDist z X) ^ (2 * q))
      have hint_f := int_sspIter P₁ P₂ (f := f) (g := g) (h := h) (Y := Y) (zeta := zeta)
        (xi := xi) (α := α) (β := β) (x₀ := x₀) (le_refl (s + 1)) (fun z ↦ objFun f g z - Fstar)
      have hint_lb : ∫ ω, -((1 / 2) * C *
            (Metric.infDist (sspIter Y f g h zeta xi α β x₀ ω (s + 1)) X) ^ (2 * q) +
          K_q * w ^ r_exp) ∂μ ≤
          ∫ ω, w * (objFun f g (sspIter Y f g h zeta xi α β x₀ ω (s + 1)) - Fstar) ∂μ :=
        integral_mono (((hint_d.const_mul _).add (integrable_const _)).neg)
          (hint_f.const_mul w) hpt
      rw [integral_neg, integral_add (hint_d.const_mul _) (integrable_const _),
        integral_const_mul, integral_const, probReal_univ, one_smul, integral_const_mul] at hint_lb
      have hD_nn : 0 ≤ ∫ ω,
          (Metric.infDist (sspIter Y f g h zeta xi α β x₀ ω (s + 1)) X) ^ (2 * q) ∂μ :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg Metric.infDist_nonneg _
      have hw_D : ((1 / 2) * C) * (w * ∫ ω,
          (Metric.infDist (sspIter Y f g h zeta xi α β x₀ ω (s + 1)) X) ^ (2 * q) ∂μ) ≤
          ((1 / 2) * C) * ∫ ω,
            (Metric.infDist (sspIter Y f g h zeta xi α β x₀ ω (s + 1)) X) ^ (2 * q) ∂μ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hw_bd (s + 1)).2.2.le hD_nn) (by positivity)
      have hcomm : (α (s + 1)) ^ 2 * B_cal ^ 2 = B_cal ^ 2 * (α (s + 1)) ^ 2 := mul_comm _ _
      dsimp only [X, Xstar, μ, L_cal, B_cal, C] at *; linarith
  have htel_k := htel k
  rw [← sum_Icc_one_eq_sum_range' (fun t ↦ convStepWeight L_cal α t *
      ∫ ω, (Metric.infDist (sspIter Y f g h zeta xi α β x₀ ω t) X) ^ (2 * q) ∂μ) k,
    ← sum_Icc_one_eq_sum_range' (fun t ↦ (convStepWeight L_cal α t) ^ r_exp) k] at htel_k
  set RHS : ℝ := E_v0 + B_cal ^ 2 * ∑ t ∈ Finset.range k, (α (t + 1)) ^ 2 +
    K_q * ∑ t ∈ Finset.Icc 1 k, (convStepWeight L_cal α t) ^ r_exp
  have hEvk_nn : 0 ≤ ∫ ω, ‖sspV Y f g h zeta xi α β x₀ ω k -
      Optimization.metricProj Xstar (sspV Y f g h zeta xi α β x₀ ω k)‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hDsum_le : ((1 / 2) * C) * (∑ t ∈ Finset.Icc 1 k, convStepWeight L_cal α t *
      ∫ ω, (Metric.infDist (sspIter Y f g h zeta xi α β x₀ ω t) X) ^ (2 * q) ∂μ) ≤ RHS := by
    dsimp only [RHS]; linarith
  have hRHS_nn : 0 ≤ RHS := add_nonneg (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    (mul_nonneg hKq_nn (Finset.sum_nonneg fun t _ ↦ Real.rpow_nonneg (hw_pos t).le _))
  have hconv_dist := convexOn_infDist_rpow'
    ⟨xStar, optimalSet_subset_feasibleSet Y f g h Fstar hxStar⟩
    (isClosed_feasibleSet hY_closed hh) (convex_feasibleSet hY_conv hh) (p := 2 * q) (by linarith)
  have hjensen_sum (ω : ℕ → Ω₁ × Ω₂) :
      (Metric.infDist (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) X) ^ (2 * q) ≤
        ∑ t ∈ Finset.Icc 1 k, (convStepWeight L_cal α t / S_k) *
          (Metric.infDist (sspIter Y f g h zeta xi α β x₀ ω t) X) ^ (2 * q) := by
    have hw_sum : ∑ t ∈ Finset.Icc 1 k, convStepWeight L_cal α t / S_k = 1 := by
      rw [← Finset.sum_div]; dsimp only [S_k]; rw [← convStepWeightSum_def, div_self hSk_pos.ne']
    rw [show convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k =
        ∑ t ∈ Finset.Icc 1 k, (convStepWeight L_cal α t / S_k) •
          sspIter Y f g h zeta xi α β x₀ ω t by
      rw [convErgodicAvg_def, Finset.smul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [smul_smul, inv_mul_eq_div]]
    simpa only [smul_eq_mul] using ConvexOn.map_sum_le hconv_dist
      (fun t _ ↦ div_nonneg (hw_pos t).le hSk_pos.le) hw_sum (fun _ _ ↦ trivial)
  have hint_2q := int_convErgodicAvg P₁ P₂ (f := f) (g := g) (h := h) (Y := Y) (zeta := zeta)
    (xi := xi) L_cal α β x₀ k (fun z ↦ (Metric.infDist z X) ^ (2 * q))
  have hint_sq := int_convErgodicAvg P₁ P₂ (f := f) (g := g) (h := h) (Y := Y) (zeta := zeta)
    (xi := xi) L_cal α β x₀ k (fun z ↦ (Metric.infDist z X) ^ 2)
  have hint_t (t : ℕ) (ht : t ∈ Finset.Icc 1 k) := int_sspIter P₁ P₂ (f := f) (g := g) (h := h)
    (Y := Y) (zeta := zeta) (xi := xi) (α := α) (β := β) (x₀ := x₀) (Finset.mem_Icc.mp ht).2
    (fun z ↦ (Metric.infDist z X) ^ (2 * q))
  have hm := integral_mono hint_2q
    (integrable_finsetSum _ fun t ht ↦ (hint_t t ht).const_mul _) hjensen_sum
  rw [integral_finsetSum _ fun t ht ↦ (hint_t t ht).const_mul _] at hm
  have hint_2q_le : ∫ ω,
      (Metric.infDist (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) X) ^ (2 * q)
        ∂μ ≤ (2 / (C * S_k)) * RHS := by
    refine hm.trans ((?_ : _ = (2 / (C * S_k)) * (((1 / 2) * C) * ∑ t ∈ Finset.Icc 1 k,
        convStepWeight L_cal α t *
          ∫ ω, (Metric.infDist (sspIter Y f g h zeta xi α β x₀ ω t) X) ^ (2 * q) ∂μ)).trans_le
      (mul_le_mul_of_nonneg_left hDsum_le (by positivity)))
    rw [show ∑ t ∈ Finset.Icc 1 k, ∫ ω, (convStepWeight L_cal α t / S_k) *
        (Metric.infDist (sspIter Y f g h zeta xi α β x₀ ω t) X) ^ (2 * q) ∂μ =
        (1 / S_k) * ∑ t ∈ Finset.Icc 1 k, convStepWeight L_cal α t *
          ∫ ω, (Metric.infDist (sspIter Y f g h zeta xi α β x₀ ω t) X) ^ (2 * q) ∂μ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by rw [integral_const_mul]; ring]
    field_simp [hC_pos.ne', hSk_pos.ne']
  have hcomp_eq : ((fun r : ℝ ↦ r ^ q) ∘ fun ω ↦
      (Metric.infDist (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) X) ^ 2) =
      fun ω ↦ (Metric.infDist (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) X) ^
        (2 * q) := funext fun _ ↦ by
    dsimp only [Function.comp_def]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul Metric.infDist_nonneg, Nat.cast_ofNat]
  have hj := (ConvexOn.map_integral_le (convexOn_rpow hq)
    ((Continuous.rpow_const continuous_id fun _ ↦ Or.inr hq_pos.le).continuousOn) isClosed_Ici
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint_sq (hcomp_eq.symm ▸ hint_2q)).trans_eq
    (congrArg (fun φ ↦ ∫ ω, φ ω ∂μ) hcomp_eq)
  have hint_nn : 0 ≤ ∫ ω,
      (Metric.infDist (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) X) ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hint_nn q)
    (hj.trans hint_2q_le) (one_div_nonneg.mpr hq_pos.le)
  rwa [← Real.rpow_mul hint_nn, mul_one_div_cancel hq_pos.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) hRHS_nn] at hrpow

private lemma polyStepsize_rates_of_bounds (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hf : ∀ i, ConvexOn ℝ univ (f i)) (hg : ∀ i, ConvexOn ℝ univ (g i))
    (hh : ∀ j, ConvexOn ℝ univ (h j)) (hbdd : HasBoundedObjGrad Y f g Fstar B L)
    (hbdd_h : HasBoundedConstrSubgrad Y h B_h) (hhold : HasHolderianGrowth Y h cbar q)
    (hzeta : IsUnbiasedObjSample P₁ zeta) (hxi : IsPositiveConstrSample P₂ xi xiBar)
    {α₀ γ D M : ℝ} (hα₀_pos : 0 < α₀) (hD_pos : 0 < D) (hM_nn : 0 ≤ M) (hγ_nn : 0 ≤ γ)
    (hα₀ : (stochGradL P₁ zeta L = 0 ∧ α₀ < 1 / 2) ∨ (0 < stochGradL P₁ zeta L ∧
      α₀ < (1 - √(max 0 (1 - stochGradL P₁ zeta L))) / stochGradL P₁ zeta L))
    {β : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2) {x₀ : Vec n} (hx₀ : x₀ ∈ Y)
    {xStar : Vec n} (hxStar : xStar ∈ optimalSet Y f g h Fstar) {k : ℕ} (hk : 1 ≤ k)
    (hSk_ge : α₀ * (k : ℝ) ^ (1 - γ) / D ≤
      convStepWeightSum (stochGradL P₁ zeta L) (polyStepsize α₀ γ) k)
    (hBterm : (stochGradB P₁ zeta B) ^ 2 * ∑ t ∈ Finset.range k, (polyStepsize α₀ γ (t + 1)) ^ 2 ≤
      α₀ ^ 2 * (stochGradB P₁ zeta B) ^ 2 * M) :
    (∫ ω, (objFun f g (convErgodicAvg (stochGradL P₁ zeta L) (polyStepsize α₀ γ)
          (sspIter Y f g h zeta xi (polyStepsize α₀ γ) β x₀ ω) k) - Fstar)
        ∂(trajMeasure P₁ P₂) ≤ D * ((∫ ω, ‖sspV Y f g h zeta xi (polyStepsize α₀ γ) β x₀ ω 0 -
          Optimization.metricProj (optimalSet Y f g h Fstar)
            (sspV Y f g h zeta xi (polyStepsize α₀ γ) β x₀ ω 0)‖ ^ 2 ∂(trajMeasure P₁ P₂)) / α₀ +
          α₀ * (stochGradB P₁ zeta B) ^ 2 * M) / (k : ℝ) ^ (1 - γ)) ∧
    ((∀ y ∈ Y, Fstar ≤ objFun f g y) →
      ∫ ω, (Metric.infDist (convErgodicAvg (stochGradL P₁ zeta L) (polyStepsize α₀ γ)
          (sspIter Y f g h zeta xi (polyStepsize α₀ γ) β x₀ ω) k) (feasibleSet Y h)) ^ 2
          ∂(trajMeasure P₁ P₂) ≤
        (D / (constrStepsizeConst β (stochHolderConst P₂ xi cbar) (stochConstrB B_h xiBar) *
            α₀ * (k : ℝ) ^ (1 - γ))) ^ (1 / q) *
          ((∫ ω, ‖sspV Y f g h zeta xi (polyStepsize α₀ γ) β x₀ ω 0 -
              Optimization.metricProj (optimalSet Y f g h Fstar)
                (sspV Y f g h zeta xi (polyStepsize α₀ γ) β x₀ ω 0)‖ ^ 2
              ∂(trajMeasure P₁ P₂)) ^ (1 / q) +
            (α₀ ^ 2 * (stochGradB P₁ zeta B) ^ 2 * M) ^ (1 / q))) := by
  set L_cal := stochGradL P₁ zeta L; set B_cal := stochGradB P₁ zeta B; set α := polyStepsize α₀ γ
  set C := constrStepsizeConst β (stochHolderConst P₂ xi cbar) (stochConstrB B_h xiBar)
  set E_v0 := ∫ ω, ‖sspV Y f g h zeta xi α β x₀ ω 0 -
    Optimization.metricProj (optimalSet Y f g h Fstar) (sspV Y f g h zeta xi α β x₀ ω 0)‖ ^ 2
      ∂(trajMeasure P₁ P₂)
  have hk_rpow_pos : 0 < (k : ℝ) ^ (1 - γ) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)) _
  have hα_anti := polyStepsize_antitone hα₀_pos hγ_nn; have hα_pos := polyStepsize_pos hα₀_pos γ
  have hα₀_init : 0 < α 0 ∧ α 0 ≤ convStepWeight L_cal α 0 ∧ convStepWeight L_cal α 0 < 1 :=
    weight_le_lt_one_of_open (hα_pos 0) (by dsimp only [α, L_cal]; rwa [polyStepsize_zero])
  have hEv0_nn : 0 ≤ E_v0 := integral_nonneg fun _ ↦ sq_nonneg _
  constructor
  · have hopt := nonstrong_convex_convergence P₁ P₂ hY_closed hY_conv hf hg hh hbdd hbdd_h hhold
      hzeta hxi hα_anti hα_pos hα₀_init hβ₀ hβ₂ hx₀ hxStar hk
    dsimp only at hopt; have hnum_nn : 0 ≤ E_v0 + α₀ ^ 2 * B_cal ^ 2 * M := by positivity
    refine hopt.trans (((div_le_div_of_nonneg_right (by linarith)
      (lt_of_lt_of_le (by positivity) hSk_ge).le).trans
      (div_le_div_of_nonneg_left hnum_nn (by positivity) hSk_ge)).trans_eq ?_)
    field_simp [hα₀_pos.ne', hk_rpow_pos.ne', hD_pos.ne']
  · intro hF_lb
    have hfeas := (nonstrong_convex_feasibility_convergence P₁ P₂ hY_closed hY_conv hf hg hh hbdd
      hbdd_h hhold hF_lb hzeta hxi hα_anti hα_pos hα₀_init hβ₀ hβ₂ hx₀ hxStar hk).1
    have hq_pos : 0 < q :=
      lt_of_lt_of_le zero_lt_one (hasHolderianGrowth_def Y h cbar q ▸ hhold).2.1
    have hxi' := isPositiveConstrSample_def P₂ xi xiBar ▸ hxi
    obtain ⟨hc_pos, _, _⟩ :=
      stoch_holderian_growth P₂ hhold (fun ω₂ j ↦ (hxi'.1 ω₂ j).1) hxi'.2
    have hC_pos : 0 < C := constrStepsizeConst_pos hβ₀ hβ₂ hc_pos (stochConstrB_pos P₂ hbdd_h hxi)
    have hSk_pos : 0 < convStepWeightSum L_cal α k := lt_of_lt_of_le (by positivity) hSk_ge
    have hinv_le : 1 / (C * convStepWeightSum L_cal α k) ≤ D / (C * α₀ * (k : ℝ) ^ (1 - γ)) :=
      (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left hSk_ge hC_pos.le)).trans_eq
        (by field_simp [hC_pos.ne', hα₀_pos.ne', hk_rpow_pos.ne', hD_pos.ne'])
    exact hfeas.trans (mul_le_mul
      (Real.rpow_le_rpow (by positivity) hinv_le (one_div_nonneg.mpr hq_pos.le))
      (add_le_add_right (Real.rpow_le_rpow
        (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hBterm
        (one_div_nonneg.mpr hq_pos.le)) _) (by positivity) (by positivity))

/-- Polynomial-stepsize sublinear convergence rates for `γ ∈ (1 / 2, 1)`. -/
theorem polyStepsize_convergence_rates (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hf : ∀ i, ConvexOn ℝ univ (f i)) (hg : ∀ i, ConvexOn ℝ univ (g i))
    (hh : ∀ j, ConvexOn ℝ univ (h j)) (hbdd : HasBoundedObjGrad Y f g Fstar B L)
    (hbdd_h : HasBoundedConstrSubgrad Y h B_h) (hhold : HasHolderianGrowth Y h cbar q)
    (hzeta : IsUnbiasedObjSample P₁ zeta) (hxi : IsPositiveConstrSample P₂ xi xiBar)
    {α₀ γ : ℝ} (hα₀_pos : 0 < α₀)
    (hα₀ : (stochGradL P₁ zeta L = 0 ∧ α₀ < 1 / 2) ∨ (0 < stochGradL P₁ zeta L ∧
      α₀ < (1 - √(max 0 (1 - stochGradL P₁ zeta L))) / stochGradL P₁ zeta L))
    (hγ₀ : 1 / 2 < γ) (hγ₁ : γ < 1) {β : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2) {x₀ : Vec n}
    (hx₀ : x₀ ∈ Y) {xStar : Vec n} (hxStar : xStar ∈ optimalSet Y f g h Fstar) {k : ℕ}
    (hk : 1 ≤ k) :
    let X := feasibleSet Y h; let Xstar := optimalSet Y f g h Fstar; let μ := trajMeasure P₁ P₂
    let L_cal := stochGradL P₁ zeta L; let B_cal := stochGradB P₁ zeta B; let α := polyStepsize α₀ γ
    let C := constrStepsizeConst β (stochHolderConst P₂ xi cbar) (stochConstrB B_h xiBar)
    let E_v0 := ∫ ω, ‖sspV Y f g h zeta xi α β x₀ ω 0 -
        Optimization.metricProj Xstar (sspV Y f g h zeta xi α β x₀ ω 0)‖ ^ 2 ∂μ
    (∫ ω, (objFun f g (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) - Fstar)
        ∂μ ≤ 2 * (E_v0 / α₀ + α₀ * B_cal ^ 2 / (2 * γ - 1)) / (k : ℝ) ^ (1 - γ)) ∧
    ((∀ y ∈ Y, Fstar ≤ objFun f g y) →
      ∫ ω, (Metric.infDist (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) X) ^ 2
          ∂μ ≤ (2 / (C * α₀ * (k : ℝ) ^ (1 - γ))) ^ (1 / q) *
          (E_v0 ^ (1 / q) + (α₀ ^ 2 * B_cal ^ 2 / (2 * γ - 1)) ^ (1 / q))) := by
  intro X Xstar μ L_cal B_cal α C E_v0
  have hγ_nn : 0 ≤ γ := (by linarith); have hp_pos : 0 < 2 * γ - 1 := by linarith
  have hBterm := (mul_le_mul_of_nonneg_left (sum_sq_polyStepsize_le_of_gt_half α₀ hγ₀ k)
    (sq_nonneg B_cal)).trans_eq (by ring :
      B_cal ^ 2 * (α₀ ^ 2 / (2 * γ - 1)) = α₀ ^ 2 * B_cal ^ 2 * (1 / (2 * γ - 1)))
  have hr := polyStepsize_rates_of_bounds P₁ P₂ hY_closed hY_conv hf hg hh hbdd hbdd_h hhold hzeta
    hxi hα₀_pos zero_lt_two (one_div_nonneg.mpr hp_pos.le) hγ_nn hα₀ hβ₀ hβ₂ hx₀ hxStar hk
    (convStepWeightSum_polyStepsize_ge_half hα₀_pos hα₀ hγ_nn hγ₁ hk) hBterm
  simpa only [mul_one_div] using hr

/-- Critical-exponent (`γ = 1 / 2`) logarithmic polynomial-stepsize convergence rates. -/
theorem polyStepsize_half_convergence_rates (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hf : ∀ i, ConvexOn ℝ univ (f i)) (hg : ∀ i, ConvexOn ℝ univ (g i))
    (hh : ∀ j, ConvexOn ℝ univ (h j)) (hbdd : HasBoundedObjGrad Y f g Fstar B L)
    (hbdd_h : HasBoundedConstrSubgrad Y h B_h) (hhold : HasHolderianGrowth Y h cbar q)
    (hzeta : IsUnbiasedObjSample P₁ zeta) (hxi : IsPositiveConstrSample P₂ xi xiBar)
    {α₀ : ℝ} (hα₀_pos : 0 < α₀)
    (hα₀ : (stochGradL P₁ zeta L = 0 ∧ α₀ < 1 / 2) ∨ (0 < stochGradL P₁ zeta L ∧
      α₀ < (1 - √(max 0 (1 - stochGradL P₁ zeta L))) / stochGradL P₁ zeta L))
    {β : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2) {x₀ : Vec n} (hx₀ : x₀ ∈ Y)
    {xStar : Vec n} (hxStar : xStar ∈ optimalSet Y f g h Fstar) {k : ℕ} (hk : 1 ≤ k) :
    let X := feasibleSet Y h; let Xstar := optimalSet Y f g h Fstar; let μ := trajMeasure P₁ P₂
    let L_cal := stochGradL P₁ zeta L; let B_cal := stochGradB P₁ zeta B
    let C := constrStepsizeConst β (stochHolderConst P₂ xi cbar) (stochConstrB B_h xiBar)
    let α := polyStepsize α₀ (1 / 2)
    let E_v0 := ∫ ω, ‖sspV Y f g h zeta xi α β x₀ ω 0 -
        Optimization.metricProj Xstar (sspV Y f g h zeta xi α β x₀ ω 0)‖ ^ 2 ∂μ
    (∫ ω, (objFun f g (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) - Fstar)
        ∂μ ≤ √2 * (E_v0 / α₀ + α₀ * B_cal ^ 2 * Real.log ((k : ℝ) + 1)) /
          (k : ℝ) ^ (1 / 2 : ℝ)) ∧
    ((∀ y ∈ Y, Fstar ≤ objFun f g y) →
      ∫ ω, (Metric.infDist (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) X) ^ 2
          ∂μ ≤ (√2 / (C * α₀ * (k : ℝ) ^ (1 / 2 : ℝ))) ^ (1 / q) *
          (E_v0 ^ (1 / q) + (α₀ ^ 2 * B_cal ^ 2 * Real.log ((k : ℝ) + 1)) ^ (1 / q))) := by
  intro X Xstar μ L_cal B_cal C α E_v0
  have hlog_nn : 0 ≤ Real.log ((k : ℝ) + 1) :=
    Real.log_nonneg (by have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk; linarith)
  have h2 := convStepWeightSum_polyStepsize_ge hα₀_pos hα₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hk
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow 2] at h2
  have hBterm : B_cal ^ 2 * ∑ t ∈ Finset.range k, (α (t + 1)) ^ 2 ≤
      α₀ ^ 2 * B_cal ^ 2 * Real.log ((k : ℝ) + 1) :=
    (mul_le_mul_of_nonneg_left (sum_sq_polyStepsize_half_le α₀ k) (sq_nonneg B_cal)).trans_eq
      (by ring)
  have hr := polyStepsize_rates_of_bounds P₁ P₂ hY_closed hY_conv hf hg hh hbdd hbdd_h hhold hzeta
    hxi hα₀_pos (Real.sqrt_pos.mpr zero_lt_two) hlog_nn (by norm_num) hα₀ hβ₀ hβ₂ hx₀ hxStar hk
    (by rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; exact h2.1.trans h2.2) hBterm
  simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hr

/-- Balanced-initial-stepsize `α₀ = R₀ / B_cal` specialization (`0 < R₀`, `0 < B_cal`),
yielding explicit `B_cal`-linear polynomial convergence rates. -/
theorem case1_rates (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hf : ∀ i, ConvexOn ℝ univ (f i)) (hg : ∀ i, ConvexOn ℝ univ (g i))
    (hh : ∀ j, ConvexOn ℝ univ (h j)) (hbdd : HasBoundedObjGrad Y f g Fstar B L)
    (hbdd_h : HasBoundedConstrSubgrad Y h B_h) (hhold : HasHolderianGrowth Y h cbar q)
    (hzeta : IsUnbiasedObjSample P₁ zeta) (hxi : IsPositiveConstrSample P₂ xi xiBar)
    {R₀ γ : ℝ} (hR₀ : 0 < R₀) (hB_cal_pos : 0 < stochGradB P₁ zeta B)
    (hα₀ : (stochGradL P₁ zeta L = 0 ∧ R₀ / stochGradB P₁ zeta B < 1 / 2) ∨
      (0 < stochGradL P₁ zeta L ∧ R₀ / stochGradB P₁ zeta B <
        (1 - √(max 0 (1 - stochGradL P₁ zeta L))) / stochGradL P₁ zeta L))
    (hγ₀ : 1 / 2 < γ) (hγ₁ : γ < 1) {β : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2) {x₀ : Vec n}
    (hx₀ : x₀ ∈ Y) {xStar : Vec n} (hxStar : xStar ∈ optimalSet Y f g h Fstar) {k : ℕ}
    (hk : 1 ≤ k) :
    let X := feasibleSet Y h; let Xstar := optimalSet Y f g h Fstar; let μ := trajMeasure P₁ P₂
    let L_cal := stochGradL P₁ zeta L; let B_cal := stochGradB P₁ zeta B
    let C := constrStepsizeConst β (stochHolderConst P₂ xi cbar) (stochConstrB B_h xiBar)
    let α := polyStepsize (R₀ / B_cal) γ
    let E_v0 := ∫ ω, ‖sspV Y f g h zeta xi α β x₀ ω 0 -
        Optimization.metricProj Xstar (sspV Y f g h zeta xi α β x₀ ω 0)‖ ^ 2 ∂μ
    (∫ ω, (objFun f g (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) - Fstar)
        ∂μ ≤ (2 / (2 * γ - 1)) * B_cal * (E_v0 / R₀ + R₀) / (k : ℝ) ^ (1 - γ)) ∧
    ((∀ y ∈ Y, Fstar ≤ objFun f g y) →
      ∫ ω, (Metric.infDist (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) X) ^ 2
          ∂μ ≤ ((2 / (2 * γ - 1)) * B_cal / (C * R₀ * (k : ℝ) ^ (1 - γ))) ^ (1 / q) *
          (E_v0 ^ (1 / q) + R₀ ^ (2 / q))) := by
  intro X Xstar μ L_cal B_cal C α E_v0; have hB_pos' : 0 < B_cal := hB_cal_pos
  have hrates := polyStepsize_convergence_rates P₁ P₂ hY_closed hY_conv hf hg hh hbdd hbdd_h hhold
    hzeta hxi (div_pos hR₀ hB_cal_pos) hα₀ hγ₀ hγ₁ hβ₀ hβ₂ hx₀ hxStar hk
  dsimp only at hrates
  have hxi' := isPositiveConstrSample_def P₂ xi xiBar ▸ hxi
  obtain ⟨hc_pos, _, _⟩ :=
    stoch_holderian_growth P₂ hhold (fun ω₂ j ↦ (hxi'.1 ω₂ j).1) hxi'.2
  have hC_pos : 0 < C := constrStepsizeConst_pos hβ₀ hβ₂ hc_pos (stochConstrB_pos P₂ hbdd_h hxi)
  have hk_rpow_pos : 0 < (k : ℝ) ^ (1 - γ) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)) _
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one (hasHolderianGrowth_def Y h cbar q ▸ hhold).2.1
  have hsimp := noise_sq_rate_simplify (E := E_v0) (W := R₀ ^ 2)
    (integral_nonneg fun _ ↦ sq_nonneg _) (div_pos hR₀ hB_pos') hC_pos hk_rpow_pos hq_pos hγ₀ hγ₁
    (by have h : (R₀ / B_cal) ^ 2 * B_cal ^ 2 = R₀ ^ 2 := by field_simp [hB_pos'.ne']
        exact h.le)
  have hp_pos : 0 < 2 * γ - 1 := by linarith
  refine ⟨(hrates.1.trans hsimp.1).trans_eq ?_,
    fun hF_lb ↦ ((hrates.2 hF_lb).trans hsimp.2).trans_eq ?_⟩
  · field_simp [hp_pos.ne', hR₀.ne', hB_pos'.ne', hk_rpow_pos.ne']
  · rw [← Real.rpow_natCast R₀ 2, ← Real.rpow_mul hR₀.le, Nat.cast_ofNat, mul_one_div]
    congr 2; field_simp [hp_pos.ne', hC_pos.ne', hR₀.ne', hB_pos'.ne', hk_rpow_pos.ne']

/-- Small-initial-stepsize (`α₀ * B_cal ≤ √E_v0`) specialization yielding `2 * E_v0` and
`2 * E_v0^(1/q)` convergence bounds. -/
theorem case2_rates (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hf : ∀ i, ConvexOn ℝ univ (f i)) (hg : ∀ i, ConvexOn ℝ univ (g i))
    (hh : ∀ j, ConvexOn ℝ univ (h j)) (hbdd : HasBoundedObjGrad Y f g Fstar B L)
    (hbdd_h : HasBoundedConstrSubgrad Y h B_h) (hhold : HasHolderianGrowth Y h cbar q)
    (hzeta : IsUnbiasedObjSample P₁ zeta) (hxi : IsPositiveConstrSample P₂ xi xiBar)
    {α₀ γ : ℝ} (hα₀_pos : 0 < α₀)
    (hα₀ : (stochGradL P₁ zeta L = 0 ∧ α₀ < 1 / 2) ∨ (0 < stochGradL P₁ zeta L ∧
      α₀ < (1 - √(max 0 (1 - stochGradL P₁ zeta L))) / stochGradL P₁ zeta L))
    (hγ₀ : 1 / 2 < γ) (hγ₁ : γ < 1) {β : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2) {x₀ : Vec n}
    (hx₀ : x₀ ∈ Y) {xStar : Vec n} (hxStar : xStar ∈ optimalSet Y f g h Fstar)
    (hαB : α₀ * stochGradB P₁ zeta B ≤ √(∫ ω, ‖sspV Y f g h zeta xi (polyStepsize α₀ γ) β x₀ ω 0 -
      Optimization.metricProj (optimalSet Y f g h Fstar)
        (sspV Y f g h zeta xi (polyStepsize α₀ γ) β x₀ ω 0)‖ ^ 2 ∂(trajMeasure P₁ P₂)))
    {k : ℕ} (hk : 1 ≤ k) :
    let X := feasibleSet Y h; let Xstar := optimalSet Y f g h Fstar; let μ := trajMeasure P₁ P₂
    let L_cal := stochGradL P₁ zeta L; let α := polyStepsize α₀ γ
    let C := constrStepsizeConst β (stochHolderConst P₂ xi cbar) (stochConstrB B_h xiBar)
    let E_v0 := ∫ ω, ‖sspV Y f g h zeta xi α β x₀ ω 0 -
        Optimization.metricProj Xstar (sspV Y f g h zeta xi α β x₀ ω 0)‖ ^ 2 ∂μ
    (∫ ω, (objFun f g (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) - Fstar)
        ∂μ ≤ (2 / (2 * γ - 1)) * (2 * E_v0) / (α₀ * (k : ℝ) ^ (1 - γ))) ∧
    ((∀ y ∈ Y, Fstar ≤ objFun f g y) →
      ∫ ω, (Metric.infDist (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) X) ^ 2
          ∂μ ≤ ((2 / (2 * γ - 1)) / (C * α₀ * (k : ℝ) ^ (1 - γ))) ^ (1 / q) *
          (2 * E_v0 ^ (1 / q))) := by
  intro X Xstar μ L_cal α C E_v0
  have hrates := polyStepsize_convergence_rates P₁ P₂ hY_closed hY_conv hf hg hh hbdd hbdd_h hhold
    hzeta hxi hα₀_pos hα₀ hγ₀ hγ₁ hβ₀ hβ₂ hx₀ hxStar hk
  dsimp only at hrates
  have hB_nn : 0 ≤ stochGradB P₁ zeta B := by
    rw [stochGradB_def]
    exact mul_nonneg (Real.sqrt_nonneg _) (hasBoundedObjGrad_def Y f g Fstar B L ▸ hbdd).1
  have hEv0_nn : 0 ≤ E_v0 := integral_nonneg fun _ ↦ sq_nonneg _
  have hsq_le : α₀ ^ 2 * (stochGradB P₁ zeta B) ^ 2 ≤ E_v0 := by
    have h1 := pow_le_pow_left₀ (mul_nonneg hα₀_pos.le hB_nn) hαB 2
    rwa [mul_pow, Real.sq_sqrt hEv0_nn] at h1
  have hxi' := isPositiveConstrSample_def P₂ xi xiBar ▸ hxi
  obtain ⟨hc_pos, _, _⟩ :=
    stoch_holderian_growth P₂ hhold (fun ω₂ j ↦ (hxi'.1 ω₂ j).1) hxi'.2
  have hC_pos : 0 < C := constrStepsizeConst_pos hβ₀ hβ₂ hc_pos (stochConstrB_pos P₂ hbdd_h hxi)
  have hk_rpow_pos : 0 < (k : ℝ) ^ (1 - γ) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)) _
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one (hasHolderianGrowth_def Y h cbar q ▸ hhold).2.1
  have hsimp := noise_sq_rate_simplify hEv0_nn hα₀_pos hC_pos hk_rpow_pos hq_pos hγ₀ hγ₁ hsq_le
  exact ⟨(hrates.1.trans hsimp.1).trans_eq (by ring),
    fun hF_lb ↦ ((hrates.2 hF_lb).trans hsimp.2).trans_eq (by ring)⟩

end GeneralStochasticRates

section MinibatchSpecializations

variable {n N m τ₁ τ₂ : ℕ} [NeZero N] [NeZero m]
  {P₁ : Measure (Finset (Fin N))} {P₂ : Measure (Finset (Fin m))}
  {Y : Set (Vec n)} {f g : Fin N → Vec n → ℝ} {h : Fin m → Vec n → ℝ}
  {Fstar B L cbar q : ℝ} {B_h : Fin m → ℝ}

private lemma minibatch_sampling_identities {β : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2)
    (hτ₁ : 1 ≤ τ₁) (hτ₂ : 1 ≤ τ₂)
    (hS₁ : (∃ P : Finpartition (Finset.univ : Finset (Fin N)), (∀ I ∈ P.parts, I.card = τ₁) ∧
      P₁ = partitionSamplingMeasure P) ∨ (τ₁ ≤ N ∧ P₁ = niceSamplingMeasure N τ₁))
    (hS₂ : (∃ P : Finpartition (Finset.univ : Finset (Fin m)), (∀ J ∈ P.parts, J.card = τ₂) ∧
      P₂ = partitionSamplingMeasure P) ∨ (τ₂ ≤ m ∧ P₂ = niceSamplingMeasure m τ₂))
    (hf : ∀ i, ConvexOn ℝ univ (f i)) (hg : ∀ i, ConvexOn ℝ univ (g i))
    (hh : ∀ j, ConvexOn ℝ univ (h j)) (hbdd : HasBoundedObjGrad Y f g Fstar B L)
    (hbdd_h : HasBoundedConstrSubgrad Y h B_h) (hhold : HasHolderianGrowth Y h cbar q) :
    (IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂) ∧
    (IsUnbiasedObjSample P₁ (objSamplingVec P₁) ∧
      IsPositiveConstrSample P₂ constrSamplingVec 1) ∧
    stochGradB P₁ (objSamplingVec P₁) B = √((N : ℝ) / τ₁) * B ∧
    stochGradL P₁ (objSamplingVec P₁) L = ((N : ℝ) / τ₁) * L ∧
    ∀ A D : ℝ, D ≠ 0 →
      A / (constrStepsizeConst β (stochHolderConst P₂ constrSamplingVec cbar)
          (stochConstrB B_h 1) * D) =
        A * ((m : ℝ) * cbar * (⨆ j : Fin m, B_h j) ^ 2) / ((τ₂ : ℝ) * (β * (2 - β)) * D) := by
  have hm := sampling_cases_constants hτ₁ hτ₂ hS₁ hS₂ hf hg hh hbdd hbdd_h hhold
  have hprob₁ := hm.1.1; have hprob₂ := hm.1.2
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hτ₁_pos : (0 : ℝ) < τ₁ := Nat.cast_pos.mpr hτ₁
  have hτ₂_pos : (0 : ℝ) < τ₂ := Nat.cast_pos.mpr hτ₂
  have hp₁ : ∀ i : Fin N, subsetInclusionProb P₁ i = (τ₁ : ℝ) / N :=
    hS₁.elim (fun ⟨P, hc, hp⟩ ↦ hp ▸ subsetInclusionProb_partitionSamplingMeasure P hτ₁ hc)
      (fun ⟨hτN, hp⟩ ↦ hp ▸ subsetInclusionProb_niceSamplingMeasure hτ₁ hτN)
  have hsq_fac : stochGradSqFactor P₁ (objSamplingVec P₁) = (N : ℝ) / τ₁ := by
    rw [stochGradSqFactor_def, integral_sum_sq_objSamplingVec fun i ↦ by rw [hp₁ i]; positivity,
      Finset.sum_congr rfl fun i _ ↦ by rw [hp₁ i], Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_pos.ne', hτ₁_pos.ne']
  have hc_eq : stochHolderConst P₂ constrSamplingVec cbar = cbar * (m : ℝ) / τ₂ := by
    rw [stochHolderConst_def, show (fun j : Fin m ↦ ∫ J, (constrSamplingVec J j) ^ 2 ∂P₂) =
        fun j ↦ ∫ J, constrSamplingVec J j ∂P₂ from funext fun j ↦
      integral_congr_ae (Filter.Eventually.of_forall fun J ↦ constrSamplingVec_sq J j),
      hm.2.2.1.2.2.2]
  have hcbar_pos : 0 < cbar := (hasHolderianGrowth_def Y h cbar q ▸ hhold).1
  have hBmax_pos : 0 < ⨆ j : Fin m, B_h j :=
    lt_of_lt_of_le ((hasBoundedConstrSubgrad_def Y h B_h ▸ hbdd_h) 0).1
      (le_ciSup (Finite.bddAbove_range B_h) 0)
  have h2mβ_pos : 0 < 2 - β := sub_pos.mpr hβ₂
  refine ⟨hm.1, hm.2.1, by rw [stochGradB_def, hsq_fac], by rw [stochGradL_def, hsq_fac],
    fun A D hD ↦ ?_⟩
  rw [constrStepsizeConst_def, hc_eq, stochConstrB_def, one_mul]
  field_simp [hm_pos.ne', hτ₂_pos.ne', hcbar_pos.ne', hBmax_pos.ne', hβ₀.ne', h2mβ_pos.ne', hD]

private lemma smooth_subcase_stepsize_props (hτ₁ : 1 ≤ τ₁) (hL_pos : 0 < L) {δ : ℝ} (hδ : 0 < δ)
    (hα₀_pos : 0 < (1 - √(max 0 (1 - ((N : ℝ) / τ₁) * L))) / (((N : ℝ) / τ₁) * L) - δ)
    (hL_eq : stochGradL P₁ (objSamplingVec P₁) L = ((N : ℝ) / τ₁) * L) :
    let Λ := ((N : ℝ) / τ₁) * L; let α₀ := (1 - √(max 0 (1 - Λ))) / Λ - δ
    ((stochGradL P₁ (objSamplingVec P₁) L = 0 ∧ α₀ < 1 / 2) ∨
      (0 < stochGradL P₁ (objSamplingVec P₁) L ∧
        α₀ < (1 - √(max 0 (1 - stochGradL P₁ (objSamplingVec P₁) L))) /
          stochGradL P₁ (objSamplingVec P₁) L)) ∧
    0 < 1 - √(max 0 (1 - Λ)) - δ * Λ ∧ α₀ = (1 - √(max 0 (1 - Λ)) - δ * Λ) / Λ := by
  intro Λ α₀
  have hΛ_pos : 0 < Λ :=
    mul_pos (div_pos (Nat.cast_pos.mpr (NeZero.pos N)) (Nat.cast_pos.mpr hτ₁)) hL_pos
  have hfrac : α₀ = (1 - √(max 0 (1 - Λ)) - δ * Λ) / Λ := by
    dsimp only [α₀]; field_simp [hΛ_pos.ne']
  have hnum_pos : 0 < 1 - √(max 0 (1 - Λ)) - δ * Λ := by
    have hm := mul_pos (show 0 < α₀ from hα₀_pos) hΛ_pos
    rwa [hfrac, div_mul_cancel₀ _ hΛ_pos.ne'] at hm
  exact ⟨by rw [hL_eq]; exact Or.inr ⟨hΛ_pos, by dsimp only [α₀, Λ]; linarith⟩, hnum_pos, hfrac⟩

/-- Partition / nice-sampling mini-batch specialization of `case1_rates` with bounds scaling as
`√(N / τ₁)` and `(√(N / τ₁) * m / τ₂)^(1/q)`. -/
theorem case1_minibatch_rates (hτ₁ : 1 ≤ τ₁) (hτ₂ : 1 ≤ τ₂)
    (hS₁ : (∃ P : Finpartition (Finset.univ : Finset (Fin N)), (∀ I ∈ P.parts, I.card = τ₁) ∧
      P₁ = partitionSamplingMeasure P) ∨ (τ₁ ≤ N ∧ P₁ = niceSamplingMeasure N τ₁))
    (hS₂ : (∃ P : Finpartition (Finset.univ : Finset (Fin m)), (∀ J ∈ P.parts, J.card = τ₂) ∧
      P₂ = partitionSamplingMeasure P) ∨ (τ₂ ≤ m ∧ P₂ = niceSamplingMeasure m τ₂))
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y) (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (hh : ∀ j, ConvexOn ℝ univ (h j))
    (hbdd : HasBoundedObjGrad Y f g Fstar B L) (hbdd_h : HasBoundedConstrSubgrad Y h B_h)
    (hhold : HasHolderianGrowth Y h cbar q) (hB_pos : 0 < B) {R₀ γ : ℝ} (hR₀ : 0 < R₀)
    (hα₀ : (((N : ℝ) / τ₁) * L = 0 ∧ R₀ / (√((N : ℝ) / τ₁) * B) < 1 / 2) ∨
      (0 < ((N : ℝ) / τ₁) * L ∧ R₀ / (√((N : ℝ) / τ₁) * B) <
        (1 - √(max 0 (1 - ((N : ℝ) / τ₁) * L))) / (((N : ℝ) / τ₁) * L)))
    (hγ₀ : 1 / 2 < γ) (hγ₁ : γ < 1) {β : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2) {x₀ : Vec n}
    (hx₀ : x₀ ∈ Y) {xStar : Vec n} (hxStar : xStar ∈ optimalSet Y f g h Fstar) {k : ℕ}
    (hk : 1 ≤ k) :
    let X := feasibleSet Y h; let Xstar := optimalSet Y f g h Fstar; let μ := trajMeasure P₁ P₂
    let zeta := objSamplingVec P₁; let xi := constrSamplingVec; let L_cal := stochGradL P₁ zeta L
    let α := polyStepsize (R₀ / (√((N : ℝ) / τ₁) * B)) γ
    let E_v0 := ∫ ω, ‖sspV Y f g h zeta xi α β x₀ ω 0 -
        Optimization.metricProj Xstar (sspV Y f g h zeta xi α β x₀ ω 0)‖ ^ 2 ∂μ
    (∫ ω, (objFun f g (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) - Fstar)
        ∂μ ≤ (2 / (2 * γ - 1)) * √((N : ℝ) / τ₁) * (B / (k : ℝ) ^ (1 - γ)) * (E_v0 / R₀ + R₀)) ∧
    ((∀ y ∈ Y, Fstar ≤ objFun f g y) →
      ∫ ω, (Metric.infDist (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) X) ^ 2
          ∂μ ≤ ((2 / (2 * γ - 1)) * √((N : ℝ) / τ₁) *
          (B * (m : ℝ) * cbar * (⨆ j : Fin m, B_h j) ^ 2) /
          ((τ₂ : ℝ) * (β * (2 - β)) * R₀ * (k : ℝ) ^ (1 - γ))) ^ (1 / q) *
          (E_v0 ^ (1 / q) + R₀ ^ (2 / q))) := by
  intro X Xstar μ zeta xi L_cal α E_v0
  obtain ⟨⟨hP₁, hP₂⟩, ⟨hzeta, hxi⟩, hB_eq, hL_eq, hdiv_C⟩ :=
    minibatch_sampling_identities hβ₀ hβ₂ hτ₁ hτ₂ hS₁ hS₂ hf hg hh hbdd hbdd_h hhold
  have hBcal_pos : 0 < stochGradB P₁ zeta B := by
    rw [hB_eq]; exact mul_pos (Real.sqrt_pos.mpr
      (div_pos (Nat.cast_pos.mpr (NeZero.pos N)) (Nat.cast_pos.mpr hτ₁))) hB_pos
  have hc1 := case1_rates P₁ P₂ hY_closed hY_conv hf hg hh hbdd hbdd_h hhold hzeta hxi hR₀
    hBcal_pos (by rwa [hL_eq, hB_eq]) hγ₀ hγ₁ hβ₀ hβ₂ hx₀ hxStar hk
  dsimp only at hc1; rw [hB_eq] at hc1
  have hk_rpow_pos : 0 < (k : ℝ) ^ (1 - γ) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)) _
  refine ⟨hc1.1.trans_eq (by ring), fun hF_lb ↦ (hc1.2 hF_lb).trans_eq ?_⟩
  congr 1; congr 1; rw [mul_assoc _ R₀, hdiv_C _ _ (mul_pos hR₀ hk_rpow_pos).ne']; ring

/-- Mini-batch specialization of `case2_rates` for `α₀ = 1/2 - δ`: when `((N : ℝ) / τ₁) * L ≤ 2`
and `δ ∈ (0, 1/2)`, `α₀ = 1 / 2 - δ` satisfies the open stepsize condition and yields
`(m / τ₂)^(1/q)` feasibility bounds. -/
theorem case2_half_subcase_minibatch_rates (hτ₁ : 1 ≤ τ₁) (hτ₂ : 1 ≤ τ₂)
    (hS₁ : (∃ P : Finpartition (Finset.univ : Finset (Fin N)), (∀ I ∈ P.parts, I.card = τ₁) ∧
      P₁ = partitionSamplingMeasure P) ∨ (τ₁ ≤ N ∧ P₁ = niceSamplingMeasure N τ₁))
    (hS₂ : (∃ P : Finpartition (Finset.univ : Finset (Fin m)), (∀ J ∈ P.parts, J.card = τ₂) ∧
      P₂ = partitionSamplingMeasure P) ∨ (τ₂ ≤ m ∧ P₂ = niceSamplingMeasure m τ₂))
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y) (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (hh : ∀ j, ConvexOn ℝ univ (h j))
    (hbdd : HasBoundedObjGrad Y f g Fstar B L) (hbdd_h : HasBoundedConstrSubgrad Y h B_h)
    (hhold : HasHolderianGrowth Y h cbar q) (hL_le : ((N : ℝ) / τ₁) * L ≤ 2) {δ γ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) (hγ₀ : 1 / 2 < γ) (hγ₁ : γ < 1) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₂ : β < 2) {x₀ : Vec n} (hx₀ : x₀ ∈ Y) {xStar : Vec n}
    (hxStar : xStar ∈ optimalSet Y f g h Fstar)
    (hαB : (1 / 2 - δ) * (√((N : ℝ) / τ₁) * B) ≤ √(∫ ω,
      ‖sspV Y f g h (objSamplingVec P₁) constrSamplingVec (polyStepsize (1 / 2 - δ) γ) β x₀ ω 0 -
        Optimization.metricProj (optimalSet Y f g h Fstar)
          (sspV Y f g h (objSamplingVec P₁) constrSamplingVec
            (polyStepsize (1 / 2 - δ) γ) β x₀ ω 0)‖ ^ 2 ∂(trajMeasure P₁ P₂)))
    {k : ℕ} (hk : 1 ≤ k) :
    let X := feasibleSet Y h; let Xstar := optimalSet Y f g h Fstar; let μ := trajMeasure P₁ P₂
    let zeta := objSamplingVec P₁; let xi := constrSamplingVec; let L_cal := stochGradL P₁ zeta L
    let α := polyStepsize (1 / 2 - δ) γ
    let E_v0 := ∫ ω, ‖sspV Y f g h zeta xi α β x₀ ω 0 -
        Optimization.metricProj Xstar (sspV Y f g h zeta xi α β x₀ ω 0)‖ ^ 2 ∂μ
    (∫ ω, (objFun f g (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) - Fstar)
        ∂μ ≤ (2 / (2 * γ - 1)) * (4 * E_v0) / ((1 - 2 * δ) * (k : ℝ) ^ (1 - γ))) ∧
    ((∀ y ∈ Y, Fstar ≤ objFun f g y) →
      ∫ ω, (Metric.infDist (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) X) ^ 2
          ∂μ ≤ ((2 / (2 * γ - 1)) * (2 * (m : ℝ) * cbar * (⨆ j : Fin m, B_h j) ^ 2) /
          ((τ₂ : ℝ) * (β * (2 - β)) * (1 - 2 * δ) * (k : ℝ) ^ (1 - γ))) ^ (1 / q) *
          (2 * E_v0 ^ (1 / q))) := by
  intro X Xstar μ zeta xi L_cal α E_v0
  obtain ⟨⟨hP₁, hP₂⟩, ⟨hzeta, hxi⟩, hB_eq, hL_eq, hdiv_C⟩ :=
    minibatch_sampling_identities hβ₀ hβ₂ hτ₁ hτ₂ hS₁ hS₂ hf hg hh hbdd hbdd_h hhold
  have h1m2δ : 0 < 1 - 2 * δ := by linarith
  have hLcal_nn : 0 ≤ ((N : ℝ) / τ₁) * L :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg τ₁))
      (hasBoundedObjGrad_def Y f g Fstar B L ▸ hbdd).2.1
  have hα₀_eq19 : (stochGradL P₁ zeta L = 0 ∧ 1 / 2 - δ < 1 / 2) ∨
      (0 < stochGradL P₁ zeta L ∧ 1 / 2 - δ <
        (1 - √(max 0 (1 - stochGradL P₁ zeta L))) / stochGradL P₁ zeta L) := by
    rw [hL_eq]; rcases eq_or_lt_of_le hLcal_nn with h0 | hpos
    · exact Or.inl ⟨h0.symm, by linarith⟩
    · refine Or.inr ⟨hpos, lt_of_lt_of_le (by linarith : 1 / 2 - δ < 1 / 2)
        ((le_div_iff₀ hpos).mpr ?_)⟩
      have hrt : √(max 0 (1 - ((N : ℝ) / τ₁) * L)) ≤ 1 - (((N : ℝ) / τ₁) * L) / 2 :=
        Real.sqrt_le_iff.mpr ⟨by linarith, max_le (sq_nonneg _) (by nlinarith)⟩
      linarith
  have hc2 := case2_rates P₁ P₂ hY_closed hY_conv hf hg hh hbdd hbdd_h hhold hzeta hxi
    (by linarith : 0 < 1 / 2 - δ) hα₀_eq19 hγ₀ hγ₁ hβ₀ hβ₂ hx₀ hxStar (by rwa [hB_eq]) hk
  dsimp only at hc2; have hp_pos : 0 < 2 * γ - 1 := by linarith
  have hk_rpow_pos : 0 < (k : ℝ) ^ (1 - γ) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)) _
  refine ⟨hc2.1.trans_eq ?_, fun hF_lb ↦ (hc2.2 hF_lb).trans_eq ?_⟩
  · change 2 / (2 * γ - 1) * (2 * E_v0) / ((1 / 2 - δ) * (k : ℝ) ^ (1 - γ)) = _
    rw [show 1 / 2 - δ = (1 - 2 * δ) / 2 by ring]
    field_simp [hp_pos.ne', h1m2δ.ne', hk_rpow_pos.ne']; ring
  · congr 1; congr 1
    rw [mul_assoc _ (1 / 2 - δ), hdiv_C _ _ (mul_pos (by linarith) hk_rpow_pos).ne',
      show 1 / 2 - δ = (1 - 2 * δ) / 2 by ring]; field_simp [h1m2δ.ne']

/-- Mini-batch specialization of `case2_rates` for `α₀ = (1 - √((1 - L_cal)_+)) / L_cal - δ`:
linear `(N / τ₁)` optimality and `((N / τ₁) * (m / τ₂))^(1/q)` feasibility bounds. -/
theorem case2_smooth_subcase_minibatch_rates (hτ₁ : 1 ≤ τ₁) (hτ₂ : 1 ≤ τ₂)
    (hS₁ : (∃ P : Finpartition (Finset.univ : Finset (Fin N)), (∀ I ∈ P.parts, I.card = τ₁) ∧
      P₁ = partitionSamplingMeasure P) ∨ (τ₁ ≤ N ∧ P₁ = niceSamplingMeasure N τ₁))
    (hS₂ : (∃ P : Finpartition (Finset.univ : Finset (Fin m)), (∀ J ∈ P.parts, J.card = τ₂) ∧
      P₂ = partitionSamplingMeasure P) ∨ (τ₂ ≤ m ∧ P₂ = niceSamplingMeasure m τ₂))
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y) (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (hh : ∀ j, ConvexOn ℝ univ (h j))
    (hbdd : HasBoundedObjGrad Y f g Fstar B L) (hbdd_h : HasBoundedConstrSubgrad Y h B_h)
    (hhold : HasHolderianGrowth Y h cbar q) (hL_pos : 0 < L) {δ γ : ℝ} (hδ : 0 < δ)
    (hα₀_pos : 0 < (1 - √(max 0 (1 - ((N : ℝ) / τ₁) * L))) / (((N : ℝ) / τ₁) * L) - δ)
    (hγ₀ : 1 / 2 < γ) (hγ₁ : γ < 1) {β : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2) {x₀ : Vec n}
    (hx₀ : x₀ ∈ Y) {xStar : Vec n} (hxStar : xStar ∈ optimalSet Y f g h Fstar)
    (hαB : ((1 - √(max 0 (1 - ((N : ℝ) / τ₁) * L))) / (((N : ℝ) / τ₁) * L) - δ) *
      (√((N : ℝ) / τ₁) * B) ≤ √(∫ ω, ‖sspV Y f g h (objSamplingVec P₁) constrSamplingVec
        (polyStepsize ((1 - √(max 0 (1 - ((N : ℝ) / τ₁) * L))) / (((N : ℝ) / τ₁) * L) - δ) γ)
        β x₀ ω 0 - Optimization.metricProj (optimalSet Y f g h Fstar)
          (sspV Y f g h (objSamplingVec P₁) constrSamplingVec
            (polyStepsize ((1 - √(max 0 (1 - ((N : ℝ) / τ₁) * L))) / (((N : ℝ) / τ₁) * L) - δ) γ)
            β x₀ ω 0)‖ ^ 2 ∂(trajMeasure P₁ P₂)))
    {k : ℕ} (hk : 1 ≤ k) :
    let X := feasibleSet Y h; let Xstar := optimalSet Y f g h Fstar; let μ := trajMeasure P₁ P₂
    let zeta := objSamplingVec P₁; let xi := constrSamplingVec; let Λ := ((N : ℝ) / τ₁) * L
    let α₀ := (1 - √(max 0 (1 - Λ))) / Λ - δ; let L_cal := stochGradL P₁ zeta L
    let α := polyStepsize α₀ γ
    let E_v0 := ∫ ω, ‖sspV Y f g h zeta xi α β x₀ ω 0 -
        Optimization.metricProj Xstar (sspV Y f g h zeta xi α β x₀ ω 0)‖ ^ 2 ∂μ
    (∫ ω, (objFun f g (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) - Fstar)
        ∂μ ≤ (2 / (2 * γ - 1)) * ((N : ℝ) / τ₁) * (2 * L * E_v0) /
          ((1 - √(max 0 (1 - Λ)) - δ * Λ) * (k : ℝ) ^ (1 - γ))) ∧
    ((∀ y ∈ Y, Fstar ≤ objFun f g y) →
      ∫ ω, (Metric.infDist (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) X) ^ 2
          ∂μ ≤ ((2 / (2 * γ - 1)) * ((N : ℝ) / τ₁) * ((m : ℝ) / τ₂) *
          (L * cbar * (⨆ j : Fin m, B_h j) ^ 2) /
          (β * (2 - β) * (1 - √(max 0 (1 - Λ)) - δ * Λ) * (k : ℝ) ^ (1 - γ))) ^ (1 / q) *
          (2 * E_v0 ^ (1 / q))) := by
  intro X Xstar μ zeta xi Λ α₀ L_cal α E_v0
  obtain ⟨⟨hP₁, hP₂⟩, ⟨hzeta, hxi⟩, hB_eq, hL_eq, hdiv_C⟩ :=
    minibatch_sampling_identities hβ₀ hβ₂ hτ₁ hτ₂ hS₁ hS₂ hf hg hh hbdd hbdd_h hhold
  obtain ⟨hα₀_eq19, hnum_pos, hα₀_frac⟩ :=
    smooth_subcase_stepsize_props hτ₁ hL_pos hδ hα₀_pos hL_eq
  have hc2 := case2_rates P₁ P₂ hY_closed hY_conv hf hg hh hbdd hbdd_h hhold hzeta hxi hα₀_pos
    hα₀_eq19 hγ₀ hγ₁ hβ₀ hβ₂ hx₀ hxStar (by rwa [hB_eq]) hk
  dsimp only at hc2; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hτ₁_pos : (0 : ℝ) < τ₁ := Nat.cast_pos.mpr hτ₁
  have hτ₂_pos : (0 : ℝ) < τ₂ := Nat.cast_pos.mpr hτ₂
  have hp_pos : 0 < 2 * γ - 1 := by linarith
  have hk_rpow_pos : 0 < (k : ℝ) ^ (1 - γ) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)) _
  refine ⟨hc2.1.trans_eq ?_, fun hF_lb ↦ (hc2.2 hF_lb).trans_eq ?_⟩
  · change 2 / (2 * γ - 1) * (2 * E_v0) / (α₀ * (k : ℝ) ^ (1 - γ)) = _
    dsimp only [α₀, Λ]; rw [hα₀_frac]
    field_simp [hp_pos.ne', hτ₁_pos.ne', hN_pos.ne', hL_pos.ne', hnum_pos.ne', hk_rpow_pos.ne']
  · change (2 / (2 * γ - 1) / (constrStepsizeConst β (stochHolderConst P₂ constrSamplingVec cbar)
        (stochConstrB B_h 1) * α₀ * (k : ℝ) ^ (1 - γ))) ^ (1 / q) * (2 * E_v0 ^ (1 / q)) = _
    congr 1; congr 1
    rw [mul_assoc _ α₀, hdiv_C _ _ (mul_pos (show 0 < α₀ from hα₀_pos) hk_rpow_pos).ne']
    dsimp only [α₀, Λ]; rw [hα₀_frac]; have h2mβ_pos : 0 < 2 - β := sub_pos.mpr hβ₂
    field_simp [hp_pos.ne', hτ₁_pos.ne', hτ₂_pos.ne', hN_pos.ne', hL_pos.ne', hβ₀.ne',
      h2mβ_pos.ne', hnum_pos.ne', hk_rpow_pos.ne']

/-- Zero-noise interpolation mini-batch rates (`B = 0`, `γ ∈ [0, 1)`): unconditional
`O((N / τ₁) / k^(1 - γ))` optimality and `O((N * m) / (τ₁ * τ₂ * k^(1 - γ)))^(1/q)` feasibility
without any `hF_lb` assumption. -/
theorem zero_noise_minibatch_rates (hτ₁ : 1 ≤ τ₁) (hτ₂ : 1 ≤ τ₂)
    (hS₁ : (∃ P : Finpartition (Finset.univ : Finset (Fin N)), (∀ I ∈ P.parts, I.card = τ₁) ∧
      P₁ = partitionSamplingMeasure P) ∨ (τ₁ ≤ N ∧ P₁ = niceSamplingMeasure N τ₁))
    (hS₂ : (∃ P : Finpartition (Finset.univ : Finset (Fin m)), (∀ J ∈ P.parts, J.card = τ₂) ∧
      P₂ = partitionSamplingMeasure P) ∨ (τ₂ ≤ m ∧ P₂ = niceSamplingMeasure m τ₂))
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y) (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (hh : ∀ j, ConvexOn ℝ univ (h j))
    (hbdd : HasBoundedObjGrad Y f g Fstar 0 L) (hbdd_h : HasBoundedConstrSubgrad Y h B_h)
    (hhold : HasHolderianGrowth Y h cbar q) (hL_pos : 0 < L) {δ γ : ℝ} (hδ : 0 < δ)
    (hα₀_pos : 0 < (1 - √(max 0 (1 - ((N : ℝ) / τ₁) * L))) / (((N : ℝ) / τ₁) * L) - δ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {β : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2) {x₀ : Vec n}
    (hx₀ : x₀ ∈ Y) {xStar : Vec n} (hxStar : xStar ∈ optimalSet Y f g h Fstar) {k : ℕ}
    (hk : 1 ≤ k) :
    let X := feasibleSet Y h; let Xstar := optimalSet Y f g h Fstar; let μ := trajMeasure P₁ P₂
    let zeta := objSamplingVec P₁; let xi := constrSamplingVec; let Λ := ((N : ℝ) / τ₁) * L
    let α₀ := (1 - √(max 0 (1 - Λ))) / Λ - δ; let L_cal := stochGradL P₁ zeta L
    let α := polyStepsize α₀ γ
    let E_v0 := ∫ ω, ‖sspV Y f g h zeta xi α β x₀ ω 0 -
        Optimization.metricProj Xstar (sspV Y f g h zeta xi α β x₀ ω 0)‖ ^ 2 ∂μ
    (∫ ω, (objFun f g (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) - Fstar)
        ∂μ ≤ 2 * ((N : ℝ) / τ₁) * (L * E_v0) /
          ((1 - √(max 0 (1 - Λ)) - δ * Λ) * (k : ℝ) ^ (1 - γ))) ∧
    (∫ ω, (Metric.infDist (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) X) ^ 2
        ∂μ ≤ (2 * ((N : ℝ) * m) / ((τ₁ : ℝ) * τ₂ * (k : ℝ) ^ (1 - γ)) *
        (L * cbar * (⨆ j : Fin m, B_h j) ^ 2 /
          (β * (2 - β) * (1 - √(max 0 (1 - Λ)) - δ * Λ)))) ^ (1 / q) * E_v0 ^ (1 / q)) := by
  intro X Xstar μ zeta xi Λ α₀ L_cal α E_v0
  obtain ⟨⟨hP₁, hP₂⟩, ⟨hzeta, hxi⟩, hB_eq, hL_eq, hdiv_C⟩ :=
    minibatch_sampling_identities hβ₀ hβ₂ hτ₁ hτ₂ hS₁ hS₂ hf hg hh hbdd hbdd_h hhold
  obtain ⟨hα₀_eq19, hnum_pos, hα₀_frac⟩ :=
    smooth_subcase_stepsize_props hτ₁ hL_pos hδ hα₀_pos hL_eq
  have hB0 : stochGradB P₁ zeta 0 = 0 := by rw [hB_eq, mul_zero]
  have hr := polyStepsize_rates_of_bounds P₁ P₂ hY_closed hY_conv hf hg hh hbdd hbdd_h hhold hzeta
    hxi hα₀_pos zero_lt_two le_rfl hγ₀ hα₀_eq19 hβ₀ hβ₂ hx₀ hxStar hk
    (convStepWeightSum_polyStepsize_ge_half hα₀_pos hα₀_eq19 hγ₀ hγ₁ hk) (by rw [hB0]; simp)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hτ₁_pos : (0 : ℝ) < τ₁ := Nat.cast_pos.mpr hτ₁
  have hτ₂_pos : (0 : ℝ) < τ₂ := Nat.cast_pos.mpr hτ₂
  have hk_rpow_pos : 0 < (k : ℝ) ^ (1 - γ) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)) _
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one (hasHolderianGrowth_def Y h cbar q ▸ hhold).2.1
  have hfeas := hr.2 (objFun_ge_Fstar_of_B_zero hY_closed hY_conv hf hg hh hbdd hxStar)
  rw [hB0, mul_zero, Real.zero_rpow (one_div_pos.mpr hq_pos).ne', add_zero] at hfeas
  refine ⟨hr.1.trans_eq ?_, hfeas.trans_eq ?_⟩
  · change 2 * (E_v0 / α₀ + α₀ * (stochGradB P₁ zeta 0) ^ 2 * 0) / (k : ℝ) ^ (1 - γ) = _
    rw [mul_zero, add_zero]; dsimp only [α₀, Λ]; rw [hα₀_frac]
    field_simp [hτ₁_pos.ne', hN_pos.ne', hL_pos.ne', hnum_pos.ne', hk_rpow_pos.ne']
  · change (2 / (constrStepsizeConst β (stochHolderConst P₂ constrSamplingVec cbar)
        (stochConstrB B_h 1) * α₀ * (k : ℝ) ^ (1 - γ))) ^ (1 / q) * E_v0 ^ (1 / q) = _
    congr 1; congr 1
    rw [mul_assoc _ α₀, hdiv_C _ _ (mul_pos (show 0 < α₀ from hα₀_pos) hk_rpow_pos).ne']
    dsimp only [α₀, Λ]; rw [hα₀_frac]; have h2mβ_pos : 0 < 2 - β := sub_pos.mpr hβ₂
    field_simp [hτ₁_pos.ne', hτ₂_pos.ne', hN_pos.ne', hL_pos.ne', hβ₀.ne', h2mβ_pos.ne',
      hnum_pos.ne', hk_rpow_pos.ne']

/-- Constant-stepsize zero-noise mini-batch rates (`B = 0`, `γ = 0`): `O((N / τ₁) / k)` optimality
and `O((N * m) / (τ₁ * τ₂ * k))^(1/q)` feasibility without `hF_lb`. -/
theorem zero_noise_const_stepsize_rates (hτ₁ : 1 ≤ τ₁) (hτ₂ : 1 ≤ τ₂)
    (hS₁ : (∃ P : Finpartition (Finset.univ : Finset (Fin N)), (∀ I ∈ P.parts, I.card = τ₁) ∧
      P₁ = partitionSamplingMeasure P) ∨ (τ₁ ≤ N ∧ P₁ = niceSamplingMeasure N τ₁))
    (hS₂ : (∃ P : Finpartition (Finset.univ : Finset (Fin m)), (∀ J ∈ P.parts, J.card = τ₂) ∧
      P₂ = partitionSamplingMeasure P) ∨ (τ₂ ≤ m ∧ P₂ = niceSamplingMeasure m τ₂))
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y) (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (hh : ∀ j, ConvexOn ℝ univ (h j))
    (hbdd : HasBoundedObjGrad Y f g Fstar 0 L) (hbdd_h : HasBoundedConstrSubgrad Y h B_h)
    (hhold : HasHolderianGrowth Y h cbar q) (hL_pos : 0 < L) {δ : ℝ} (hδ : 0 < δ)
    (hα₀_pos : 0 < (1 - √(max 0 (1 - ((N : ℝ) / τ₁) * L))) / (((N : ℝ) / τ₁) * L) - δ)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2) {x₀ : Vec n} (hx₀ : x₀ ∈ Y)
    {xStar : Vec n} (hxStar : xStar ∈ optimalSet Y f g h Fstar) {k : ℕ} (hk : 1 ≤ k) :
    let X := feasibleSet Y h; let Xstar := optimalSet Y f g h Fstar; let μ := trajMeasure P₁ P₂
    let zeta := objSamplingVec P₁; let xi := constrSamplingVec; let Λ := ((N : ℝ) / τ₁) * L
    let α₀ := (1 - √(max 0 (1 - Λ))) / Λ - δ; let L_cal := stochGradL P₁ zeta L
    let α := polyStepsize α₀ 0
    let E_v0 := ∫ ω, ‖sspV Y f g h zeta xi α β x₀ ω 0 -
        Optimization.metricProj Xstar (sspV Y f g h zeta xi α β x₀ ω 0)‖ ^ 2 ∂μ
    (∫ ω, (objFun f g (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) - Fstar)
        ∂μ ≤ 2 * ((N : ℝ) / τ₁) * (L * E_v0) / ((1 - √(max 0 (1 - Λ)) - δ * Λ) * k)) ∧
    (∫ ω, (Metric.infDist (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) X) ^ 2
        ∂μ ≤ (2 * ((N : ℝ) * m) / ((τ₁ : ℝ) * τ₂ * k) *
        (L * cbar * (⨆ j : Fin m, B_h j) ^ 2 /
          (β * (2 - β) * (1 - √(max 0 (1 - Λ)) - δ * Λ)))) ^ (1 / q) * E_v0 ^ (1 / q)) := by
  have hz := zero_noise_minibatch_rates hτ₁ hτ₂ hS₁ hS₂ hY_closed hY_conv hf hg hh hbdd hbdd_h
    hhold hL_pos hδ hα₀_pos le_rfl zero_lt_one hβ₀ hβ₂ hx₀ hxStar hk
  dsimp only at hz; rwa [sub_zero, Real.rpow_one] at hz

end MinibatchSpecializations

end

end Papers.arxiv_2401_10616
