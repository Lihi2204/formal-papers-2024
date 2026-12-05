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

public import Papers.arxiv_2401_10616.FeasibilityRecurrence

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Convex-Case Ergodic Convergence Analysis (Eq. 19 & Theorem 4.4)

Formalization of the quadratic stepsize characterization Eq. (19) (`stepsize_weight_lt_one_iff`,
`stepsize_weight_le_lt_one_iff`) and Theorem 4.4 (`nonstrong_convex_convergence`,
`nonstrong_convex_convergence_det_v0`, `nonstrong_convex_feasibility_convergence`) of *Mini-batch
stochastic subgradient for functional constrained optimization* (`arXiv:2401.10616v1`, Section 4.1),
proved under standard Lean axioms.

## Main declarations

- `stepsize_weight_lt_one_iff`, `stepsize_weight_le_lt_one_iff` (Eq. 19).
- `nonstrong_convex_convergence`, `nonstrong_convex_convergence_det_v0` (Theorem 4.4 optimality).
- `nonstrong_convex_feasibility_convergence` (Theorem 4.4 feasibility).

## Source correspondence

- `minibatch_subgradient2022.tex`, Section 4, lines 533–586:
  stepsize condition Eq. (19) and Theorem 4.4.

## Formalization Notes

- For `L_cal > 1`, `α_k = 1 / L_cal` satisfies the weak inequality
  `0 < α_k ≤ α_k (2 - α_k L_cal) < 1` (`stepsize_weight_le_lt_one_iff` gives the full
  three-branch equivalence `(0, 1/L_cal]` when `1 < L_cal`), while Theorem 4.4's feasibility bound
  additionally requires bounding `∑ w_t 𝔼[F(x_t) - F^*]` from below; see
  `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2401_10616

open MeasureTheory Set
open scoped BigOperators InnerProductSpace ENNReal

public section

/-! ### 5. Stepsize Condition & Ergodic Convergence Theorem (Eq. 19 & Theorem 4.4) -/

private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (k : ℕ) :
    ∑ t ∈ Finset.Icc 1 k, f t = ∑ t ∈ Finset.range k, f (t + 1) := by
  rw [← Finset.Ico_succ_right_eq_Icc 1 k, Order.succ_eq_add_one, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun t _ ↦ congrArg f (Nat.add_comm 1 t)

/-- Characterization of the strict quadratic stepsize condition
`0 < α_k < α_k (2 - α_k L_cal) < 1` for all `L_cal ≥ 0`: equivalent to `α_k ∈ (0, 1/2)` when
`L_cal = 0` and `α_k ∈ (0, (1 - √((1 - L_cal)_+)) / L_cal)` when `L_cal > 0`. -/
theorem stepsize_weight_lt_one_iff {L_cal : ℝ} (hL : 0 ≤ L_cal) (α_k : ℝ) :
    (0 < α_k ∧ α_k < α_k * (2 - α_k * L_cal) ∧ α_k * (2 - α_k * L_cal) < 1) ↔
      (L_cal = 0 ∧ 0 < α_k ∧ α_k < 1 / 2) ∨
        (0 < L_cal ∧ 0 < α_k ∧ α_k < (1 - Real.sqrt (max 0 (1 - L_cal))) / L_cal) := by
  constructor
  · rintro ⟨hα, hmid, hlt1⟩
    rcases eq_or_lt_of_le hL with rfl | hL_pos
    · exact Or.inl ⟨rfl, hα, by linarith⟩
    · refine Or.inr ⟨hL_pos, hα, (lt_div_iff₀ hL_pos).mpr ?_⟩
      have hprod_lt : α_k * L_cal < 1 := by nlinarith
      by_cases h1L : 1 - L_cal ≤ 0
      · rw [max_eq_left h1L, Real.sqrt_zero, sub_zero]
        exact hprod_lt
      · have h1L_pos : 0 < 1 - L_cal := not_le.mp h1L
        rw [max_eq_right h1L_pos.le]
        have hsq : (Real.sqrt (1 - L_cal)) ^ 2 < (1 - α_k * L_cal) ^ 2 := by
          rw [Real.sq_sqrt h1L_pos.le]
          nlinarith
        nlinarith [Real.sqrt_nonneg (1 - L_cal)]
  · rintro (⟨rfl, hα, hub⟩ | ⟨hL_pos, hα, hub⟩)
    · exact ⟨hα, by linarith, by linarith⟩
    · rw [lt_div_iff₀ hL_pos] at hub
      have hrt_nn : 0 ≤ Real.sqrt (max 0 (1 - L_cal)) := Real.sqrt_nonneg _
      have hprod_lt : α_k * L_cal < 1 := by linarith
      have hsq : max 0 (1 - L_cal) < (1 - α_k * L_cal) ^ 2 := by
        have h1 : Real.sqrt (max 0 (1 - L_cal)) < 1 - α_k * L_cal := by linarith
        have h2 := Real.sq_sqrt (le_max_left 0 (1 - L_cal))
        nlinarith
      have h1L_lt : 1 - L_cal < (1 - α_k * L_cal) ^ 2 :=
        (le_max_right 0 (1 - L_cal)).trans_lt hsq
      refine ⟨hα, by nlinarith, ?_⟩
      have hmul : L_cal * (α_k * (2 - α_k * L_cal) - 1) < 0 := by nlinarith
      nlinarith

/-- Unconditional three-branch characterization of the weak quadratic stepsize condition
`0 < α_k ≤ α_k (2 - α_k L_cal) < 1` for all `L_cal ≥ 0`: `(0, 1/2)` when `L_cal = 0`,
`(0, (1 - √(1 - L_cal)) / L_cal)` when `0 < L_cal ≤ 1`, and `(0, 1 / L_cal]` when
`1 < L_cal`. -/
theorem stepsize_weight_le_lt_one_iff {L_cal : ℝ} (hL : 0 ≤ L_cal) (α_k : ℝ) :
    (0 < α_k ∧ α_k ≤ α_k * (2 - α_k * L_cal) ∧ α_k * (2 - α_k * L_cal) < 1) ↔
      (L_cal = 0 ∧ 0 < α_k ∧ α_k < 1 / 2) ∨
        (0 < L_cal ∧ L_cal ≤ 1 ∧ 0 < α_k ∧ α_k < (1 - Real.sqrt (1 - L_cal)) / L_cal) ∨
        (1 < L_cal ∧ 0 < α_k ∧ α_k ≤ 1 / L_cal) := by
  constructor
  · rintro ⟨hα, hle, hlt1⟩
    rcases eq_or_lt_of_le hL with rfl | hL_pos
    · exact Or.inl ⟨rfl, hα, by linarith⟩
    · have hprod_le : α_k * L_cal ≤ 1 := by nlinarith
      by_cases hL1 : L_cal ≤ 1
      · refine Or.inr (Or.inl ⟨hL_pos, hL1, hα, (lt_div_iff₀ hL_pos).mpr ?_⟩)
        have h1L_nn : 0 ≤ 1 - L_cal := sub_nonneg.mpr hL1
        have hsq : (Real.sqrt (1 - L_cal)) ^ 2 < (1 - α_k * L_cal) ^ 2 := by
          rw [Real.sq_sqrt h1L_nn]; nlinarith
        nlinarith [Real.sqrt_nonneg (1 - L_cal)]
      · have hL1_lt : 1 < L_cal := not_le.mp hL1
        exact Or.inr (Or.inr ⟨hL1_lt, hα, (le_div_iff₀ hL_pos).mpr hprod_le⟩)
  · rintro (⟨rfl, hα, hub⟩ | ⟨hL_pos, hL1, hα, hub⟩ | ⟨hL1, hα, hub⟩)
    · exact ⟨hα, by linarith, by linarith⟩
    · have hlt := (stepsize_weight_lt_one_iff hL α_k).mpr
        (Or.inr ⟨hL_pos, hα, by rwa [max_eq_right (sub_nonneg.mpr hL1)]⟩)
      exact ⟨hlt.1, hlt.2.1.le, hlt.2.2⟩
    · have hL_pos : 0 < L_cal := zero_lt_one.trans hL1
      have hprod_le : α_k * L_cal ≤ 1 := (le_div_iff₀ hL_pos).mp hub
      have hmid : α_k ≤ α_k * (2 - α_k * L_cal) := by nlinarith
      have hsub_nn : 0 ≤ (1 - α_k * L_cal) ^ 2 := sq_nonneg _
      have hmul : L_cal * (α_k * (2 - α_k * L_cal) - 1) =
          (L_cal - 1) * (-1) + (-(1 - α_k * L_cal) ^ 2) := by ring
      have hlt_mul : L_cal * (α_k * (2 - α_k * L_cal) - 1) < 0 := by nlinarith
      refine ⟨hα, hmid, ?_⟩
      nlinarith

private lemma stepsize_weight_bounds_of_antitone {L_cal : ℝ} (hL : 0 ≤ L_cal)
    {α : ℕ → ℝ} (hα_anti : Antitone α) (hα_pos : ∀ t, 0 < α t)
    (hα₀ : 0 < α 0 ∧ α 0 ≤ convStepWeight L_cal α 0 ∧ convStepWeight L_cal α 0 < 1) (t : ℕ) :
    0 < α t ∧ α t ≤ convStepWeight L_cal α t ∧ convStepWeight L_cal α t < 1 := by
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

private lemma convexOn_infDist_rpow {n : ℕ} {X : Set (Vec n)}
    (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun z : Vec n ↦ (Metric.infDist z X) ^ p) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  set y₁ := Optimization.metricProj X z₁
  set y₂ := Optimization.metricProj X z₂
  have hy₁ : y₁ ∈ X := Optimization.metricProj_mem hX_ne hX_closed hX_conv z₁
  have hy₂ : y₂ ∈ X := Optimization.metricProj_mem hX_ne hX_closed hX_conv z₂
  have hdist : Metric.infDist (a • z₁ + b • z₂) X ≤
      a * Metric.infDist z₁ X + b * Metric.infDist z₂ X := by
    calc Metric.infDist (a • z₁ + b • z₂) X
        ≤ ‖(a • z₁ + b • z₂) - (a • y₁ + b • y₂)‖ := by
          rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem (hX_conv hy₁ hy₂ ha hb hab)
      _ = ‖a • (z₁ - y₁) + b • (z₂ - y₂)‖ := by congr 1; module
      _ ≤ a * ‖z₁ - y₁‖ + b * ‖z₂ - y₂‖ :=
          (norm_add_le _ _).trans_eq (by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
      _ = a * Metric.infDist z₁ X + b * Metric.infDist z₂ X := by
          rw [infDist_eq_norm_sub_metricProj hX_ne hX_closed hX_conv z₁,
            infDist_eq_norm_sub_metricProj hX_ne hX_closed hX_conv z₂]
  have hmono : (Metric.infDist (a • z₁ + b • z₂) X) ^ p ≤
      (a * Metric.infDist z₁ X + b * Metric.infDist z₂ X) ^ p :=
    Real.rpow_le_rpow Metric.infDist_nonneg hdist (by linarith)
  have hconv := @(convexOn_rpow hp).2 (Metric.infDist z₁ X) Metric.infDist_nonneg
    (Metric.infDist z₂ X) Metric.infDist_nonneg a b ha hb hab
  simp only [smul_eq_mul] at hconv ⊢
  exact hmono.trans hconv

private lemma sum_rpow_le_of_pos_le_one {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    (∑ i ∈ s, g i) ^ r ≤ ∑ i ∈ s, (g i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hr₀.ne']
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    have ha_nn : 0 ≤ g a := hg a (Finset.mem_insert_self a t)
    have ht_nn : 0 ≤ ∑ i ∈ t, g i :=
      Finset.sum_nonneg fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    exact (Real.rpow_add_le_add_rpow ha_nn ht_nn hr₀.le hr₁).trans
      (add_le_add_right (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)) _)

private lemma ssp_telescoping_bound {n N m : ℕ} [NeZero m] {Ω₁ Ω₂ : Type*}
    [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {Y : Set (Vec n)} (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    {f g : Fin N → Vec n → ℝ} (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    {h : Fin m → Vec n → ℝ} (hh : ∀ j, ConvexOn ℝ Set.univ (h j))
    {Fstar B L cbar q : ℝ} {B_h : Fin m → ℝ}
    (hbdd : HasBoundedObjGrad Y f g Fstar B L)
    (hbdd_h : HasBoundedConstrSubgrad Y h B_h)
    (hhold : HasHolderianGrowth Y h cbar q)
    {zeta : Ω₁ → Fin N → ℝ} (hzeta : IsUnbiasedObjSample P₁ zeta)
    {xi : Ω₂ → Fin m → ℝ} {xiBar : ℝ} (hxi : IsPositiveConstrSample P₂ xi xiBar)
    {α : ℕ → ℝ} (hα_pos : ∀ t, 0 < α t)
    (hw_le : ∀ t, convStepWeight (stochGradL P₁ zeta L) α t ≤ 1)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2)
    {x₀ : Vec n} (hx₀ : x₀ ∈ Y) {xStar : Vec n} (hxStar : xStar ∈ optimalSet Y f g h Fstar)
    (k : ℕ) :
    let X := feasibleSet Y h
    let Xstar := optimalSet Y f g h Fstar
    let μ := trajMeasure P₁ P₂
    let L_cal := stochGradL P₁ zeta L
    let B_cal := stochGradB P₁ zeta B
    let B_h_cal := stochConstrB B_h xiBar
    let c := stochHolderConst P₂ xi cbar
    let C := constrStepsizeConst β c B_h_cal
    (∫ ω, ‖sspV Y f g h zeta xi α β x₀ ω k -
        Optimization.metricProj Xstar (sspV Y f g h zeta xi α β x₀ ω k)‖ ^ 2 ∂μ) +
      C * (∑ t ∈ Finset.Icc 1 k, convStepWeight L_cal α t *
        ∫ ω, (Metric.infDist (sspIter Y f g h zeta xi α β x₀ ω t) X) ^ (2 * q) ∂μ) +
      (∑ t ∈ Finset.Icc 1 k, convStepWeight L_cal α t *
        ∫ ω, (objFun f g (sspIter Y f g h zeta xi α β x₀ ω t) - Fstar) ∂μ) ≤
      (∫ ω, ‖sspV Y f g h zeta xi α β x₀ ω 0 -
          Optimization.metricProj Xstar (sspV Y f g h zeta xi α β x₀ ω 0)‖ ^ 2 ∂μ) +
        B_cal ^ 2 * ∑ t ∈ Finset.range k, (α (t + 1)) ^ 2 := by
  intro X Xstar μ L_cal B_cal B_h_cal c C
  rw [sum_Icc_one_eq_sum_range, sum_Icc_one_eq_sum_range]
  have hxi' := isPositiveConstrSample_def P₂ xi xiBar ▸ hxi
  obtain ⟨hc_pos, _, _⟩ :=
    stoch_holderian_growth P₂ hhold (fun ω₂ j ↦ (hxi'.1 ω₂ j).1) hxi'.2
  have hC_pos : 0 < C := constrStepsizeConst_pos hβ₀ hβ₂ hc_pos (stochConstrB_pos P₂ hbdd_h hxi)
  induction k with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add]
    have hdesc := spg_basic_descent P₁ P₂ hY_closed hY_conv hf hg hh hbdd hzeta xi β hx₀ hxStar
      (s + 1) (hα_pos (s + 1))
    have hrec := iter_opt_dist_recurrence P₁ P₂ hY_closed hY_conv hf hg hh hbdd_h hhold zeta hxi
      α hβ₀ hβ₂ hx₀ hxStar (k := s + 1) (Nat.succ_pos s)
    dsimp only at hdesc hrec
    rw [Nat.add_sub_cancel] at hrec
    have hD_nn : 0 ≤ ∫ ω, (Metric.infDist (sspIter Y f g h zeta xi α β x₀ ω (s + 1)) X) ^
        (2 * q) ∂μ := integral_nonneg fun _ ↦ Real.rpow_nonneg Metric.infDist_nonneg _
    have hw_D : C * (convStepWeight L_cal α (s + 1) *
        ∫ ω, (Metric.infDist (sspIter Y f g h zeta xi α β x₀ ω (s + 1)) X) ^ (2 * q) ∂μ) ≤
        C * ∫ ω, (Metric.infDist (sspIter Y f g h zeta xi α β x₀ ω (s + 1)) X) ^ (2 * q) ∂μ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hw_le (s + 1)) hD_nn) hC_pos.le
    rw [← convStepWeight_def L_cal α (s + 1)] at hdesc
    linarith

/-- Weighted ergodic optimality bound for mini-batch stochastic proximal-subgradient iterates:
under convexity of `f_i`, `g_i`, `h_j`, bounded gradient growth, bounded constraint subgradients,
Hölderian growth, admissible samplings `(zeta, xi)`, nonincreasing positive stepsizes `α` satisfying
`0 < α 0 ≤ convStepWeight L_cal α 0 < 1`, and `0 < β < 2`, the weighted ergodic average `x̂_k`
satisfies the expected optimality bound for all `k ≥ 1`. -/
theorem nonstrong_convex_convergence {n N m : ℕ} [NeZero m] {Ω₁ Ω₂ : Type*}
    [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {Y : Set (Vec n)} (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    {f g : Fin N → Vec n → ℝ} (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    {h : Fin m → Vec n → ℝ} (hh : ∀ j, ConvexOn ℝ Set.univ (h j))
    {Fstar B L cbar q : ℝ} {B_h : Fin m → ℝ}
    (hbdd : HasBoundedObjGrad Y f g Fstar B L)
    (hbdd_h : HasBoundedConstrSubgrad Y h B_h)
    (hhold : HasHolderianGrowth Y h cbar q)
    {zeta : Ω₁ → Fin N → ℝ} (hzeta : IsUnbiasedObjSample P₁ zeta)
    {xi : Ω₂ → Fin m → ℝ} {xiBar : ℝ} (hxi : IsPositiveConstrSample P₂ xi xiBar)
    {α : ℕ → ℝ} (hα_anti : Antitone α) (hα_pos : ∀ t, 0 < α t)
    (hα₀ : 0 < α 0 ∧ α 0 ≤ convStepWeight (stochGradL P₁ zeta L) α 0 ∧
      convStepWeight (stochGradL P₁ zeta L) α 0 < 1)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2)
    {x₀ : Vec n} (hx₀ : x₀ ∈ Y) {xStar : Vec n} (hxStar : xStar ∈ optimalSet Y f g h Fstar)
    {k : ℕ} (hk : 1 ≤ k) :
    let Xstar := optimalSet Y f g h Fstar
    let μ := trajMeasure P₁ P₂
    let L_cal := stochGradL P₁ zeta L
    let B_cal := stochGradB P₁ zeta B
    let E_v0 := ∫ ω, ‖sspV Y f g h zeta xi α β x₀ ω 0 -
        Optimization.metricProj Xstar (sspV Y f g h zeta xi α β x₀ ω 0)‖ ^ 2 ∂μ
    ∫ ω, (objFun f g (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) - Fstar) ∂μ ≤
      (E_v0 + B_cal ^ 2 * ∑ t ∈ Finset.range k, (α (t + 1)) ^ 2) /
        convStepWeightSum L_cal α k := by
  intro Xstar μ L_cal B_cal E_v0
  have hL_nn : 0 ≤ L_cal := by
    dsimp only [L_cal]; rw [stochGradL_def, stochGradSqFactor_def]
    exact mul_nonneg (mul_nonneg (by positivity)
      (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (hasBoundedObjGrad_def Y f g Fstar B L ▸ hbdd).2.1
  have hw_bd := stepsize_weight_bounds_of_antitone hL_nn hα_anti hα_pos hα₀
  have hw_pos : ∀ t, 0 < convStepWeight L_cal α t := fun t ↦ (hw_bd t).1.trans_le (hw_bd t).2.1
  have hSk_pos : 0 < convStepWeightSum L_cal α k :=
    convStepWeightSum_def L_cal α k ▸
      Finset.sum_pos (fun t _ ↦ hw_pos t) (Finset.nonempty_Icc.mpr hk)
  have htel := ssp_telescoping_bound P₁ P₂ hY_closed hY_conv hf hg hh hbdd hbdd_h hhold
    hzeta hxi hα_pos (fun t ↦ (hw_bd t).2.2.le) hβ₀ hβ₂ hx₀ hxStar k
  dsimp only at htel
  have hxi' := isPositiveConstrSample_def P₂ xi xiBar ▸ hxi
  obtain ⟨hc_pos, _, _⟩ :=
    stoch_holderian_growth P₂ hhold (fun ω₂ j ↦ (hxi'.1 ω₂ j).1) hxi'.2
  have hC_pos : 0 < constrStepsizeConst β (stochHolderConst P₂ xi cbar) (stochConstrB B_h xiBar) :=
    constrStepsizeConst_pos hβ₀ hβ₂ hc_pos (stochConstrB_pos P₂ hbdd_h hxi)
  have hEv_nn : 0 ≤ ∫ ω, ‖sspV Y f g h zeta xi α β x₀ ω k -
      Optimization.metricProj Xstar (sspV Y f g h zeta xi α β x₀ ω k)‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hDsum_nn : 0 ≤ ∑ t ∈ Finset.Icc 1 k, convStepWeight L_cal α t *
      ∫ ω, (Metric.infDist (sspIter Y f g h zeta xi α β x₀ ω t) (feasibleSet Y h)) ^ (2 * q) ∂μ :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (hw_pos t).le
      (integral_nonneg fun _ ↦ Real.rpow_nonneg Metric.infDist_nonneg _)
  have hFsum_le : ∑ t ∈ Finset.Icc 1 k, convStepWeight L_cal α t *
      ∫ ω, (objFun f g (sspIter Y f g h zeta xi α β x₀ ω t) - Fstar) ∂μ ≤
      E_v0 + B_cal ^ 2 * ∑ t ∈ Finset.range k, (α (t + 1)) ^ 2 := by
    linarith [mul_nonneg hC_pos.le hDsum_nn]
  have hjensen (ω : ℕ → Ω₁ × Ω₂) :
      objFun f g (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) - Fstar ≤
        ∑ t ∈ Finset.Icc 1 k, (convStepWeight L_cal α t / convStepWeightSum L_cal α k) *
          (objFun f g (sspIter Y f g h zeta xi α β x₀ ω t) - Fstar) := by
    have hw_div_nn : ∀ t ∈ Finset.Icc 1 k,
        0 ≤ convStepWeight L_cal α t / convStepWeightSum L_cal α k :=
      fun t _ ↦ div_nonneg (hw_pos t).le hSk_pos.le
    have hw_sum_one : ∑ t ∈ Finset.Icc 1 k,
        convStepWeight L_cal α t / convStepWeightSum L_cal α k = 1 := by
      rw [← Finset.sum_div, ← convStepWeightSum_def, div_self hSk_pos.ne']
    have havg_eq : convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k =
        ∑ t ∈ Finset.Icc 1 k, (convStepWeight L_cal α t / convStepWeightSum L_cal α k) •
          sspIter Y f g h zeta xi α β x₀ ω t := by
      rw [convErgodicAvg_def, Finset.smul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [smul_smul, inv_mul_eq_div]
    rw [havg_eq]
    have hmap := ConvexOn.map_sum_le (p := fun t ↦ sspIter Y f g h zeta xi α β x₀ ω t)
      (convexOn_objFun hf hg) hw_div_nn hw_sum_one (fun _ _ ↦ trivial)
    simp only [smul_eq_mul] at hmap
    have hsub : ∑ t ∈ Finset.Icc 1 k, (convStepWeight L_cal α t / convStepWeightSum L_cal α k) *
        (objFun f g (sspIter Y f g h zeta xi α β x₀ ω t) - Fstar) =
        (∑ t ∈ Finset.Icc 1 k, (convStepWeight L_cal α t / convStepWeightSum L_cal α k) *
          objFun f g (sspIter Y f g h zeta xi α β x₀ ω t)) - Fstar := by
      simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum_one, one_mul]
    linarith
  have hint_lhs : Integrable (fun ω ↦
      objFun f g (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) - Fstar) μ :=
    integrable_trajMeasure_of_prefix P₁ P₂ k fun ω ω' hω ↦ by
      have havg : convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k =
          convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω') k := by
        rw [convErgodicAvg_def, convErgodicAvg_def]
        congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [sspIter_congr_prefix Y f g h zeta xi α β x₀ t fun s hs ↦
          hω s (lt_of_lt_of_le hs (Finset.mem_Icc.mp ht).2)]
      rw [havg]
  have hint_t (t : ℕ) (ht : t ∈ Finset.Icc 1 k) : Integrable (fun ω ↦
      objFun f g (sspIter Y f g h zeta xi α β x₀ ω t) - Fstar) μ :=
    integrable_trajMeasure_of_prefix P₁ P₂ k fun ω ω' hω ↦ by
      rw [sspIter_congr_prefix Y f g h zeta xi α β x₀ t fun s hs ↦
        hω s (lt_of_lt_of_le hs (Finset.mem_Icc.mp ht).2)]
  have hint_ineq := integral_mono hint_lhs
    (integrable_finsetSum _ fun t ht ↦ (hint_t t ht).const_mul _) hjensen
  rw [integral_finsetSum _ fun t ht ↦ (hint_t t ht).const_mul _] at hint_ineq
  have hrhs_eq : ∑ t ∈ Finset.Icc 1 k,
      ∫ ω, (convStepWeight L_cal α t / convStepWeightSum L_cal α k) *
        (objFun f g (sspIter Y f g h zeta xi α β x₀ ω t) - Fstar) ∂μ =
      (∑ t ∈ Finset.Icc 1 k, convStepWeight L_cal α t *
        ∫ ω, (objFun f g (sspIter Y f g h zeta xi α β x₀ ω t) - Fstar) ∂μ) /
        convStepWeightSum L_cal α k := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [integral_const_mul, div_mul_eq_mul_div]
  exact hint_ineq.trans (hrhs_eq.trans_le (div_le_div_of_nonneg_right hFsum_le hSk_pos.le))

/-- Deterministic-initial-iterate specialization of the convex ergodic optimality bound when
`sspV ... ω 0 = v₀` holds identically across trajectories `ω`. -/
theorem nonstrong_convex_convergence_det_v0 {n N m : ℕ} [NeZero m] {Ω₁ Ω₂ : Type*}
    [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {Y : Set (Vec n)} (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    {f g : Fin N → Vec n → ℝ} (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    {h : Fin m → Vec n → ℝ} (hh : ∀ j, ConvexOn ℝ Set.univ (h j))
    {Fstar B L cbar q : ℝ} {B_h : Fin m → ℝ}
    (hbdd : HasBoundedObjGrad Y f g Fstar B L)
    (hbdd_h : HasBoundedConstrSubgrad Y h B_h)
    (hhold : HasHolderianGrowth Y h cbar q)
    {zeta : Ω₁ → Fin N → ℝ} (hzeta : IsUnbiasedObjSample P₁ zeta)
    {xi : Ω₂ → Fin m → ℝ} {xiBar : ℝ} (hxi : IsPositiveConstrSample P₂ xi xiBar)
    {α : ℕ → ℝ} (hα_anti : Antitone α) (hα_pos : ∀ t, 0 < α t)
    (hα₀ : 0 < α 0 ∧ α 0 ≤ convStepWeight (stochGradL P₁ zeta L) α 0 ∧
      convStepWeight (stochGradL P₁ zeta L) α 0 < 1)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2)
    {x₀ : Vec n} (hx₀ : x₀ ∈ Y) {xStar : Vec n} (hxStar : xStar ∈ optimalSet Y f g h Fstar)
    {v₀ : Vec n} (hv₀ : ∀ ω, sspV Y f g h zeta xi α β x₀ ω 0 = v₀)
    {k : ℕ} (hk : 1 ≤ k) :
    let Xstar := optimalSet Y f g h Fstar
    let μ := trajMeasure P₁ P₂
    let L_cal := stochGradL P₁ zeta L
    let B_cal := stochGradB P₁ zeta B
    ∫ ω, (objFun f g (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) - Fstar) ∂μ ≤
      (‖v₀ - Optimization.metricProj Xstar v₀‖ ^ 2 +
          B_cal ^ 2 * ∑ t ∈ Finset.range k, (α (t + 1)) ^ 2) /
        convStepWeightSum L_cal α k := by
  have hbd := nonstrong_convex_convergence P₁ P₂ hY_closed hY_conv hf hg hh hbdd hbdd_h hhold
    hzeta hxi hα_anti hα_pos hα₀ hβ₀ hβ₂ hx₀ hxStar hk
  dsimp only at hbd
  have hev0 : ∫ ω, ‖sspV Y f g h zeta xi α β x₀ ω 0 -
      Optimization.metricProj (optimalSet Y f g h Fstar)
        (sspV Y f g h zeta xi α β x₀ ω 0)‖ ^ 2 ∂(trajMeasure P₁ P₂) =
      ‖v₀ - Optimization.metricProj (optimalSet Y f g h Fstar) v₀‖ ^ 2 := by
    simp_rw [hv₀]; simp
  rwa [hev0] at hbd

/-- Feasibility bound for the weighted ergodic average `x̂_k` under the domain lower bound
`∀ y ∈ Y, Fstar ≤ objFun f g y` (ensuring `𝔼[F(x_t) - F^*] ≥ 0`), establishing both the
intermediate `ℓ_2` sum feasibility estimate and the `2/q`-power sum estimate. -/
theorem nonstrong_convex_feasibility_convergence {n N m : ℕ} [NeZero m] {Ω₁ Ω₂ : Type*}
    [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {Y : Set (Vec n)} (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    {f g : Fin N → Vec n → ℝ} (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    {h : Fin m → Vec n → ℝ} (hh : ∀ j, ConvexOn ℝ Set.univ (h j))
    {Fstar B L cbar q : ℝ} {B_h : Fin m → ℝ}
    (hbdd : HasBoundedObjGrad Y f g Fstar B L)
    (hbdd_h : HasBoundedConstrSubgrad Y h B_h)
    (hhold : HasHolderianGrowth Y h cbar q)
    (hF_lb : ∀ y ∈ Y, Fstar ≤ objFun f g y)
    {zeta : Ω₁ → Fin N → ℝ} (hzeta : IsUnbiasedObjSample P₁ zeta)
    {xi : Ω₂ → Fin m → ℝ} {xiBar : ℝ} (hxi : IsPositiveConstrSample P₂ xi xiBar)
    {α : ℕ → ℝ} (hα_anti : Antitone α) (hα_pos : ∀ t, 0 < α t)
    (hα₀ : 0 < α 0 ∧ α 0 ≤ convStepWeight (stochGradL P₁ zeta L) α 0 ∧
      convStepWeight (stochGradL P₁ zeta L) α 0 < 1)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2)
    {x₀ : Vec n} (hx₀ : x₀ ∈ Y) {xStar : Vec n} (hxStar : xStar ∈ optimalSet Y f g h Fstar)
    {k : ℕ} (hk : 1 ≤ k) :
    let X := feasibleSet Y h
    let Xstar := optimalSet Y f g h Fstar
    let μ := trajMeasure P₁ P₂
    let L_cal := stochGradL P₁ zeta L
    let B_cal := stochGradB P₁ zeta B
    let B_h_cal := stochConstrB B_h xiBar
    let c := stochHolderConst P₂ xi cbar
    let C := constrStepsizeConst β c B_h_cal
    let S_k := convStepWeightSum L_cal α k
    let E_v0 := ∫ ω, ‖sspV Y f g h zeta xi α β x₀ ω 0 -
        Optimization.metricProj Xstar (sspV Y f g h zeta xi α β x₀ ω 0)‖ ^ 2 ∂μ
    (∫ ω, (Metric.infDist (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) X) ^ 2
        ∂μ ≤
      (1 / (C * S_k)) ^ (1 / q) *
        (E_v0 ^ (1 / q) + (B_cal ^ 2 * ∑ t ∈ Finset.range k, (α (t + 1)) ^ 2) ^ (1 / q))) ∧
    (∫ ω, (Metric.infDist (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) X) ^ 2
        ∂μ ≤
      (1 / (C * S_k)) ^ (1 / q) *
        (E_v0 ^ (1 / q) + B_cal ^ (2 / q) * ∑ t ∈ Finset.range k, (α (t + 1)) ^ (2 / q))) := by
  intro X Xstar μ L_cal B_cal B_h_cal c C S_k E_v0
  have hbdd' := hasBoundedObjGrad_def Y f g Fstar B L ▸ hbdd
  have hq : 1 ≤ q := (hasHolderianGrowth_def Y h cbar q ▸ hhold).2.1
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hL_nn : 0 ≤ L_cal := by
    dsimp only [L_cal]; rw [stochGradL_def, stochGradSqFactor_def]
    exact mul_nonneg (mul_nonneg (by positivity)
      (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hbdd'.2.1
  have hB_nn : 0 ≤ B_cal := by
    dsimp only [B_cal]; rw [stochGradB_def]; exact mul_nonneg (Real.sqrt_nonneg _) hbdd'.1
  have hw_bd := stepsize_weight_bounds_of_antitone hL_nn hα_anti hα_pos hα₀
  have hw_pos : ∀ t, 0 < convStepWeight L_cal α t := fun t ↦ (hw_bd t).1.trans_le (hw_bd t).2.1
  have hSk_pos : 0 < S_k := by
    dsimp only [S_k]; rw [convStepWeightSum_def]
    exact Finset.sum_pos (fun t _ ↦ hw_pos t) (Finset.nonempty_Icc.mpr hk)
  have hxi' := isPositiveConstrSample_def P₂ xi xiBar ▸ hxi
  obtain ⟨hc_pos, _, _⟩ :=
    stoch_holderian_growth P₂ hhold (fun ω₂ j ↦ (hxi'.1 ω₂ j).1) hxi'.2
  have hC_pos : 0 < C := constrStepsizeConst_pos hβ₀ hβ₂ hc_pos (stochConstrB_pos P₂ hbdd_h hxi)
  have hCS_pos : 0 < C * S_k := mul_pos hC_pos hSk_pos
  have htel := ssp_telescoping_bound P₁ P₂ hY_closed hY_conv hf hg hh hbdd hbdd_h hhold
    hzeta hxi hα_pos (fun t ↦ (hw_bd t).2.2.le) hβ₀ hβ₂ hx₀ hxStar k
  dsimp only at htel
  have hEv_nn : 0 ≤ ∫ ω, ‖sspV Y f g h zeta xi α β x₀ ω k -
      Optimization.metricProj Xstar (sspV Y f g h zeta xi α β x₀ ω k)‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hFsum_nn : 0 ≤ ∑ t ∈ Finset.Icc 1 k, convStepWeight L_cal α t *
      ∫ ω, (objFun f g (sspIter Y f g h zeta xi α β x₀ ω t) - Fstar) ∂μ :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (hw_pos t).le (integral_nonneg fun ω ↦
      sub_nonneg.mpr (hF_lb _ (sspIter_mem hY_closed hY_conv f g h zeta xi α β hx₀ ω t)))
  have hDsum_le : C * (∑ t ∈ Finset.Icc 1 k, convStepWeight L_cal α t *
      ∫ ω, (Metric.infDist (sspIter Y f g h zeta xi α β x₀ ω t) X) ^ (2 * q) ∂μ) ≤
      E_v0 + B_cal ^ 2 * ∑ t ∈ Finset.range k, (α (t + 1)) ^ 2 := by
    linarith
  have hX_ne : X.Nonempty := ⟨xStar, optimalSet_subset_feasibleSet Y f g h Fstar hxStar⟩
  have hconv_dist : ConvexOn ℝ Set.univ (fun z : Vec n ↦ (Metric.infDist z X) ^ (2 * q)) :=
    convexOn_infDist_rpow hX_ne (isClosed_feasibleSet hY_closed hh)
      (convex_feasibleSet hY_conv hh) (by linarith)
  have hjensen_sum (ω : ℕ → Ω₁ × Ω₂) :
      (Metric.infDist (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) X) ^ (2 * q) ≤
        ∑ t ∈ Finset.Icc 1 k, (convStepWeight L_cal α t / S_k) *
          (Metric.infDist (sspIter Y f g h zeta xi α β x₀ ω t) X) ^ (2 * q) := by
    have hw_div_nn : ∀ t ∈ Finset.Icc 1 k, 0 ≤ convStepWeight L_cal α t / S_k :=
      fun t _ ↦ div_nonneg (hw_pos t).le hSk_pos.le
    have hw_sum_one : ∑ t ∈ Finset.Icc 1 k, convStepWeight L_cal α t / S_k = 1 := by
      rw [← Finset.sum_div]; dsimp only [S_k]; rw [← convStepWeightSum_def, div_self hSk_pos.ne']
    have havg_eq : convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k =
        ∑ t ∈ Finset.Icc 1 k, (convStepWeight L_cal α t / S_k) •
          sspIter Y f g h zeta xi α β x₀ ω t := by
      rw [convErgodicAvg_def, Finset.smul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [smul_smul, inv_mul_eq_div]
    rw [havg_eq]
    simpa only [smul_eq_mul] using ConvexOn.map_sum_le hconv_dist hw_div_nn hw_sum_one
      (fun _ _ ↦ trivial)
  have havg_congr {ω ω' : ℕ → Ω₁ × Ω₂} (hω : ∀ s < k, ω s = ω' s) :
      convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k =
        convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω') k := by
    rw [convErgodicAvg_def, convErgodicAvg_def]
    congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [sspIter_congr_prefix Y f g h zeta xi α β x₀ t fun s hs ↦
      hω s (lt_of_lt_of_le hs (Finset.mem_Icc.mp ht).2)]
  have hint_2q : Integrable (fun ω ↦
      (Metric.infDist (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) X) ^
        (2 * q)) μ :=
    integrable_trajMeasure_of_prefix P₁ P₂ k fun _ _ hω ↦ by rw [havg_congr hω]
  have hint_sq : Integrable (fun ω ↦
      (Metric.infDist (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) X) ^ 2) μ :=
    integrable_trajMeasure_of_prefix P₁ P₂ k fun _ _ hω ↦ by rw [havg_congr hω]
  have hint_t (t : ℕ) (ht : t ∈ Finset.Icc 1 k) : Integrable (fun ω ↦
      (Metric.infDist (sspIter Y f g h zeta xi α β x₀ ω t) X) ^ (2 * q)) μ :=
    integrable_trajMeasure_of_prefix P₁ P₂ k fun _ _ hω ↦ by
      rw [sspIter_congr_prefix Y f g h zeta xi α β x₀ t fun s hs ↦
        hω s (lt_of_lt_of_le hs (Finset.mem_Icc.mp ht).2)]
  have hint_2q_le : ∫ ω,
      (Metric.infDist (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) X) ^ (2 * q)
        ∂μ ≤
      (1 / (C * S_k)) * (E_v0 + B_cal ^ 2 * ∑ t ∈ Finset.range k, (α (t + 1)) ^ 2) := by
    have hm := integral_mono hint_2q
      (integrable_finsetSum _ fun t ht ↦ (hint_t t ht).const_mul _) hjensen_sum
    rw [integral_finsetSum _ fun t ht ↦ (hint_t t ht).const_mul _] at hm
    have hsum_eq : ∑ t ∈ Finset.Icc 1 k, ∫ ω, (convStepWeight L_cal α t / S_k) *
        (Metric.infDist (sspIter Y f g h zeta xi α β x₀ ω t) X) ^ (2 * q) ∂μ =
        (1 / (C * S_k)) * (C * ∑ t ∈ Finset.Icc 1 k, convStepWeight L_cal α t *
          ∫ ω, (Metric.infDist (sspIter Y f g h zeta xi α β x₀ ω t) X) ^ (2 * q) ∂μ) := by
      have h1 : ∑ t ∈ Finset.Icc 1 k, ∫ ω, (convStepWeight L_cal α t / S_k) *
          (Metric.infDist (sspIter Y f g h zeta xi α β x₀ ω t) X) ^ (2 * q) ∂μ =
          (1 / S_k) * ∑ t ∈ Finset.Icc 1 k, convStepWeight L_cal α t *
            ∫ ω, (Metric.infDist (sspIter Y f g h zeta xi α β x₀ ω t) X) ^ (2 * q) ∂μ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [integral_const_mul]; ring
      rw [h1]; field_simp [hC_pos.ne', hSk_pos.ne']
    exact hm.trans (hsum_eq.trans_le (mul_le_mul_of_nonneg_left hDsum_le (by positivity)))
  have hjensen_q :
      (∫ ω, (Metric.infDist (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) X) ^ 2
        ∂μ) ^ q ≤
      ∫ ω, (Metric.infDist (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) X) ^
        (2 * q) ∂μ := by
    have hconv_q : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun r : ℝ ↦ r ^ q) := convexOn_rpow hq
    have hcont_q : ContinuousOn (fun r : ℝ ↦ r ^ q) (Set.Ici 0) :=
      (Continuous.rpow_const continuous_id fun _ ↦ Or.inr hq_pos.le).continuousOn
    have hcomp_eq : ((fun r : ℝ ↦ r ^ q) ∘ fun ω ↦
        (Metric.infDist (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) X) ^ 2) =
        fun ω ↦ (Metric.infDist (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) X) ^
          (2 * q) := by
      ext ω; dsimp only [Function.comp_def]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul Metric.infDist_nonneg, Nat.cast_ofNat]
    have hint_comp : Integrable ((fun r : ℝ ↦ r ^ q) ∘ fun ω ↦
        (Metric.infDist
          (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) X) ^ 2) μ := by
      rwa [hcomp_eq]
    have hj := ConvexOn.map_integral_le hconv_q hcont_q isClosed_Ici
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint_sq hint_comp
    have hrhs : ∫ ω, ((Metric.infDist
        (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) X) ^ 2) ^ q ∂μ =
        ∫ ω, (Metric.infDist
          (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) X) ^ (2 * q) ∂μ :=
      congrArg (fun φ ↦ ∫ ω, φ ω ∂μ) hcomp_eq
    exact hj.trans_eq hrhs
  have h1q_pos : 0 < 1 / q := one_div_pos.mpr hq_pos
  have h1q_le : 1 / q ≤ 1 := div_le_one_of_le₀ hq hq_pos.le
  have hint_nn : 0 ≤ ∫ ω,
      (Metric.infDist (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) X) ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hEv0_nn : 0 ≤ E_v0 := integral_nonneg fun _ ↦ sq_nonneg _
  have hBsum_nn : 0 ≤ B_cal ^ 2 * ∑ t ∈ Finset.range k, (α (t + 1)) ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hpart1 : ∫ ω,
      (Metric.infDist (convErgodicAvg L_cal α (sspIter Y f g h zeta xi α β x₀ ω) k) X) ^ 2 ∂μ ≤
      (1 / (C * S_k)) ^ (1 / q) *
        (E_v0 ^ (1 / q) + (B_cal ^ 2 * ∑ t ∈ Finset.range k, (α (t + 1)) ^ 2) ^ (1 / q)) := by
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hint_nn q)
      (hjensen_q.trans hint_2q_le) h1q_pos.le
    rw [← Real.rpow_mul hint_nn, mul_one_div_cancel hq_pos.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) (add_nonneg hEv0_nn hBsum_nn)] at hrpow
    exact hrpow.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_add_le_add_rpow hEv0_nn hBsum_nn h1q_pos.le h1q_le) (by positivity))
  refine ⟨hpart1, hpart1.trans ?_⟩
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity)
  rw [Real.mul_rpow (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    ← Real.rpow_natCast B_cal 2, ← Real.rpow_mul hB_nn, Nat.cast_ofNat, mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hB_nn _)
  refine (sum_rpow_le_of_pos_le_one (Finset.range k) (fun t ↦ (α (t + 1)) ^ 2)
    (fun _ _ ↦ sq_nonneg _) h1q_pos h1q_le).trans_eq ?_
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hα_pos (t + 1)).le, Nat.cast_ofNat, mul_one_div]

end

end Papers.arxiv_2401_10616
