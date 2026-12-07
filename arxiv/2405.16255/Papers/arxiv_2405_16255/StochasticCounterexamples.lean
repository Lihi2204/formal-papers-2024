module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinedu Eleh, Masuzyo Mwanza, Ekene
   Aguegboh, Hans-Werner van Wyk, "GeoAdaLer: Geometric Insights into Adaptive Stochastic
   Gradient Descent Algorithms", arXiv:2405.16255 (v2), https://arxiv.org/abs/2405.16255.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SmoothUnitNormalization
public import Papers.arxiv_2405_16255.Stochastic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Counterexamples for Section 5.2 (Theorem 4, Corollary 1) and Appendix C

This module formalizes concrete counterexamples to unconditioned and unscaled regret statements
for `GeoAdaLer` in Section 5.2 and Appendix C of Chinedu Eleh, Masuzyo Mwanza, Ekene Aguegboh,
and Hans-Werner van Wyk, *"GeoAdaLer: Geometric Insights into Adaptive Stochastic Gradient Descent
Algorithms"* (`arXiv:2405.16255v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_16255.counterexampleLoss`, `counterexampleIter`,
  `not_onlineRegret_le_geoRegretBound_small_gamma`, `pseudoHuberIter`,
  `not_onlineRegret_le_geoRegretBound_pseudoHuber_small_gamma`: `γ ≠ 1` scaling counterexamples
  to Equation (11) on `[0, 1]` and globally on `ℝ`.
* `Papers.arxiv_2405_16255.appendixCTelescopingWeight`, `not_appendixC_telescoping_bound`:
  non-monotonicity counterexample for the Appendix C lines 938 & 957 telescoping weight.
* `Papers.arxiv_2405_16255.noProgIter`, `noProgLoss`,
  `refute_theorem4_geoAdaLer_no_prog`, `refute_corollary1_geoAdaLer_no_prog`: bounded-domain
  (`X = Set.Icc 0 2`, `x^* = 0`) `Ω(T)` counterexamples with `γ = 1, β = 0` refuting Theorem 4
  and Corollary 1 without the non-expansive step-progress hypothesis `h_prog`.
* `Papers.arxiv_2405_16255.smoothBarrierLoss`, `unconstrNoProgIter`, `unconstrNoProgLoss`,
  `refute_theorem4_unconstrained_no_prog`: unconstrained (`X = Set.univ`) `Ω(T)` counterexample
  with `γ = 1, β = 0` refuting Theorem 4 without `h_prog`.

## Source correspondence

* Section 5.2, Theorem 4 (Equation (11)), Corollary 1, and Appendix C: all counterexamples above.
-/

public section

noncomputable section

open Filter Set Real
open scoped Topology InnerProductSpace BigOperators

namespace Papers.arxiv_2405_16255

/-! ### Section 5.2 & Appendix C Counterexamples (`γ ≠ 1` and Weight Monotonicity) -/

section Counterexamples

/-- Concrete 1D linear loss family `f_t(x) = x` on `ℝ` (`X = [0, 1]`, `x^* = 0`). -/
def counterexampleLoss (_ : ℕ) (x : ℝ) : ℝ := x

@[simp, grind =]
theorem gradient_counterexampleLoss (t : ℕ) (x : ℝ) : gradient (counterexampleLoss t) x = 1 :=
  (hasDerivAt_id x).hasGradientAt'.gradient

theorem isFirstOrderConvex_counterexampleLoss (t : ℕ) :
    IsFirstOrderConvex (counterexampleLoss t) := by
  refine ⟨differentiable_id, fun x y ↦ ?_⟩
  rw [gradient_counterexampleLoss]; simp [counterexampleLoss]

/-- 1D `GeoAdaLer` trajectory on `counterexampleLoss` starting at `x_1 = 1` with `γ = 1 / 10`. -/
def counterexampleIter : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | t + 2 =>
    geoAdaLerParamStep (gammaSchedule (1 / 10 : ℝ) (t + 1)) (counterexampleIter (t + 1)) 1

@[simp, grind =]
theorem counterexampleIter_one : counterexampleIter 1 = 1 := by
  rw [counterexampleIter]

theorem counterexampleIter_succ {t : ℕ} (ht : 1 ≤ t) :
    counterexampleIter (t + 1) =
      geoAdaLerParamStep (gammaSchedule (1 / 10 : ℝ) t) (counterexampleIter t) 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; rw [add_comm 1 k]; rfl

private theorem counterexample_step_bounds {t : ℕ} (ht : 1 ≤ t) :
    0 ≤ (gammaSchedule (1 / 10 : ℝ) t / Real.sqrt (‖(1 : ℝ)‖ ^ 2 + 1)) * 1 ∧
      (gammaSchedule (1 / 10 : ℝ) t / Real.sqrt (‖(1 : ℝ)‖ ^ 2 + 1)) * 1 ≤ 1 / 10 := by
  have hsqrt_t : (1 : ℝ) ≤ Real.sqrt (t : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr ht)
  have hsqrt_2 : (1 : ℝ) ≤ Real.sqrt (‖(1 : ℝ)‖ ^ 2 + 1) := Real.one_le_sqrt.mpr (by norm_num)
  rw [mul_one, gammaSchedule_def]
  exact ⟨by positivity, (div_le_self (by positivity) hsqrt_2).trans
    (div_le_self (by norm_num) hsqrt_t)⟩

/-- **Counterexample 1 to Equation (11) without `1 / γ` (Linear Loss on `X = [0, 1]`)**:
at `T = 4`, `γ = 1 / 10`, `D = G = 1`, `β = 0`, `λ = 1 / 2`, every iterate stays in `[0, 1]`
where `0` minimizes `∑_{t=1}^4 f_t`, yet `geoRegretBound 1 1 0 (1 / 2) 4 < R(4)`. -/
theorem not_onlineRegret_le_geoRegretBound_small_gamma :
    (∀ t ∈ Finset.Icc 1 4, IsFirstOrderConvex (counterexampleLoss t)) ∧
      (∀ t ∈ Finset.Icc 1 4, counterexampleIter t ∈ Set.Icc (0 : ℝ) 1) ∧
      IsMinOn (fun x : ℝ ↦ ∑ t ∈ Finset.Icc 1 4, counterexampleLoss t x) (Set.Icc (0 : ℝ) 1) 0 ∧
      (∀ t ∈ Finset.Icc 1 4,
        ‖gradient (counterexampleLoss t) (counterexampleIter t)‖ ≤ (1 : ℝ)) ∧
      (∀ t ∈ Finset.Icc 1 4, ‖counterexampleIter t - (0 : ℝ)‖ ≤ (1 : ℝ)) ∧
      (∀ t ∈ Finset.Icc 1 4, counterexampleIter (t + 1) =
        geoAdaLerParamStep (gammaSchedule (1 / 10 : ℝ) t) (counterexampleIter t)
          (dynamicEma (betaSchedule 0 (1 / 2))
            (fun k ↦ gradient (counterexampleLoss k) (counterexampleIter k)) t)) ∧
      (∀ t ∈ Finset.Icc 1 4,
        ‖counterexampleIter (t + 1) - (0 : ℝ)‖ ≤ ‖counterexampleIter t - (0 : ℝ)‖) ∧
      geoRegretBound 1 1 0 (1 / 2) 4 <
        onlineRegret counterexampleLoss counterexampleIter (0 : ℝ) 4 := by
  let m := dynamicEma (betaSchedule 0 (1 / 2))
    (fun k ↦ gradient (counterexampleLoss k) (counterexampleIter k))
  have hm_one : ∀ t : ℕ, 1 ≤ t → m t = 1 := fun t ht ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; rw [add_comm 1 k]; simp [m]
  have h_rec : ∀ t : ℕ, 1 ≤ t →
      counterexampleIter t - 1 / 10 ≤ counterexampleIter (t + 1) ∧
        counterexampleIter (t + 1) ≤ counterexampleIter t := fun t ht ↦ by
    have hstep := counterexampleIter_succ ht
    rw [geoAdaLerParamStep_def, smul_eq_mul] at hstep
    have hb := counterexample_step_bounds ht; constructor <;> linarith
  have hx1 : counterexampleIter 1 = 1 := rfl
  have hx2 := h_rec 1 (by decide); have hx3 := h_rec 2 (by decide)
  have hx4 := h_rec 3 (by decide); have hx5 := h_rec 4 (by decide)
  have h_bounds : ∀ t ∈ Finset.Icc 1 4,
      (6 / 10 : ℝ) ≤ counterexampleIter (t + 1) ∧
        counterexampleIter (t + 1) ≤ counterexampleIter t ∧ counterexampleIter t ≤ 1 := by
    intro t ht; rcases Finset.mem_Icc.mp ht with ⟨ht1, ht4⟩
    interval_cases t <;> exact ⟨by linarith, by linarith, by linarith⟩
  have hmin :
      IsMinOn (fun x : ℝ ↦ ∑ t ∈ Finset.Icc 1 4, counterexampleLoss t x)
        (Set.Icc (0 : ℝ) 1) 0 := by
    intro x hx
    change (∑ _ ∈ Finset.Icc 1 4, (0 : ℝ)) ≤ ∑ _ ∈ Finset.Icc 1 4, x
    exact Finset.sum_le_sum fun _ _ ↦ hx.1
  refine ⟨fun t _ ↦ isFirstOrderConvex_counterexampleLoss t, fun t ht ↦ ?_, hmin,
    fun t _ ↦ by simp, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · have hb := h_bounds t ht; exact ⟨by linarith, hb.2.2⟩
  · have hb := h_bounds t ht
    rw [sub_zero, Real.norm_of_nonneg (by linarith)]; exact hb.2.2
  · have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    change counterexampleIter (t + 1) =
      geoAdaLerParamStep (gammaSchedule (1 / 10) t) (counterexampleIter t) (m t)
    rw [hm_one t ht1]; exact counterexampleIter_succ ht1
  · have hb := h_bounds t ht
    rw [sub_zero, sub_zero, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
    exact hb.2.1
  · have h_regret : (17 / 5 : ℝ) ≤
        onlineRegret counterexampleLoss counterexampleIter (0 : ℝ) 4 := by
      have hIcc : Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} := rfl
      rw [onlineRegret_def, hIcc]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        OfNat.one_ne_ofNat, Nat.reduceEqDiff, not_false_eq_true, or_self,
        Finset.sum_singleton, counterexampleLoss, sub_zero]
      linarith
    have h_sqrt4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h_sqrt2 : Real.sqrt (1 ^ 2 + 1 : ℝ) < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h_bound : geoRegretBound 1 1 0 (1 / 2) 4 < 3 := by
      rw [geoRegretBound_def]; push_cast; rw [h_sqrt4]; linarith
    linarith

/-- Unconstrained 1D `GeoAdaLer` trajectory on the globally smooth convex objective
`Optimization.pseudoHuberPotential` (`Φ(x) = √(x² + 1) - 1`) with `x_1 = 1`, `γ = 1 / 300`. -/
def pseudoHuberIter : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | t + 2 =>
    geoAdaLerParamStep (gammaSchedule (1 / 300 : ℝ) (t + 1)) (pseudoHuberIter (t + 1))
      (gradient (Optimization.pseudoHuberPotential : ℝ → ℝ) (pseudoHuberIter (t + 1)))

@[simp, grind =]
theorem pseudoHuberIter_one : pseudoHuberIter 1 = 1 := by
  rw [pseudoHuberIter]

theorem pseudoHuberIter_succ {t : ℕ} (ht : 1 ≤ t) :
    pseudoHuberIter (t + 1) =
      geoAdaLerParamStep (gammaSchedule (1 / 300 : ℝ) t) (pseudoHuberIter t)
        (gradient (Optimization.pseudoHuberPotential : ℝ → ℝ) (pseudoHuberIter t)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; rw [add_comm 1 k]; rfl

private theorem pseudoHuberIter_bounds : ∀ k : ℕ, k ≤ 64 →
    1 - (k : ℝ) / 300 ≤ pseudoHuberIter (k + 1) ∧ pseudoHuberIter (k + 1) ≤ 1 := by
  intro k
  induction k with
  | zero => intro _; simp [pseudoHuberIter]
  | succ k ih =>
    intro hk
    obtain ⟨hk_low, hk_hi⟩ := ih (Nat.le_trans (Nat.le_succ k) hk)
    have hx_nonneg : 0 ≤ pseudoHuberIter (k + 1) := by
      have hk_cast : (k : ℝ) ≤ 63 := by exact_mod_cast (by omega : k ≤ 63)
      linarith
    set g := gradient (Optimization.pseudoHuberPotential : ℝ → ℝ) (pseudoHuberIter (k + 1))
    have hgrad_eq : g = Optimization.unitNormalize (pseudoHuberIter (k + 1)) :=
      (Optimization.hasGradientAt_pseudoHuberPotential _).gradient
    have hgrad_nonneg : 0 ≤ g := by
      rw [hgrad_eq, Optimization.unitNormalize_def, smul_eq_mul]
      exact mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)) hx_nonneg
    have hgrad_le : g ≤ 1 := by
      rw [hgrad_eq]
      exact (le_abs_self _).trans
        (Optimization.norm_unitNormalize_lt_one (pseudoHuberIter (k + 1))).le
    have hsqrt_k : (1 : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
      Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (Nat.le_add_left 1 k))
    have hsqrt_g : (1 : ℝ) ≤ Real.sqrt (‖g‖ ^ 2 + 1) :=
      Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖g‖])
    have hstep : pseudoHuberIter (k + 2) = pseudoHuberIter (k + 1) -
        (gammaSchedule (1 / 300 : ℝ) (k + 1) / Real.sqrt (‖g‖ ^ 2 + 1)) * g := by
      rw [pseudoHuberIter_succ (Nat.le_add_left 1 k), geoAdaLerParamStep_def, smul_eq_mul]
    set delta := (gammaSchedule (1 / 300 : ℝ) (k + 1) / Real.sqrt (‖g‖ ^ 2 + 1)) * g
    have hdelta0 : 0 ≤ delta := by dsimp [delta]; rw [gammaSchedule_def]; positivity
    have hdelta1 : delta ≤ 1 / 300 := by
      have hfac1 : gammaSchedule (1 / 300 : ℝ) (k + 1) / Real.sqrt (‖g‖ ^ 2 + 1) ≤ 1 / 300 := by
        rw [gammaSchedule_def]
        exact (div_le_self (by positivity) hsqrt_g).trans (div_le_self (by norm_num) hsqrt_k)
      calc
        delta ≤ (1 / 300 : ℝ) * 1 := mul_le_mul hfac1 hgrad_le hgrad_nonneg (by norm_num)
        _ = 1 / 300 := mul_one _
    rw [hstep, Nat.cast_add, Nat.cast_one]
    exact ⟨by linarith, by linarith⟩

/-- **Global Unconstrained Counterexample to Equation (11) without `1 / γ` (`X = ℝ`)**:
for `f_t(x) = Optimization.pseudoHuberPotential x = √(x² + 1) - 1`, ALL standing assumptions
hold globally on `ℝ` (`ConvexOn ℝ univ`, `‖∇f_t(x)‖ < 1 = G` for ALL `x : ℝ`, global minimizer
`IsMinOn ... univ 0`, `‖x_t - 0‖ ≤ 1 = D`, non-expansive step progress) at `T = 64`, `γ = 1 / 300`,
`β = 0`, `λ = 1 / 2`, yet `geoRegretBound 1 1 0 (1 / 2) 64 < R(64)`. -/
theorem not_onlineRegret_le_geoRegretBound_pseudoHuber_small_gamma :
    IsFirstOrderConvex (Optimization.pseudoHuberPotential : ℝ → ℝ) ∧
      IsMinOn (fun x : ℝ ↦ ∑ _ ∈ Finset.Icc 1 64, Optimization.pseudoHuberPotential x)
        Set.univ 0 ∧
      (∀ x : ℝ, ‖gradient (Optimization.pseudoHuberPotential : ℝ → ℝ) x‖ ≤ (1 : ℝ)) ∧
      (∀ t ∈ Finset.Icc 1 64, ‖pseudoHuberIter t - (0 : ℝ)‖ ≤ (1 : ℝ)) ∧
      (∀ t ∈ Finset.Icc 1 64, pseudoHuberIter (t + 1) =
        geoAdaLerParamStep (gammaSchedule (1 / 300 : ℝ) t) (pseudoHuberIter t)
          (dynamicEma (betaSchedule 0 (1 / 2))
            (fun k ↦ gradient (Optimization.pseudoHuberPotential : ℝ → ℝ)
              (pseudoHuberIter k)) t)) ∧
      (∀ t ∈ Finset.Icc 1 64,
        ‖pseudoHuberIter (t + 1) - (0 : ℝ)‖ ≤ ‖pseudoHuberIter t - (0 : ℝ)‖) ∧
      geoRegretBound 1 1 0 (1 / 2) 64 <
        onlineRegret (fun _ ↦ Optimization.pseudoHuberPotential) pseudoHuberIter (0 : ℝ) 64 := by
  have hdiff : Differentiable ℝ (Optimization.pseudoHuberPotential : ℝ → ℝ) :=
    fun x ↦ (Optimization.hasGradientAt_pseudoHuberPotential x).differentiableAt
  have hconv : IsFirstOrderConvex (Optimization.pseudoHuberPotential : ℝ → ℝ) :=
    isFirstOrderConvex_of_convexOn_differentiable Optimization.convexOn_pseudoHuberPotential hdiff
  have hmin : IsMinOn
      (fun x : ℝ ↦ ∑ _ ∈ Finset.Icc 1 64, Optimization.pseudoHuberPotential x) Set.univ 0 := by
    intro x _
    change (∑ _ ∈ Finset.Icc 1 64, Optimization.pseudoHuberPotential 0) ≤
      ∑ _ ∈ Finset.Icc 1 64, Optimization.pseudoHuberPotential x
    exact Finset.sum_le_sum fun _ _ ↦ by
      rw [Optimization.pseudoHuberPotential_zero]
      exact Optimization.pseudoHuberPotential_nonneg x
  have hgrad_all : ∀ x : ℝ, ‖gradient (Optimization.pseudoHuberPotential : ℝ → ℝ) x‖ ≤ 1 := by
    intro x
    rw [(Optimization.hasGradientAt_pseudoHuberPotential x).gradient]
    exact (Optimization.norm_unitNormalize_lt_one x).le
  have h_inv : ∀ t ∈ Finset.Icc 1 64,
      (3 / 4 : ℝ) ≤ pseudoHuberIter t ∧ pseudoHuberIter t ≤ 1 ∧
        (3 / 4 : ℝ) ≤ pseudoHuberIter (t + 1) ∧ pseudoHuberIter (t + 1) ≤ pseudoHuberIter t := by
    intro t ht
    rcases Finset.mem_Icc.mp ht with ⟨ht1, ht64⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht1
    rw [add_comm 1 k]
    have hb_k := pseudoHuberIter_bounds k (by omega)
    have hb_succ := pseudoHuberIter_bounds (k + 1) (by omega)
    have hk_cast : (k : ℝ) ≤ 63 := by exact_mod_cast (by omega : k ≤ 63)
    have hk1_cast : ((k + 1 : ℕ) : ℝ) ≤ 64 := by exact_mod_cast (by omega : k + 1 ≤ 64)
    have hrec : pseudoHuberIter (k + 2) ≤ pseudoHuberIter (k + 1) := by
      have hx0 : 0 ≤ pseudoHuberIter (k + 1) := by linarith
      have hgeq :
          gradient (Optimization.pseudoHuberPotential : ℝ → ℝ) (pseudoHuberIter (k + 1)) =
            Optimization.unitNormalize (pseudoHuberIter (k + 1)) :=
        (Optimization.hasGradientAt_pseudoHuberPotential _).gradient
      have hgnn :
          0 ≤ gradient (Optimization.pseudoHuberPotential : ℝ → ℝ) (pseudoHuberIter (k + 1)) := by
        rw [hgeq, Optimization.unitNormalize_def, smul_eq_mul]
        exact mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)) hx0
      rw [pseudoHuberIter_succ (Nat.le_add_left 1 k), geoAdaLerParamStep_def, smul_eq_mul]
      have hfac0 : 0 ≤ gammaSchedule (1 / 300 : ℝ) (k + 1) / Real.sqrt
          (‖gradient (Optimization.pseudoHuberPotential : ℝ → ℝ)
            (pseudoHuberIter (k + 1))‖ ^ 2 + 1) := by
        rw [gammaSchedule_def]; positivity
      linarith [mul_nonneg hfac0 hgnn]
    exact ⟨by linarith, hb_k.2, by linarith, hrec⟩
  let m := dynamicEma (betaSchedule 0 (1 / 2))
    (fun k ↦ gradient (Optimization.pseudoHuberPotential : ℝ → ℝ) (pseudoHuberIter k))
  have hm_eq : ∀ t : ℕ, 1 ≤ t →
      m t = gradient (Optimization.pseudoHuberPotential : ℝ → ℝ) (pseudoHuberIter t) := by
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [add_comm 1 k]
    simp [m]
  refine ⟨hconv, hmin, hgrad_all, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · have h := h_inv t ht
    rw [sub_zero, Real.norm_of_nonneg (by linarith)]; exact h.2.1
  · have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    change pseudoHuberIter (t + 1) =
      geoAdaLerParamStep (gammaSchedule (1 / 300) t) (pseudoHuberIter t) (m t)
    rw [hm_eq t ht1]; exact pseudoHuberIter_succ ht1
  · have h := h_inv t ht
    rw [sub_zero, sub_zero, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
    exact h.2.2.2
  · have h_term : ∀ t ∈ Finset.Icc 1 64,
        (1 / 4 : ℝ) ≤ Optimization.pseudoHuberPotential (pseudoHuberIter t) -
          Optimization.pseudoHuberPotential (0 : ℝ) := by
      intro t ht
      have ht_lo : (3 / 4 : ℝ) ≤ pseudoHuberIter t := (h_inv t ht).1
      have hsq : (3 / 4 : ℝ) ^ 2 + 1 ≤ ‖pseudoHuberIter t‖ ^ 2 + 1 := by
        rw [Real.norm_eq_abs, sq_abs]; nlinarith
      have hsqrt54 : (5 / 4 : ℝ) = Real.sqrt ((3 / 4 : ℝ) ^ 2 + 1) := by
        rw [show (3 / 4 : ℝ) ^ 2 + 1 = (5 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hsqrt_le : (5 / 4 : ℝ) ≤ Real.sqrt (‖pseudoHuberIter t‖ ^ 2 + 1) := by
        rw [hsqrt54]; exact Real.sqrt_le_sqrt hsq
      rw [Optimization.pseudoHuberPotential_zero, sub_zero, Optimization.pseudoHuberPotential_def]
      linarith
    have h_regret : (16 : ℝ) ≤
        onlineRegret (fun _ ↦ Optimization.pseudoHuberPotential) pseudoHuberIter (0 : ℝ) 64 := by
      calc
        (16 : ℝ) = ∑ _ ∈ Finset.Icc 1 64, (1 / 4 : ℝ) := by simp; norm_num
        _ ≤ onlineRegret (fun _ ↦ Optimization.pseudoHuberPotential)
            pseudoHuberIter (0 : ℝ) 64 :=
          Finset.sum_le_sum h_term
    have h_sqrt64 : Real.sqrt (64 : ℝ) = 8 := by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h_sqrt2 : Real.sqrt (1 ^ 2 + 1 : ℝ) < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h_bound : geoRegretBound 1 1 0 (1 / 2) 64 < 27 / 2 := by
      rw [geoRegretBound_def]; push_cast; rw [h_sqrt64]; linarith
    linarith

/-- Intermediate telescoping weight `1 / (γ_t (1 - β_t))` from Appendix C lines 932–957. -/
def appendixCTelescopingWeight (γ β lam : ℝ) (t : ℕ) : ℝ :=
  1 / (gammaSchedule γ t * (1 - betaSchedule β lam t))

/-- **Appendix C Lines 938 & 957 Counterexample**: with `γ = 1`, `β = 99 / 100`, `λ = 1 / 100`,
the weight `w_t = 1 / (γ_t (1 - β_t))` strictly decreases from `w_1 = 100` to `w_2 < 2`, and on
the non-expansive bounded trajectory `x_1 = 1, x_2 = x_3 = 0, x^* = 0` (`D = 1`),
`∑_{t=1}^2 w_t (‖x_t‖² - ‖x_{t+1}‖²) = 100 > D² w_2` (refuting line 957). -/
theorem not_appendixC_telescoping_bound :
    let w := appendixCTelescopingWeight 1 (99 / 100) (1 / 100)
    let x : ℕ → ℝ := fun t ↦ if t ≤ 1 then 1 else 0
    w 2 < w 1 ∧
      (∀ t ∈ Finset.Icc 1 2, ‖x t - (0 : ℝ)‖ ≤ 1) ∧
      (∀ t ∈ Finset.Icc 1 2, ‖x (t + 1) - (0 : ℝ)‖ ≤ ‖x t - (0 : ℝ)‖) ∧
      (1 : ℝ) ^ 2 / (gammaSchedule 1 2 * (1 - betaSchedule (99 / 100) (1 / 100) 2)) <
        ∑ t ∈ Finset.Icc 1 2, w t * (‖x t - (0 : ℝ)‖ ^ 2 - ‖x (t + 1) - (0 : ℝ)‖ ^ 2) := by
  dsimp only
  set w := appendixCTelescopingWeight 1 (99 / 100) (1 / 100)
  set x : ℕ → ℝ := fun t ↦ if t ≤ 1 then 1 else 0
  have hw1 : w 1 = 100 := by
    simp [w, appendixCTelescopingWeight, gammaSchedule_one, betaSchedule_one]
    norm_num
  have hw2_eq : w 2 = 10000 * Real.sqrt 2 / 9901 := by
    simp only [w, appendixCTelescopingWeight, gammaSchedule_def, betaSchedule_def]
    push_cast
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]; norm_num
  have hsqrt2 : Real.sqrt (2 : ℝ) < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hw2_lt : w 2 < 2 := by rw [hw2_eq]; linarith
  have hsum : ∑ t ∈ Finset.Icc 1 2,
      w t * (‖x t - (0 : ℝ)‖ ^ 2 - ‖x (t + 1) - (0 : ℝ)‖ ^ 2) = 100 := by
    have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := rfl
    rw [hIcc, Finset.sum_pair (by decide)]
    simp [x, hw1]
  refine ⟨by linarith, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · rcases Finset.mem_Icc.mp ht with ⟨ht1, ht2⟩
    interval_cases t <;> simp
  · rcases Finset.mem_Icc.mp ht with ⟨ht1, ht2⟩
    interval_cases t <;> simp
  · rw [hsum, one_pow]
    change w 2 < 100
    linarith

end Counterexamples

/-! ### Bounded-Domain `γ = 1, β = 0` `Ω(T)` Counterexample without `h_prog` -/

section BoundedNoProg

private theorem inv_sqrt_five_sum_two_gt :
    (99 / 100 : ℝ) <
      1 / Real.sqrt 10 + 1 / Real.sqrt 15 + 1 / Real.sqrt 20 + 1 / Real.sqrt 25 := by
  have h10 : (316 / 1000 : ℝ) < 1 / Real.sqrt 10 := by
    rw [lt_div_iff₀ (by positivity)]
    have hlt : Real.sqrt 10 < 1000 / 316 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have h15 : (258 / 1000 : ℝ) < 1 / Real.sqrt 15 := by
    rw [lt_div_iff₀ (by positivity)]
    have hlt : Real.sqrt 15 < 1000 / 258 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have h20 : (223 / 1000 : ℝ) < 1 / Real.sqrt 20 := by
    rw [lt_div_iff₀ (by positivity)]
    have hlt : Real.sqrt 20 < 1000 / 223 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have h25 : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h25]
  linarith

private theorem nine_tenths_lt_four_div_sqrt17 : (9 / 10 : ℝ) < 4 / Real.sqrt 17 := by
  rw [lt_div_iff₀ (by positivity)]
  have h : Real.sqrt 17 < 40 / 9 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

private theorem one_div_sqrt10_lt_third : 1 / Real.sqrt 10 < (1 / 3 : ℝ) := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  have h : (3 : ℝ) < Real.sqrt 10 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

private theorem one_div_sqrt15_lt_three_tenths : 1 / Real.sqrt 15 < (3 / 10 : ℝ) := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  have h : (10 / 3 : ℝ) < Real.sqrt 15 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

private theorem one_div_sqrt20_lt_quarter : 1 / Real.sqrt 20 < (1 / 4 : ℝ) := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  have h : (4 : ℝ) < Real.sqrt 20 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

private theorem geoAdaLerParamStep_neg_half {t : ℕ} (ht : 1 ≤ t) (x : ℝ) :
    geoAdaLerParamStep (gammaSchedule 1 t) x (-1 / 2) = x + 1 / Real.sqrt (5 * (t : ℝ)) := by
  rw [geoAdaLerParamStep_def, gammaSchedule_def, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have hsqrt54 : Real.sqrt ((-1 / 2 : ℝ) ^ 2 + 1) = Real.sqrt 5 / 2 := by
    rw [show (-1 / 2 : ℝ) ^ 2 + 1 = 5 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_mul : Real.sqrt (5 * (t : ℝ)) = Real.sqrt 5 * Real.sqrt (t : ℝ) :=
    Real.sqrt_mul (by norm_num) (t : ℝ)
  have ht_pos : (0 : ℝ) < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht)
  have h5_pos : (0 : ℝ) < Real.sqrt 5 := by positivity
  rw [hsqrt54, hsqrt_mul]
  field_simp [ht_pos.ne', h5_pos.ne']
  ring

private theorem geoAdaLerParamStep_four {t : ℕ} (ht : 1 ≤ t) (x : ℝ) :
    geoAdaLerParamStep (gammaSchedule 1 t) x 4 = x - 4 / Real.sqrt (17 * (t : ℝ)) := by
  rw [geoAdaLerParamStep_def, gammaSchedule_def, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have h17 : (4 : ℝ) ^ 2 + 1 = 17 := by norm_num
  have hsqrt_mul : Real.sqrt (17 * (t : ℝ)) = Real.sqrt 17 * Real.sqrt (t : ℝ) :=
    Real.sqrt_mul (by norm_num) (t : ℝ)
  have ht_pos : (0 : ℝ) < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht)
  have h17_pos : (0 : ℝ) < Real.sqrt 17 := by positivity
  rw [h17, hsqrt_mul]
  field_simp [ht_pos.ne', h17_pos.ne']

private theorem runLen_le_sub_one (P : ℕ → Prop) [DecidablePred P] (r : ℕ → ℕ)
    (hr1 : r 1 = 0) (hr_succ : ∀ t ≥ 1, r (t + 1) = if P (t + 1) then 0 else r t + 1) :
    ∀ t ≥ 1, r t ≤ t - 1 := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => simp [hr1]
  | succ t ht ih =>
    rw [hr_succ t ht]
    split_ifs <;> omega

private theorem runLen_eq_three_data (P : ℕ → Prop) [DecidablePred P] (r : ℕ → ℕ)
    (hP1 : P 1) (hr1 : r 1 = 0)
    (hr_succ : ∀ t ≥ 1, r (t + 1) = if P (t + 1) then 0 else r t + 1)
    {t : ℕ} (ht : 1 ≤ t) (hr3 : r t = 3) :
    4 ≤ t ∧ P (t - 3) ∧ ¬ P (t - 2) ∧ ¬ P (t - 1) ∧ ¬ P t := by
  have hle : r t ≤ t - 1 := runLen_le_sub_one P r hr1 hr_succ t ht
  have ht4 : 4 ≤ t := by omega
  have hrt : r t = if P t then 0 else r (t - 1) + 1 := by
    have h := hr_succ (t - 1) (by omega)
    rwa [show t - 1 + 1 = t by omega] at h
  have hnPt : ¬ P t := by intro h; simp [h] at hrt; omega
  have hr_tm1 : r (t - 1) = 2 := by simp [hnPt] at hrt; omega
  have hrt1 : r (t - 1) = if P (t - 1) then 0 else r (t - 2) + 1 := by
    have h := hr_succ (t - 2) (by omega)
    rwa [show t - 2 + 1 = t - 1 by omega] at h
  have hnPtm1 : ¬ P (t - 1) := by intro h; simp [h] at hrt1; omega
  have hr_tm2 : r (t - 2) = 1 := by simp [hnPtm1] at hrt1; omega
  have hrt2 : r (t - 2) = if P (t - 2) then 0 else r (t - 3) + 1 := by
    have h := hr_succ (t - 3) (by omega)
    rwa [show t - 3 + 1 = t - 2 by omega] at h
  have hnPtm2 : ¬ P (t - 2) := by intro h; simp [h] at hrt2; omega
  have hr_tm3 : r (t - 3) = 0 := by simp [hnPtm2] at hrt2; omega
  have hPtm3 : P (t - 3) := by
    rcases (by omega : t - 3 = 1 ∨ 2 ≤ t - 3) with h1 | h2
    · rw [h1]; exact hP1
    · have hrt3 := hr_succ (t - 4) (by omega)
      rw [show t - 4 + 1 = t - 3 by omega, hr_tm3] at hrt3
      by_contra hn
      simp [hn] at hrt3
  exact ⟨ht4, hPtm3, hnPtm2, hnPtm1, hnPt⟩

private theorem sum_potential_of_runLen_le_four (P : ℕ → Prop) [DecidablePred P]
    (r : ℕ → ℕ) (hP1 : P 1) (hr1 : r 1 = 0)
    (hr_succ : ∀ t ≥ 1, r (t + 1) = if P (t + 1) then 0 else r t + 1)
    (hr_le : ∀ t ≥ 1, r t ≤ 4) {a b c w : ℝ} (hw : 0 ≤ w)
    (hac : 4 * w ≤ a - c) (hbc : b - c = -w) (g : ℕ → ℝ)
    (hg_pos : ∀ t ≥ 1, P t → a ≤ g t) (hg_neg : ∀ t ≥ 1, ¬ P t → b ≤ g t) :
    ∀ T ≥ 1, w * (4 - (r T : ℝ)) ≤ (∑ t ∈ Finset.Icc 1 T, g t) - c * (T : ℝ) := by
  intro T hT
  induction T, hT using Nat.le_induction with
  | base =>
    have hg1 : a ≤ g 1 := hg_pos 1 le_rfl hP1
    simp [hr1]
    linarith
  | succ T hT ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 T), Nat.cast_add, Nat.cast_one]
    have hrT : r T ≤ 4 := hr_le T hT
    have hrT1 : r (T + 1) ≤ 4 := hr_le (T + 1) (Nat.le_succ_of_le hT)
    rw [hr_succ T hT] at hrT1 ⊢
    by_cases hPT : P (T + 1)
    · have hgT : a ≤ g (T + 1) := hg_pos (T + 1) (Nat.le_succ_of_le hT) hPT
      have hr_cast : (r T : ℝ) ≤ 4 := by exact_mod_cast hrT
      have h_pot_nn : 0 ≤ w * (4 - (r T : ℝ)) := mul_nonneg hw (by linarith)
      simp only [hPT, ↓reduceIte, Nat.cast_zero, sub_zero]
      linarith
    · have hgT : b ≤ g (T + 1) := hg_neg (T + 1) (Nat.le_succ_of_le hT) hPT
      simp only [hPT, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      linarith

/-- 1D `GeoAdaLer` trajectory with `γ = 1, β = 0` on `noProgLoss` starting at `x_1 = 1`:
takes negative-loss steps (`g_t = 4`) when `x_t ≥ 1` and positive-drift steps (`g_t = -1 / 2`)
when `x_t < 1`, remaining in `[0, 2]` while incurring `Ω(T)` linear regret against `x^* = 0`. -/
def noProgIter : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | t + 2 =>
    geoAdaLerParamStep (gammaSchedule 1 (t + 1)) (noProgIter (t + 1))
      (if 1 ≤ noProgIter (t + 1) then (4 : ℝ) else -1 / 2)

@[simp, grind =]
theorem noProgIter_one : noProgIter 1 = 1 := by
  rw [noProgIter]

theorem noProgIter_succ {t : ℕ} (ht : 1 ≤ t) :
    noProgIter (t + 1) =
      geoAdaLerParamStep (gammaSchedule 1 t) (noProgIter t)
        (if 1 ≤ noProgIter t then (4 : ℝ) else -1 / 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; rw [add_comm 1 k]; rfl

theorem noProgIter_succ_of_one_le {t : ℕ} (ht : 1 ≤ t) (hx : 1 ≤ noProgIter t) :
    noProgIter (t + 1) = noProgIter t - 4 / Real.sqrt (17 * (t : ℝ)) := by
  rw [noProgIter_succ ht, ite_eq_left_iff.mpr (fun h ↦ (h hx).elim), geoAdaLerParamStep_four ht]

theorem noProgIter_succ_of_lt_one {t : ℕ} (ht : 1 ≤ t) (hx : noProgIter t < 1) :
    noProgIter (t + 1) = noProgIter t + 1 / Real.sqrt (5 * (t : ℝ)) := by
  rw [noProgIter_succ ht, ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hx h).elim),
    geoAdaLerParamStep_neg_half ht]

/-- Bounded-domain (`X = [0, 2]`) linear online loss sequence `f_t(x) = g_t * x` with
`g_t = 4` if `1 ≤ noProgIter t` and `g_t = -1 / 2` if `noProgIter t < 1`. -/
@[expose] def noProgLoss (t : ℕ) (x : ℝ) : ℝ :=
  (if 1 ≤ noProgIter t then (4 : ℝ) else -1 / 2) * x

theorem noProgLoss_def (t : ℕ) (x : ℝ) :
    noProgLoss t x = (if 1 ≤ noProgIter t then (4 : ℝ) else -1 / 2) * x :=
  rfl

@[simp, grind =]
theorem gradient_noProgLoss (t : ℕ) (x : ℝ) :
    gradient (noProgLoss t) x = if 1 ≤ noProgIter t then (4 : ℝ) else -1 / 2 := by
  have hd : HasDerivAt (noProgLoss t) (if 1 ≤ noProgIter t then (4 : ℝ) else -1 / 2) x := by
    have h := (hasDerivAt_id x).const_mul (if 1 ≤ noProgIter t then (4 : ℝ) else -1 / 2)
    rw [mul_one] at h
    exact h
  exact hd.hasGradientAt'.gradient

theorem isFirstOrderConvex_noProgLoss (t : ℕ) : IsFirstOrderConvex (noProgLoss t) := by
  refine ⟨Differentiable.const_mul differentiable_id _, fun x y ↦ ?_⟩
  rw [gradient_noProgLoss, noProgLoss_def, noProgLoss_def]
  change (if 1 ≤ noProgIter t then (4 : ℝ) else -1 / 2) * x +
      (y - x) * (if 1 ≤ noProgIter t then (4 : ℝ) else -1 / 2) ≤
    (if 1 ≤ noProgIter t then (4 : ℝ) else -1 / 2) * y
  linarith

theorem abs_gradient_noProgLoss_le (t : ℕ) (x : ℝ) : |gradient (noProgLoss t) x| ≤ (4 : ℝ) := by
  rw [gradient_noProgLoss]
  split_ifs <;> norm_num

theorem norm_gradient_noProgLoss_le (t : ℕ) (x : ℝ) : ‖gradient (noProgLoss t) x‖ ≤ (4 : ℝ) := by
  rw [Real.norm_eq_abs]
  exact abs_gradient_noProgLoss_le t x

private theorem four_div_sqrt_seventeen_lt {t : ℕ} (ht : 1 ≤ t) :
    4 / Real.sqrt (17 * (t : ℝ)) < 99 / 100 := by
  have h17 : (17 : ℝ) ≤ 17 * (t : ℝ) := by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
    linarith
  have hsqrt_ge : Real.sqrt 17 ≤ Real.sqrt (17 * (t : ℝ)) := Real.sqrt_le_sqrt h17
  have hdiv_le : 4 / Real.sqrt (17 * (t : ℝ)) ≤ 4 / Real.sqrt 17 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt_ge
  have hlt : 4 / Real.sqrt 17 < 99 / 100 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hsqrt_gt : (400 / 99 : ℝ) < Real.sqrt 17 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  exact hdiv_le.trans_lt hlt

private theorem one_div_sqrt_five_lt {t : ℕ} (ht : 1 ≤ t) :
    1 / Real.sqrt (5 * (t : ℝ)) < 1 / 2 := by
  have h5 : (5 : ℝ) ≤ 5 * (t : ℝ) := by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
    linarith
  have hsqrt_ge : Real.sqrt 5 ≤ Real.sqrt (5 * (t : ℝ)) := Real.sqrt_le_sqrt h5
  have hdiv_le : 1 / Real.sqrt (5 * (t : ℝ)) ≤ 1 / Real.sqrt 5 :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) hsqrt_ge
  have hlt : 1 / Real.sqrt 5 < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hsqrt_gt : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  exact hdiv_le.trans_lt hlt

/-- Every iterate `noProgIter t` (`t ≥ 1`) stays in the compact feasible domain `[0, 2]`. -/
theorem noProgIter_mem_Icc {t : ℕ} (ht : 1 ≤ t) : noProgIter t ∈ Set.Icc (0 : ℝ) 2 := by
  induction t, ht using Nat.le_induction with
  | base => simp [noProgIter]
  | succ t ht ih =>
    rcases ih with ⟨hx0, hx2⟩
    by_cases hx1 : 1 ≤ noProgIter t
    · rw [noProgIter_succ_of_one_le ht hx1]
      have hpos : 0 < 4 / Real.sqrt (17 * (t : ℝ)) := by positivity
      have hlt : 4 / Real.sqrt (17 * (t : ℝ)) < 99 / 100 := four_div_sqrt_seventeen_lt ht
      exact ⟨by linarith, by linarith⟩
    · rw [noProgIter_succ_of_lt_one ht (not_le.mp hx1)]
      have hpos : 0 < 1 / Real.sqrt (5 * (t : ℝ)) := by positivity
      have hlt : 1 / Real.sqrt (5 * (t : ℝ)) < 1 / 2 := one_div_sqrt_five_lt ht
      exact ⟨by linarith, by linarith [not_le.mp hx1]⟩

/-- Number of consecutive steps ending at `t` during which `noProgIter < 1`. -/
def runLenNoProg : ℕ → ℕ
  | 0 => 0
  | t + 1 => if 1 ≤ noProgIter (t + 1) then 0 else runLenNoProg t + 1

@[simp, grind =]
theorem runLenNoProg_one : runLenNoProg 1 = 0 := by
  simp [runLenNoProg, noProgIter]

theorem runLenNoProg_succ (t : ℕ) :
    runLenNoProg (t + 1) = if 1 ≤ noProgIter (t + 1) then 0 else runLenNoProg t + 1 := by
  rw [runLenNoProg]

private theorem noProg_base_run_recover : 1 ≤ noProgIter 6 := by
  have hx2 : noProgIter 2 = 1 - 4 / Real.sqrt 17 := by
    have h := noProgIter_succ_of_one_le (t := 1) le_rfl (by simp)
    simpa [noProgIter_one] using h
  have hx2_lt : noProgIter 2 < 1 := by
    rw [hx2]; linarith [show (0 : ℝ) < 4 / Real.sqrt 17 by positivity]
  have hx3 : noProgIter 3 = noProgIter 2 + 1 / Real.sqrt 10 := by
    have h := noProgIter_succ_of_lt_one (t := 2) (by decide) hx2_lt
    rwa [show (5 : ℝ) * ((2 : ℕ) : ℝ) = 10 by norm_num] at h
  have hx3_lt : noProgIter 3 < 1 := by
    linarith [nine_tenths_lt_four_div_sqrt17, one_div_sqrt10_lt_third]
  have hx4 : noProgIter 4 = noProgIter 3 + 1 / Real.sqrt 15 := by
    have h := noProgIter_succ_of_lt_one (t := 3) (by decide) hx3_lt
    rwa [show (5 : ℝ) * ((3 : ℕ) : ℝ) = 15 by norm_num] at h
  have hx4_lt : noProgIter 4 < 1 := by
    linarith [nine_tenths_lt_four_div_sqrt17, one_div_sqrt10_lt_third,
      one_div_sqrt15_lt_three_tenths]
  have hx5 : noProgIter 5 = noProgIter 4 + 1 / Real.sqrt 20 := by
    have h := noProgIter_succ_of_lt_one (t := 4) (by decide) hx4_lt
    rwa [show (5 : ℝ) * ((4 : ℕ) : ℝ) = 20 by norm_num] at h
  have hx5_lt : noProgIter 5 < 1 := by
    linarith [nine_tenths_lt_four_div_sqrt17, one_div_sqrt10_lt_third,
      one_div_sqrt15_lt_three_tenths, one_div_sqrt20_lt_quarter]
  have hx6 : noProgIter 6 = noProgIter 5 + 1 / Real.sqrt 25 := by
    have h := noProgIter_succ_of_lt_one (t := 5) (by decide) hx5_lt
    rwa [show (5 : ℝ) * ((5 : ℕ) : ℝ) = 25 by norm_num] at h
  have h17_lt : 4 / Real.sqrt 17 < 99 / 100 := by
    simpa using four_div_sqrt_seventeen_lt (t := 1) le_rfl
  linarith [inv_sqrt_five_sum_two_gt]

private theorem noProg_run_recover {a : ℕ} (ha : 2 ≤ a) (hprev : 1 ≤ noProgIter (a - 1))
    (h0 : noProgIter a < 1) (h1 : noProgIter (a + 1) < 1)
    (h2 : noProgIter (a + 2) < 1) (h3 : noProgIter (a + 3) < 1) :
    1 ≤ noProgIter (a + 4) := by
  rcases (by omega : a = 2 ∨ 3 ≤ a) with rfl | ha3
  · exact noProg_base_run_recover
  · have ha_prev :
        noProgIter a = noProgIter (a - 1) - 4 / Real.sqrt (17 * ((a - 1 : ℕ) : ℝ)) := by
      have h := noProgIter_succ_of_one_le (t := a - 1) (by omega) hprev
      rwa [show a - 1 + 1 = a by omega] at h
    have hs1 : noProgIter (a + 1) = noProgIter a + 1 / Real.sqrt (5 * (a : ℝ)) :=
      noProgIter_succ_of_lt_one (by omega) h0
    have hs2 :
        noProgIter (a + 2) = noProgIter (a + 1) + 1 / Real.sqrt (5 * ((a + 1 : ℕ) : ℝ)) :=
      noProgIter_succ_of_lt_one (by omega) h1
    have hs3 :
        noProgIter (a + 3) = noProgIter (a + 2) + 1 / Real.sqrt (5 * ((a + 2 : ℕ) : ℝ)) :=
      noProgIter_succ_of_lt_one (by omega) h2
    have hs4 :
        noProgIter (a + 4) = noProgIter (a + 3) + 1 / Real.sqrt (5 * ((a + 3 : ℕ) : ℝ)) :=
      noProgIter_succ_of_lt_one (by omega) h3
    have h_mono : ∀ j ≤ 3,
        1 / Real.sqrt (5 * ((a + 3 : ℕ) : ℝ)) ≤ 1 / Real.sqrt (5 * ((a + j : ℕ) : ℝ)) := by
      intro j hj
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      apply Real.sqrt_le_sqrt
      have hle : (a + j : ℝ) ≤ (a + 3 : ℝ) := by exact_mod_cast (by omega : a + j ≤ a + 3)
      push_cast; linarith
    have h_cmp : 4 / Real.sqrt (17 * ((a - 1 : ℕ) : ℝ)) ≤
        4 / Real.sqrt (5 * ((a + 3 : ℕ) : ℝ)) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      apply Real.sqrt_le_sqrt
      have ha_cast : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha3
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      push_cast; linarith
    have hj0 := h_mono 0 (by decide)
    have hj1 := h_mono 1 (by decide)
    have hj2 := h_mono 2 (by decide)
    have hj3 := h_mono 3 (by decide)
    simp only [add_zero] at hj0
    have h4eq :
        4 * (1 / Real.sqrt (5 * ((a + 3 : ℕ) : ℝ))) = 4 / Real.sqrt (5 * ((a + 3 : ℕ) : ℝ)) := by
      ring
    linarith

private theorem runLenNoProg_inv {t : ℕ} (ht : 1 ≤ t) :
    runLenNoProg t ≤ 4 ∧ (runLenNoProg t = 4 → 1 ≤ noProgIter (t + 1)) := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    obtain ⟨ih_le, ih_four⟩ := ih
    rw [runLenNoProg_succ]
    by_cases hxt : 1 ≤ noProgIter (t + 1)
    · simp [hxt]
    · have hne : runLenNoProg t ≠ 4 := fun h4 ↦ hxt (ih_four h4)
      have hle3 : runLenNoProg t ≤ 3 := by omega
      simp only [hxt, ↓reduceIte]
      refine ⟨by omega, fun h4 ↦ ?_⟩
      have hr3 : runLenNoProg t = 3 := by omega
      have hdata := runLen_eq_three_data (fun k ↦ 1 ≤ noProgIter k) runLenNoProg
        (by simp) runLenNoProg_one (fun k _ ↦ runLenNoProg_succ k) ht hr3
      rcases hdata with ⟨ht4, hPtm3, hnPtm2, hnPtm1, hnPt⟩
      have h3 : noProgIter (t - 2 + 3) < 1 := by
        rw [show t - 2 + 3 = t + 1 by omega]; exact not_le.mp hxt
      have hrec := noProg_run_recover (a := t - 2) (by omega)
        (by rwa [show t - 2 - 1 = t - 3 by omega])
        (not_le.mp hnPtm2)
        (not_le.mp (by rwa [show t - 2 + 1 = t - 1 by omega]))
        (not_le.mp (by rwa [show t - 2 + 2 = t by omega]))
        h3
      rwa [show t - 2 + 4 = t + 2 by omega] at hrec

/-- Consecutive `< 1` runs of `noProgIter` never exceed length `4`. -/
theorem runLenNoProg_le_four {t : ℕ} (ht : 1 ≤ t) : runLenNoProg t ≤ 4 :=
  (runLenNoProg_inv ht).1

/-- Linear `Ω(T)` lower bound on cumulative gradients for `noProgLoss`:
for every `T ≥ 1`, `(2 / 5 : ℝ) * T ≤ ∑ t ∈ Finset.Icc 1 T, gradient (noProgLoss t) (noProgIter t)`.
-/
theorem sum_gradient_noProgLoss_ge {T : ℕ} (hT : 1 ≤ T) :
    (2 / 5 : ℝ) * (T : ℝ) ≤ ∑ t ∈ Finset.Icc 1 T, gradient (noProgLoss t) (noProgIter t) := by
  have hpot := sum_potential_of_runLen_le_four (fun k ↦ 1 ≤ noProgIter k) runLenNoProg
    (by simp) runLenNoProg_one (fun k _ ↦ runLenNoProg_succ k) (fun _ ht ↦ runLenNoProg_le_four ht)
    (a := 4) (b := -1 / 2) (c := 2 / 5) (w := 9 / 10) (by norm_num) (by norm_num) (by norm_num)
    (fun t ↦ gradient (noProgLoss t) (noProgIter t))
    (fun t _ hP ↦ by rw [gradient_noProgLoss, ite_eq_left_iff.mpr (fun h ↦ (h hP).elim)])
    (fun t _ hnP ↦ by rw [gradient_noProgLoss, ite_eq_right_iff.mpr (fun h ↦ (hnP h).elim)]) T hT
  have hr4 : (runLenNoProg T : ℝ) ≤ 4 := by exact_mod_cast runLenNoProg_le_four hT
  have hw_nn : 0 ≤ (9 / 10 : ℝ) * (4 - (runLenNoProg T : ℝ)) := by linarith
  linarith

/-- For every horizon `T ≥ 1`, `x^* = 0` minimizes `∑_{t=1}^T noProgLoss t x` over `[0, 2]`. -/
theorem isMinOn_sum_noProgLoss_zero {T : ℕ} (hT : 1 ≤ T) :
    IsMinOn (fun x : ℝ ↦ ∑ t ∈ Finset.Icc 1 T, noProgLoss t x) (Set.Icc (0 : ℝ) 2) 0 := by
  intro x hx
  have hS : 0 ≤ ∑ t ∈ Finset.Icc 1 T, gradient (noProgLoss t) (noProgIter t) := by
    have hTpos : (0 : ℝ) ≤ (2 / 5 : ℝ) * (T : ℝ) := by positivity
    exact hTpos.trans (sum_gradient_noProgLoss_ge hT)
  have hsum_eq : ∀ y : ℝ,
      (∑ t ∈ Finset.Icc 1 T, noProgLoss t y) =
        (∑ t ∈ Finset.Icc 1 T, gradient (noProgLoss t) (noProgIter t)) * y := fun y ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [noProgLoss_def, gradient_noProgLoss]
  change (∑ t ∈ Finset.Icc 1 T, noProgLoss t 0) ≤ ∑ t ∈ Finset.Icc 1 T, noProgLoss t x
  rw [hsum_eq 0, hsum_eq x, mul_zero]
  exact mul_nonneg hS hx.1

/-- Linear `Ω(T)` cumulative regret lower bound for `noProgLoss` and `noProgIter` at `x^* = 0`:
`(2 / 5 : ℝ) * T ≤ onlineRegret noProgLoss noProgIter 0 T` for every `T ≥ 1`. -/
theorem onlineRegret_noProgLoss_ge {T : ℕ} (hT : 1 ≤ T) :
    (2 / 5 : ℝ) * (T : ℝ) ≤ onlineRegret noProgLoss noProgIter (0 : ℝ) T := by
  have h_term : ∀ t ∈ Finset.Icc 1 T,
      gradient (noProgLoss t) (noProgIter t) ≤
        noProgLoss t (noProgIter t) - noProgLoss t (0 : ℝ) := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hx_mem := noProgIter_mem_Icc ht1
    rw [noProgLoss_def, noProgLoss_def, gradient_noProgLoss, mul_zero, sub_zero]
    split_ifs with h1
    · nlinarith
    · linarith [not_le.mp h1]
  exact (sum_gradient_noProgLoss_ge hT).trans (Finset.sum_le_sum h_term)

/-- **Bounded-Domain Refutation of Theorem 4 without `h_prog` (`X = [0, 2]`, `γ = 1, β = 0`)**:
proves ALL literal Theorem 4 hypotheses (`γ = 1, β = 0, λ = 1 / 2, D = 2, G = 4`, `X = [0, 2]`,
`x^* = 0`) for EVERY horizon `T ≥ 1` (for both `betaSchedule` and `betaSchedulePow`), yet
`R(T) ≥ (2 / 5) T` for all `T ≥ 1`, strictly exceeding `geoRegretBound` at `T = 2500` and
`geoRegretBoundSq` at `T = 10000`. -/
theorem refute_theorem4_geoAdaLer_no_prog :
    (∀ t : ℕ, 1 ≤ t → IsFirstOrderConvex (noProgLoss t)) ∧
      (∀ t : ℕ, 1 ≤ t → noProgIter t ∈ Set.Icc (0 : ℝ) 2) ∧
      (∀ T : ℕ, 1 ≤ T →
        IsMinOn (fun x : ℝ ↦ ∑ t ∈ Finset.Icc 1 T, noProgLoss t x) (Set.Icc (0 : ℝ) 2) 0) ∧
      (∀ t : ℕ, 1 ≤ t → ∀ x : ℝ, ‖gradient (noProgLoss t) x‖ ≤ (4 : ℝ)) ∧
      (∀ t : ℕ, 1 ≤ t → ‖noProgIter t - (0 : ℝ)‖ ≤ (2 : ℝ)) ∧
      (∀ t : ℕ, 1 ≤ t → noProgIter (t + 1) =
        geoAdaLerParamStep (gammaSchedule 1 t) (noProgIter t)
          (dynamicEma (betaSchedule 0 (1 / 2))
            (fun k ↦ gradient (noProgLoss k) (noProgIter k)) t)) ∧
      (∀ t : ℕ, 1 ≤ t → noProgIter (t + 1) =
        geoAdaLerParamStep (gammaSchedule 1 t) (noProgIter t)
          (dynamicEma (betaSchedulePow 0 (1 / 2))
            (fun k ↦ gradient (noProgLoss k) (noProgIter k)) t)) ∧
      (∀ T : ℕ, 1 ≤ T → (2 / 5 : ℝ) * (T : ℝ) ≤ onlineRegret noProgLoss noProgIter (0 : ℝ) T) ∧
      geoRegretBound 2 4 0 (1 / 2) 2500 < onlineRegret noProgLoss noProgIter (0 : ℝ) 2500 ∧
      geoRegretBoundSq 2 4 1 0 (1 / 2) 10000 <
        onlineRegret noProgLoss noProgIter (0 : ℝ) 10000 := by
  let m1 := dynamicEma (betaSchedule 0 (1 / 2)) (fun k ↦ gradient (noProgLoss k) (noProgIter k))
  let m2 :=
    dynamicEma (betaSchedulePow 0 (1 / 2)) (fun k ↦ gradient (noProgLoss k) (noProgIter k))
  have hm1 : ∀ t : ℕ, 1 ≤ t → m1 t = gradient (noProgLoss t) (noProgIter t) := fun t ht ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; rw [add_comm 1 k]; simp [m1]
  have hm2 : ∀ t : ℕ, 1 ≤ t → m2 t = gradient (noProgLoss t) (noProgIter t) := fun t ht ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; rw [add_comm 1 k]; simp [m2]
  have hsqrt17 : Real.sqrt ((4 : ℝ) ^ 2 + 1) < 9 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt2500 : Real.sqrt (2500 : ℝ) = 50 := by
    rw [show (2500 : ℝ) = 50 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt10000 : Real.sqrt (10000 : ℝ) = 100 := by
    rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨fun t _ ↦ isFirstOrderConvex_noProgLoss t, fun _ ht ↦ noProgIter_mem_Icc ht,
    fun _ hT ↦ isMinOn_sum_noProgLoss_zero hT, fun t _ x ↦ norm_gradient_noProgLoss_le t x,
    fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun _ hT ↦ onlineRegret_noProgLoss_ge hT,
    ?_, ?_⟩
  · have hm := noProgIter_mem_Icc ht
    rw [sub_zero, Real.norm_of_nonneg hm.1]; exact hm.2
  · change noProgIter (t + 1) = geoAdaLerParamStep (gammaSchedule 1 t) (noProgIter t) (m1 t)
    rw [hm1 t ht, gradient_noProgLoss]; exact noProgIter_succ ht
  · change noProgIter (t + 1) = geoAdaLerParamStep (gammaSchedule 1 t) (noProgIter t) (m2 t)
    rw [hm2 t ht, gradient_noProgLoss]; exact noProgIter_succ ht
  · have hR := onlineRegret_noProgLoss_ge (T := 2500) (by decide)
    have hB : geoRegretBound 2 4 0 (1 / 2) 2500 < 1000 := by
      rw [geoRegretBound_def]; push_cast; rw [hsqrt2500]
      norm_num at * ; linarith
    push_cast at hR; linarith
  · have hR := onlineRegret_noProgLoss_ge (T := 10000) (by decide)
    have hB : geoRegretBoundSq 2 4 1 0 (1 / 2) 10000 < 4000 := by
      rw [geoRegretBoundSq_def]; push_cast; rw [hsqrt10000]
      norm_num at * ; linarith
    push_cast at hR; linarith

/-- **Bounded-Domain Refutation of Corollary 1 without `h_prog` (`X = [0, 2]`, `x^* = 0`)**:
proves ALL Corollary 1 hypotheses for ALL `T ≥ 1` simultaneously with fixed `x^* = 0`, yet
`(2 / 5 : ℝ) ≤ Filter.limsup (fun T ↦ onlineRegret noProgLoss noProgIter 0 T / T) atTop` and
`0 < Filter.limsup ...` (refuting `limsup ≤ 0`). -/
theorem refute_corollary1_geoAdaLer_no_prog :
    (∀ t : ℕ, 1 ≤ t → IsFirstOrderConvex (noProgLoss t)) ∧
      (∀ t : ℕ, 1 ≤ t → noProgIter t ∈ Set.Icc (0 : ℝ) 2) ∧
      (∀ T : ℕ, 1 ≤ T →
        IsMinOn (fun x : ℝ ↦ ∑ t ∈ Finset.Icc 1 T, noProgLoss t x) (Set.Icc (0 : ℝ) 2) 0) ∧
      (∀ t : ℕ, 1 ≤ t → ∀ x : ℝ, ‖gradient (noProgLoss t) x‖ ≤ (4 : ℝ)) ∧
      (∀ t : ℕ, 1 ≤ t → ‖noProgIter t - (0 : ℝ)‖ ≤ (2 : ℝ)) ∧
      (∀ t : ℕ, 1 ≤ t → noProgIter (t + 1) =
        geoAdaLerParamStep (gammaSchedule 1 t) (noProgIter t)
          (dynamicEma (betaSchedule 0 (1 / 2))
            (fun k ↦ gradient (noProgLoss k) (noProgIter k)) t)) ∧
      (2 / 5 : ℝ) ≤ Filter.limsup
        (fun T : ℕ ↦ onlineRegret noProgLoss noProgIter (0 : ℝ) T / (T : ℝ)) atTop ∧
      0 < Filter.limsup
        (fun T : ℕ ↦ onlineRegret noProgLoss noProgIter (0 : ℝ) T / (T : ℝ)) atTop := by
  let avgR : ℕ → ℝ := fun T ↦ onlineRegret noProgLoss noProgIter (0 : ℝ) T / (T : ℝ)
  have h_low : ∀ᶠ T : ℕ in atTop, (2 / 5 : ℝ) ≤ avgR T := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    exact (le_div_iff₀ hTpos).mpr (by simpa [mul_comm] using onlineRegret_noProgLoss_ge hT)
  have h_hi : ∀ T : ℕ, avgR T ≤ 8 := fun T ↦ by
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp [avgR]
    · have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
      have h_term : ∀ t ∈ Finset.Icc 1 T, noProgLoss t (noProgIter t) - noProgLoss t 0 ≤ 8 := by
        intro t ht
        have hx := noProgIter_mem_Icc (Finset.mem_Icc.mp ht).1
        rw [noProgLoss_def, noProgLoss_def, mul_zero, sub_zero]
        split_ifs <;> linarith [hx.1, hx.2]
      have h_sum : onlineRegret noProgLoss noProgIter (0 : ℝ) T ≤ 8 * (T : ℝ) := by
        calc
          onlineRegret noProgLoss noProgIter (0 : ℝ) T ≤ ∑ _ ∈ Finset.Icc 1 T, (8 : ℝ) :=
            Finset.sum_le_sum h_term
          _ = 8 * (T : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
      exact (div_le_iff₀ hTpos).mpr h_sum
  have h_bdd : IsBoundedUnder (· ≤ ·) atTop avgR := Filter.isBoundedUnder_of ⟨8, h_hi⟩
  have h_limsup : (2 / 5 : ℝ) ≤ Filter.limsup avgR atTop :=
    Filter.le_limsup_of_frequently_le h_low.frequently h_bdd
  have h4 := refute_theorem4_geoAdaLer_no_prog
  exact ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2.1, h4.2.2.2.2.2.1,
    h_limsup, (by norm_num : (0 : ℝ) < 2 / 5).trans_le h_limsup⟩

end BoundedNoProg

/-! ### Unconstrained `γ = 1, β = 0` `Ω(T)` Counterexample without `h_prog` (`X = Set.univ`) -/

section UnconstrainedNoProg

/-- Smooth globally convex barrier loss `f(x) = -3 x + (1 / 5) Φ(50 x + 1)` on `ℝ`, where
`Φ(u) = √(u² + 1) - 1` is `Optimization.pseudoHuberPotential`. -/
@[expose] def smoothBarrierLoss (x : ℝ) : ℝ :=
  -3 * x + (1 / 5 : ℝ) * Optimization.pseudoHuberPotential (50 * x + 1)

theorem smoothBarrierLoss_def (x : ℝ) :
    smoothBarrierLoss x =
      -3 * x + (1 / 5 : ℝ) * Optimization.pseudoHuberPotential (50 * x + 1) :=
  rfl

theorem hasDerivAt_smoothBarrierLoss (x : ℝ) :
    HasDerivAt smoothBarrierLoss (-3 + 10 * Optimization.unitNormalize (50 * x + 1)) x := by
  have h0 : HasDerivAt (fun z : ℝ ↦ -3 * z) (-3) x := by
    have h := (hasDerivAt_id x).const_mul (-3 : ℝ)
    rwa [mul_one] at h
  have h1 : HasDerivAt (fun z : ℝ ↦ 50 * z + 1) 50 x := by
    have h := ((hasDerivAt_id x).const_mul (50 : ℝ)).add_const 1
    rwa [mul_one] at h
  have h2 : HasDerivAt (Optimization.pseudoHuberPotential : ℝ → ℝ)
      (Optimization.unitNormalize (50 * x + 1)) (50 * x + 1) := by
    have hg := (Optimization.hasGradientAt_pseudoHuberPotential (50 * x + 1)).hasFDerivAt
    refine hg.hasDerivAt.congr_deriv ?_
    change ⟪Optimization.unitNormalize (50 * x + 1), (1 : ℝ)⟫_ℝ = _
    simp
  have h3 : HasDerivAt (fun z : ℝ ↦ (1 / 5 : ℝ) * Optimization.pseudoHuberPotential (50 * z + 1))
      (10 * Optimization.unitNormalize (50 * x + 1)) x :=
    ((h2.comp x h1).const_mul (1 / 5 : ℝ)).congr_deriv (by ring)
  exact h0.add h3

theorem hasGradientAt_smoothBarrierLoss (x : ℝ) :
    HasGradientAt smoothBarrierLoss (-3 + 10 * Optimization.unitNormalize (50 * x + 1)) x :=
  (hasDerivAt_smoothBarrierLoss x).hasGradientAt'

@[simp, grind =]
theorem gradient_smoothBarrierLoss (x : ℝ) :
    gradient smoothBarrierLoss x = -3 + 10 * Optimization.unitNormalize (50 * x + 1) :=
  (hasGradientAt_smoothBarrierLoss x).gradient

theorem monotone_gradient_smoothBarrierLoss : Monotone (gradient smoothBarrierLoss) := by
  intro x y hxy
  rw [gradient_smoothBarrierLoss, gradient_smoothBarrierLoss]
  have hu : Optimization.unitNormalize (50 * x + 1) ≤ Optimization.unitNormalize (50 * y + 1) :=
    Optimization.monotone_unitNormalize_real (by linarith)
  linarith

private theorem exists_slope_smoothBarrierLoss {a b : ℝ} (hab : a < b) :
    ∃ c ∈ Set.Ioo a b,
      smoothBarrierLoss b - smoothBarrierLoss a = (b - a) * gradient smoothBarrierLoss c := by
  have hdiff : Differentiable ℝ smoothBarrierLoss :=
    fun z ↦ (hasDerivAt_smoothBarrierLoss z).differentiableAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope smoothBarrierLoss _ hab
    hdiff.continuous.continuousOn
    (fun z _ ↦ (hasDerivAt_smoothBarrierLoss z).congr_deriv (gradient_smoothBarrierLoss z).symm)
  have hba : (b - a) ≠ 0 := (sub_pos.mpr hab).ne'
  exact ⟨c, hc, ((div_eq_iff hba).mp hslope.symm).trans (mul_comm _ _)⟩

theorem isFirstOrderConvex_smoothBarrierLoss : IsFirstOrderConvex smoothBarrierLoss := by
  refine ⟨fun z ↦ (hasDerivAt_smoothBarrierLoss z).differentiableAt, fun x y ↦ ?_⟩
  change smoothBarrierLoss x + (y - x) * gradient smoothBarrierLoss x ≤ smoothBarrierLoss y
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨c, hc, h_eq⟩ := exists_slope_smoothBarrierLoss hxy
    have hgc : gradient smoothBarrierLoss x ≤ gradient smoothBarrierLoss c :=
      monotone_gradient_smoothBarrierLoss hc.1.le
    nlinarith [sub_pos.mpr hxy]
  · simp
  · obtain ⟨c, hc, h_eq⟩ := exists_slope_smoothBarrierLoss hyx
    have hgc : gradient smoothBarrierLoss c ≤ gradient smoothBarrierLoss x :=
      monotone_gradient_smoothBarrierLoss hc.2.le
    nlinarith [sub_pos.mpr hyx]

theorem convexOn_smoothBarrierLoss : ConvexOn ℝ Set.univ smoothBarrierLoss :=
  isFirstOrderConvex_smoothBarrierLoss.convexOn

theorem norm_gradient_smoothBarrierLoss_le (x : ℝ) :
    ‖gradient smoothBarrierLoss x‖ ≤ (13 : ℝ) := by
  rw [gradient_smoothBarrierLoss, Real.norm_eq_abs]
  have h1 : |Optimization.unitNormalize (50 * x + 1)| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (Optimization.norm_unitNormalize_lt_one _).le
  rw [abs_le] at h1 ⊢
  constructor <;> linarith

theorem gradient_smoothBarrierLoss_le_seven (x : ℝ) :
    gradient smoothBarrierLoss x ≤ (7 : ℝ) := by
  rw [gradient_smoothBarrierLoss]
  have h1 : Optimization.unitNormalize (50 * x + 1) ≤ 1 :=
    (le_abs_self _).trans
      (by rw [← Real.norm_eq_abs]; exact (Optimization.norm_unitNormalize_lt_one _).le)
  linarith

private theorem seven_tenths_lt_unitNormalize_one :
    (7 / 10 : ℝ) < Optimization.unitNormalize (1 : ℝ) := by
  rw [Optimization.unitNormalize_def, smul_eq_mul, one_div_mul_eq_div, norm_one, one_pow]
  rw [show (1 : ℝ) + 1 = 2 by norm_num, lt_div_iff₀ (by positivity)]
  have hsqrt2 : Real.sqrt 2 < 10 / 7 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

theorem four_le_gradient_smoothBarrierLoss {x : ℝ} (hx : 0 ≤ x) :
    (4 : ℝ) ≤ gradient smoothBarrierLoss x := by
  rw [gradient_smoothBarrierLoss]
  have h1 : (1 : ℝ) ≤ 50 * x + 1 := by linarith
  have hmono : Optimization.unitNormalize (1 : ℝ) ≤ Optimization.unitNormalize (50 * x + 1) :=
    Optimization.monotone_unitNormalize_real h1
  linarith [seven_tenths_lt_unitNormalize_one]

theorem gradient_smoothBarrierLoss_le_neg_ten {x : ℝ} (hx : x ≤ -1 / 25) :
    gradient smoothBarrierLoss x ≤ (-10 : ℝ) := by
  rw [gradient_smoothBarrierLoss]
  have h1 : 50 * x + 1 ≤ -1 := by linarith
  have hmono : Optimization.unitNormalize (50 * x + 1) ≤ Optimization.unitNormalize (-1 : ℝ) :=
    Optimization.monotone_unitNormalize_real h1
  rw [Optimization.unitNormalize_neg] at hmono
  linarith [seven_tenths_lt_unitNormalize_one]

/-- Unconstrained 1D `GeoAdaLer` trajectory with `γ = 1, β = 0` on `unconstrNoProgLoss` starting
at `x_1 = 1`: uses `smoothBarrierLoss` when `x_t ≥ 1` and `-x / 2` when `x_t < 1`, staying in
`[0, 2]` while incurring `Ω(T)` regret against the global minimizer `x^* ∈ [-1 / 25, 0]`. -/
def unconstrNoProgIter : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | t + 2 =>
    geoAdaLerParamStep (gammaSchedule 1 (t + 1)) (unconstrNoProgIter (t + 1))
      (if 1 ≤ unconstrNoProgIter (t + 1) then
        gradient smoothBarrierLoss (unconstrNoProgIter (t + 1)) else -1 / 2)

@[simp, grind =]
theorem unconstrNoProgIter_one : unconstrNoProgIter 1 = 1 := by
  rw [unconstrNoProgIter]

theorem unconstrNoProgIter_succ {t : ℕ} (ht : 1 ≤ t) :
    unconstrNoProgIter (t + 1) =
      geoAdaLerParamStep (gammaSchedule 1 t) (unconstrNoProgIter t)
        (if 1 ≤ unconstrNoProgIter t then
          gradient smoothBarrierLoss (unconstrNoProgIter t) else -1 / 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; rw [add_comm 1 k]; rfl

/-- Unconstrained (`X = Set.univ`) smooth convex online loss sequence `f_t`:
`f_t(x) = smoothBarrierLoss x` if `1 ≤ unconstrNoProgIter t` and `(-1 / 2) * x` otherwise. -/
@[expose] def unconstrNoProgLoss (t : ℕ) (x : ℝ) : ℝ :=
  if 1 ≤ unconstrNoProgIter t then smoothBarrierLoss x else (-1 / 2 : ℝ) * x

theorem unconstrNoProgLoss_def (t : ℕ) (x : ℝ) :
    unconstrNoProgLoss t x =
      if 1 ≤ unconstrNoProgIter t then smoothBarrierLoss x else (-1 / 2 : ℝ) * x :=
  rfl

theorem hasDerivAt_unconstrNoProgLoss (t : ℕ) (x : ℝ) :
    HasDerivAt (unconstrNoProgLoss t)
      (if 1 ≤ unconstrNoProgIter t then gradient smoothBarrierLoss x else -1 / 2) x := by
  by_cases h : 1 ≤ unconstrNoProgIter t
  · have heq : unconstrNoProgLoss t = smoothBarrierLoss := by
      ext y; rw [unconstrNoProgLoss_def, ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
    rw [heq, ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
    exact (hasDerivAt_smoothBarrierLoss x).congr_deriv (gradient_smoothBarrierLoss x).symm
  · have heq : unconstrNoProgLoss t = fun y : ℝ ↦ (-1 / 2 : ℝ) * y := by
      ext y; rw [unconstrNoProgLoss_def, ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)]
    rw [heq, ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)]
    simpa using (hasDerivAt_id x).const_mul (-1 / 2 : ℝ)

@[simp, grind =]
theorem gradient_unconstrNoProgLoss (t : ℕ) (x : ℝ) :
    gradient (unconstrNoProgLoss t) x =
      if 1 ≤ unconstrNoProgIter t then gradient smoothBarrierLoss x else -1 / 2 :=
  (hasDerivAt_unconstrNoProgLoss t x).hasGradientAt'.gradient

theorem isFirstOrderConvex_unconstrNoProgLoss (t : ℕ) :
    IsFirstOrderConvex (unconstrNoProgLoss t) := by
  by_cases h : 1 ≤ unconstrNoProgIter t
  · have heq : unconstrNoProgLoss t = smoothBarrierLoss := by
      ext y; rw [unconstrNoProgLoss_def, ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
    rw [heq]; exact isFirstOrderConvex_smoothBarrierLoss
  · have heq : unconstrNoProgLoss t = fun y : ℝ ↦ (-1 / 2 : ℝ) * y := by
      ext y; rw [unconstrNoProgLoss_def, ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)]
    rw [heq]
    refine ⟨Differentiable.const_mul differentiable_id _, fun x y ↦ ?_⟩
    have hg : gradient (fun z : ℝ ↦ (-1 / 2 : ℝ) * z) x = -1 / 2 := by
      have hd : HasDerivAt (fun z : ℝ ↦ (-1 / 2 : ℝ) * z) (-1 / 2) x := by
        simpa using (hasDerivAt_id x).const_mul (-1 / 2 : ℝ)
      exact hd.hasGradientAt'.gradient
    rw [hg]
    change (-1 / 2 : ℝ) * x + (y - x) * (-1 / 2) ≤ (-1 / 2 : ℝ) * y
    linarith

theorem norm_gradient_unconstrNoProgLoss_le (t : ℕ) (x : ℝ) :
    ‖gradient (unconstrNoProgLoss t) x‖ ≤ (13 : ℝ) := by
  rw [gradient_unconstrNoProgLoss]
  split_ifs
  · exact norm_gradient_smoothBarrierLoss_le x
  · norm_num

private theorem unitNormalize_four : Optimization.unitNormalize (4 : ℝ) = 4 / Real.sqrt 17 := by
  rw [Optimization.unitNormalize_def, smul_eq_mul, one_div_mul_eq_div, Real.norm_eq_abs, sq_abs]
  norm_num

private theorem unitNormalize_seven : Optimization.unitNormalize (7 : ℝ) = 7 / Real.sqrt 50 := by
  rw [Optimization.unitNormalize_def, smul_eq_mul, one_div_mul_eq_div, Real.norm_eq_abs, sq_abs]
  norm_num

private theorem unconstrNoProgIter_step_bounds_of_one_le {t : ℕ} (ht : 1 ≤ t)
    (hx : 1 ≤ unconstrNoProgIter t) :
    unconstrNoProgIter t - 7 / Real.sqrt (50 * (t : ℝ)) ≤ unconstrNoProgIter (t + 1) ∧
      unconstrNoProgIter (t + 1) ≤ unconstrNoProgIter t - 4 / Real.sqrt (17 * (t : ℝ)) := by
  set g := gradient smoothBarrierLoss (unconstrNoProgIter t)
  have hg4 : 4 ≤ g := four_le_gradient_smoothBarrierLoss (by linarith)
  have hg7 : g ≤ 7 := gradient_smoothBarrierLoss_le_seven (unconstrNoProgIter t)
  have hu4 : 4 / Real.sqrt 17 ≤ Optimization.unitNormalize g := by
    rw [← unitNormalize_four]; exact Optimization.monotone_unitNormalize_real hg4
  have hu7 : Optimization.unitNormalize g ≤ 7 / Real.sqrt 50 := by
    rw [← unitNormalize_seven]; exact Optimization.monotone_unitNormalize_real hg7
  have hstep : unconstrNoProgIter (t + 1) =
      unconstrNoProgIter t - (1 / Real.sqrt (t : ℝ)) * Optimization.unitNormalize g := by
    rw [unconstrNoProgIter_succ ht, ite_eq_left_iff.mpr (fun h ↦ (h hx).elim),
      geoAdaLerParamStep_def, gammaSchedule_def, Optimization.unitNormalize_def, smul_eq_mul,
      smul_eq_mul]
    ring
  have h17_eq : (1 / Real.sqrt (t : ℝ)) * (4 / Real.sqrt 17) = 4 / Real.sqrt (17 * (t : ℝ)) := by
    rw [Real.sqrt_mul (by norm_num) (t : ℝ)]; ring
  have h50_eq : (1 / Real.sqrt (t : ℝ)) * (7 / Real.sqrt 50) = 7 / Real.sqrt (50 * (t : ℝ)) := by
    rw [Real.sqrt_mul (by norm_num) (t : ℝ)]; ring
  have hsqrt_t : 0 ≤ 1 / Real.sqrt (t : ℝ) := by positivity
  have hlo := mul_le_mul_of_nonneg_left hu4 hsqrt_t
  have hhi := mul_le_mul_of_nonneg_left hu7 hsqrt_t
  rw [h17_eq] at hlo
  rw [h50_eq] at hhi
  rw [hstep]
  exact ⟨by linarith, by linarith⟩

theorem unconstrNoProgIter_succ_of_lt_one {t : ℕ} (ht : 1 ≤ t) (hx : unconstrNoProgIter t < 1) :
    unconstrNoProgIter (t + 1) = unconstrNoProgIter t + 1 / Real.sqrt (5 * (t : ℝ)) := by
  rw [unconstrNoProgIter_succ ht, ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hx h).elim),
    geoAdaLerParamStep_neg_half ht]

private theorem seven_div_sqrt_fifty_lt {t : ℕ} (ht : 1 ≤ t) :
    7 / Real.sqrt (50 * (t : ℝ)) < 99 / 100 := by
  have h50 : (50 : ℝ) ≤ 50 * (t : ℝ) := by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
    linarith
  have hsqrt_ge : Real.sqrt 50 ≤ Real.sqrt (50 * (t : ℝ)) := Real.sqrt_le_sqrt h50
  have hdiv_le : 7 / Real.sqrt (50 * (t : ℝ)) ≤ 7 / Real.sqrt 50 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt_ge
  have hlt : 7 / Real.sqrt 50 < 99 / 100 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hsqrt_gt : (700 / 99 : ℝ) < Real.sqrt 50 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  exact hdiv_le.trans_lt hlt

/-- Every iterate `unconstrNoProgIter t` (`t ≥ 1`) stays in `[0, 2]`. -/
theorem unconstrNoProgIter_mem_Icc {t : ℕ} (ht : 1 ≤ t) :
    unconstrNoProgIter t ∈ Set.Icc (0 : ℝ) 2 := by
  induction t, ht using Nat.le_induction with
  | base => simp [unconstrNoProgIter]
  | succ t ht ih =>
    rcases ih with ⟨hx0, hx2⟩
    by_cases hx1 : 1 ≤ unconstrNoProgIter t
    · obtain ⟨hlo, hhi⟩ := unconstrNoProgIter_step_bounds_of_one_le ht hx1
      have hpos : 0 < 4 / Real.sqrt (17 * (t : ℝ)) := by positivity
      have hlt : 7 / Real.sqrt (50 * (t : ℝ)) < 99 / 100 := seven_div_sqrt_fifty_lt ht
      exact ⟨by linarith, by linarith⟩
    · rw [unconstrNoProgIter_succ_of_lt_one ht (not_le.mp hx1)]
      have hpos : 0 < 1 / Real.sqrt (5 * (t : ℝ)) := by positivity
      have hlt : 1 / Real.sqrt (5 * (t : ℝ)) < 1 / 2 := one_div_sqrt_five_lt ht
      exact ⟨by linarith, by linarith [not_le.mp hx1]⟩

/-- Number of consecutive steps ending at `t` during which `unconstrNoProgIter < 1`. -/
def runLenUnconstr : ℕ → ℕ
  | 0 => 0
  | t + 1 => if 1 ≤ unconstrNoProgIter (t + 1) then 0 else runLenUnconstr t + 1

@[simp, grind =]
theorem runLenUnconstr_one : runLenUnconstr 1 = 0 := by
  simp [runLenUnconstr, unconstrNoProgIter]

theorem runLenUnconstr_succ (t : ℕ) :
    runLenUnconstr (t + 1) =
      if 1 ≤ unconstrNoProgIter (t + 1) then 0 else runLenUnconstr t + 1 := by
  rw [runLenUnconstr]

private theorem unconstr_base_run_recover : 1 ≤ unconstrNoProgIter 6 := by
  obtain ⟨hx2_lo, hx2_hi⟩ := unconstrNoProgIter_step_bounds_of_one_le (t := 1) le_rfl (by simp)
  have h1_eq : unconstrNoProgIter 1 = 1 := rfl
  rw [h1_eq, Nat.cast_one, mul_one] at hx2_lo hx2_hi
  have hx2_lt : unconstrNoProgIter 2 < 1 := by
    linarith [show (0 : ℝ) < 4 / Real.sqrt 17 by positivity]
  have hx3 : unconstrNoProgIter 3 = unconstrNoProgIter 2 + 1 / Real.sqrt 10 := by
    have h := unconstrNoProgIter_succ_of_lt_one (t := 2) (by decide) hx2_lt
    rwa [show (5 : ℝ) * ((2 : ℕ) : ℝ) = 10 by norm_num] at h
  have hx3_lt : unconstrNoProgIter 3 < 1 := by
    linarith [nine_tenths_lt_four_div_sqrt17, one_div_sqrt10_lt_third]
  have hx4 : unconstrNoProgIter 4 = unconstrNoProgIter 3 + 1 / Real.sqrt 15 := by
    have h := unconstrNoProgIter_succ_of_lt_one (t := 3) (by decide) hx3_lt
    rwa [show (5 : ℝ) * ((3 : ℕ) : ℝ) = 15 by norm_num] at h
  have hx4_lt : unconstrNoProgIter 4 < 1 := by
    linarith [nine_tenths_lt_four_div_sqrt17, one_div_sqrt10_lt_third,
      one_div_sqrt15_lt_three_tenths]
  have hx5 : unconstrNoProgIter 5 = unconstrNoProgIter 4 + 1 / Real.sqrt 20 := by
    have h := unconstrNoProgIter_succ_of_lt_one (t := 4) (by decide) hx4_lt
    rwa [show (5 : ℝ) * ((4 : ℕ) : ℝ) = 20 by norm_num] at h
  have hx5_lt : unconstrNoProgIter 5 < 1 := by
    linarith [nine_tenths_lt_four_div_sqrt17, one_div_sqrt10_lt_third,
      one_div_sqrt15_lt_three_tenths, one_div_sqrt20_lt_quarter]
  have hx6 : unconstrNoProgIter 6 = unconstrNoProgIter 5 + 1 / Real.sqrt 25 := by
    have h := unconstrNoProgIter_succ_of_lt_one (t := 5) (by decide) hx5_lt
    rwa [show (5 : ℝ) * ((5 : ℕ) : ℝ) = 25 by norm_num] at h
  have h50_lt : 7 / Real.sqrt 50 < 99 / 100 := by
    simpa using seven_div_sqrt_fifty_lt (t := 1) le_rfl
  linarith [inv_sqrt_five_sum_two_gt]

private theorem unconstr_run_recover {a : ℕ} (ha : 2 ≤ a)
    (hprev : 1 ≤ unconstrNoProgIter (a - 1))
    (h0 : unconstrNoProgIter a < 1) (h1 : unconstrNoProgIter (a + 1) < 1)
    (h2 : unconstrNoProgIter (a + 2) < 1) (h3 : unconstrNoProgIter (a + 3) < 1) :
    1 ≤ unconstrNoProgIter (a + 4) := by
  rcases (by omega : a = 2 ∨ 3 ≤ a) with rfl | ha3
  · exact unconstr_base_run_recover
  · have ha_prev : unconstrNoProgIter (a - 1) - 7 / Real.sqrt (50 * ((a - 1 : ℕ) : ℝ)) ≤
        unconstrNoProgIter a := by
      have h := (unconstrNoProgIter_step_bounds_of_one_le (t := a - 1) (by omega) hprev).1
      rwa [show a - 1 + 1 = a by omega] at h
    have hs1 : unconstrNoProgIter (a + 1) = unconstrNoProgIter a + 1 / Real.sqrt (5 * (a : ℝ)) :=
      unconstrNoProgIter_succ_of_lt_one (by omega) h0
    have hs2 : unconstrNoProgIter (a + 2) =
        unconstrNoProgIter (a + 1) + 1 / Real.sqrt (5 * ((a + 1 : ℕ) : ℝ)) :=
      unconstrNoProgIter_succ_of_lt_one (by omega) h1
    have hs3 : unconstrNoProgIter (a + 3) =
        unconstrNoProgIter (a + 2) + 1 / Real.sqrt (5 * ((a + 2 : ℕ) : ℝ)) :=
      unconstrNoProgIter_succ_of_lt_one (by omega) h2
    have hs4 : unconstrNoProgIter (a + 4) =
        unconstrNoProgIter (a + 3) + 1 / Real.sqrt (5 * ((a + 3 : ℕ) : ℝ)) :=
      unconstrNoProgIter_succ_of_lt_one (by omega) h3
    have h_mono : ∀ j ≤ 3,
        1 / Real.sqrt (5 * ((a + 3 : ℕ) : ℝ)) ≤ 1 / Real.sqrt (5 * ((a + j : ℕ) : ℝ)) := by
      intro j hj
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      apply Real.sqrt_le_sqrt
      have hle : (a + j : ℝ) ≤ (a + 3 : ℝ) := by exact_mod_cast (by omega : a + j ≤ a + 3)
      push_cast; linarith
    have ha1_pos : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h_cmp : 7 / Real.sqrt (50 * ((a - 1 : ℕ) : ℝ)) ≤
        4 / Real.sqrt (5 * ((a + 3 : ℕ) : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4),
        ← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by norm_num)]
      apply Real.sqrt_le_sqrt
      have ha_cast : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha3
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      push_cast; linarith
    have hj0 := h_mono 0 (by decide)
    have hj1 := h_mono 1 (by decide)
    have hj2 := h_mono 2 (by decide)
    have hj3 := h_mono 3 (by decide)
    simp only [add_zero] at hj0
    have h4eq :
        4 * (1 / Real.sqrt (5 * ((a + 3 : ℕ) : ℝ))) = 4 / Real.sqrt (5 * ((a + 3 : ℕ) : ℝ)) := by
      ring
    linarith

private theorem runLenUnconstr_inv {t : ℕ} (ht : 1 ≤ t) :
    runLenUnconstr t ≤ 4 ∧ (runLenUnconstr t = 4 → 1 ≤ unconstrNoProgIter (t + 1)) := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    obtain ⟨ih_le, ih_four⟩ := ih
    rw [runLenUnconstr_succ]
    by_cases hxt : 1 ≤ unconstrNoProgIter (t + 1)
    · simp [hxt]
    · have hne : runLenUnconstr t ≠ 4 := fun h4 ↦ hxt (ih_four h4)
      have hle3 : runLenUnconstr t ≤ 3 := by omega
      simp only [hxt, ↓reduceIte]
      refine ⟨by omega, fun h4 ↦ ?_⟩
      have hr3 : runLenUnconstr t = 3 := by omega
      have hdata := runLen_eq_three_data (fun k ↦ 1 ≤ unconstrNoProgIter k) runLenUnconstr
        (by simp) runLenUnconstr_one (fun k _ ↦ runLenUnconstr_succ k) ht hr3
      rcases hdata with ⟨ht4, hPtm3, hnPtm2, hnPtm1, hnPt⟩
      have h3 : unconstrNoProgIter (t - 2 + 3) < 1 := by
        rw [show t - 2 + 3 = t + 1 by omega]; exact not_le.mp hxt
      have hrec := unconstr_run_recover (a := t - 2) (by omega)
        (by rwa [show t - 2 - 1 = t - 3 by omega])
        (not_le.mp hnPtm2)
        (not_le.mp (by rwa [show t - 2 + 1 = t - 1 by omega]))
        (not_le.mp (by rwa [show t - 2 + 2 = t by omega]))
        h3
      rwa [show t - 2 + 4 = t + 2 by omega] at hrec

/-- Consecutive `< 1` runs of `unconstrNoProgIter` never exceed length `4`. -/
theorem runLenUnconstr_le_four {t : ℕ} (ht : 1 ≤ t) : runLenUnconstr t ≤ 4 :=
  (runLenUnconstr_inv ht).1

private theorem sum_unconstr_pos_deriv_ge {T : ℕ} (hT : 1 ≤ T) :
    (2 / 5 : ℝ) * (T : ℝ) ≤
      ∑ t ∈ Finset.Icc 1 T, (if 1 ≤ unconstrNoProgIter t then (4 : ℝ) else -1 / 2) := by
  have hpot := sum_potential_of_runLen_le_four (fun k ↦ 1 ≤ unconstrNoProgIter k) runLenUnconstr
    (by simp) runLenUnconstr_one (fun k _ ↦ runLenUnconstr_succ k)
    (fun _ ht ↦ runLenUnconstr_le_four ht)
    (a := 4) (b := -1 / 2) (c := 2 / 5) (w := 9 / 10) (by norm_num) (by norm_num) (by norm_num)
    (fun t ↦ if 1 ≤ unconstrNoProgIter t then (4 : ℝ) else -1 / 2)
    (fun t _ hP ↦ by rw [ite_eq_left_iff.mpr (fun h ↦ (h hP).elim)])
    (fun t _ hnP ↦ by rw [ite_eq_right_iff.mpr (fun h ↦ (hnP h).elim)]) T hT
  have hr4 : (runLenUnconstr T : ℝ) ≤ 4 := by exact_mod_cast runLenUnconstr_le_four hT
  have hw_nn : 0 ≤ (9 / 10 : ℝ) * (4 - (runLenUnconstr T : ℝ)) := by linarith
  linarith

/-- For every horizon `T ≥ 1`, the cumulative objective `∑_{t=1}^T unconstrNoProgLoss t x`
attains a global minimum over `Set.univ` inside `[-1 / 25, 0]`. -/
theorem exists_isMinOn_sum_unconstrNoProgLoss {T : ℕ} (hT : 1 ≤ T) :
    ∃ x_star ∈ Set.Icc (-1 / 25 : ℝ) 0,
      IsMinOn (fun x : ℝ ↦ ∑ t ∈ Finset.Icc 1 T, unconstrNoProgLoss t x) Set.univ x_star := by
  let F : ℝ → ℝ := fun x ↦ ∑ t ∈ Finset.Icc 1 T, unconstrNoProgLoss t x
  let dF : ℝ → ℝ := fun x ↦ ∑ t ∈ Finset.Icc 1 T, gradient (unconstrNoProgLoss t) x
  have hdF : ∀ x : ℝ, HasDerivAt F (dF x) x := fun x ↦ by
    have hs := HasDerivAt.sum fun t (_ : t ∈ Finset.Icc 1 T) ↦
      (hasDerivAt_unconstrNoProgLoss t x).congr_deriv (gradient_unconstrNoProgLoss t x).symm
    convert hs using 1; ext y; simp [F]
  have hcont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hdF x).continuousAt
  obtain ⟨x_star, hx_mem, hx_min⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (-1 / 25 : ℝ) 0)).exists_isMinOn
      ⟨(0 : ℝ), by norm_num, le_rfl⟩ hcont.continuousOn
  have hmono : MonotoneOn F (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn
      (fun x _ ↦ (hdF x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [(hdF x).deriv]
    have h0 : (0 : ℝ) ≤ x := (interior_subset hx : (0 : ℝ) ≤ x)
    have hterm : ∀ t ∈ Finset.Icc 1 T,
        (if 1 ≤ unconstrNoProgIter t then (4 : ℝ) else -1 / 2) ≤
          gradient (unconstrNoProgLoss t) x := by
      intro t _
      rw [gradient_unconstrNoProgLoss]
      split_ifs
      · exact four_le_gradient_smoothBarrierLoss h0
      · exact le_rfl
    have hTpos : (0 : ℝ) ≤ (2 / 5 : ℝ) * (T : ℝ) := by positivity
    exact hTpos.trans ((sum_unconstr_pos_deriv_ge hT).trans (Finset.sum_le_sum hterm))
  have hanti : AntitoneOn F (Set.Iic (-1 / 25 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Iic (-1 / 25 : ℝ)) hcont.continuousOn
      (fun x _ ↦ (hdF x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [(hdF x).deriv]
    have hle : x ≤ -1 / 25 := (interior_subset hx : x ≤ -1 / 25)
    have hterm : ∀ t ∈ Finset.Icc 1 T, gradient (unconstrNoProgLoss t) x ≤ 0 := by
      intro t _
      rw [gradient_unconstrNoProgLoss]
      split_ifs
      · exact (gradient_smoothBarrierLoss_le_neg_ten hle).trans (by norm_num)
      · norm_num
    exact Finset.sum_nonpos hterm
  refine ⟨x_star, hx_mem, fun x _ ↦ ?_⟩
  rcases le_total x (-1 / 25 : ℝ) with hx_lo | hx_ge_lo
  · exact (hx_min ⟨le_rfl, by norm_num⟩).trans (hanti hx_lo (Set.mem_Iic.mpr le_rfl) hx_lo)
  · rcases le_total (0 : ℝ) x with hx_hi | hx_le_hi
    · exact (hx_min ⟨by norm_num, le_rfl⟩).trans (hmono (Set.mem_Ici.mpr le_rfl) hx_hi hx_hi)
    · exact hx_min ⟨hx_ge_lo, hx_le_hi⟩

private theorem smoothBarrierLoss_sub_ge_of_one_le {x x_star : ℝ}
    (hx : 1 ≤ x) (hxs0 : -1 / 25 ≤ x_star) (hxs1 : x_star ≤ 0) :
    (87 / 25 : ℝ) ≤ smoothBarrierLoss x - smoothBarrierLoss x_star := by
  have h_pos : (4 : ℝ) ≤ smoothBarrierLoss x - smoothBarrierLoss 0 := by
    obtain ⟨c, hc, h_eq⟩ := exists_slope_smoothBarrierLoss (by linarith : (0 : ℝ) < x)
    have hgc : (4 : ℝ) ≤ gradient smoothBarrierLoss c := four_le_gradient_smoothBarrierLoss hc.1.le
    nlinarith
  have h_neg : (-13 / 25 : ℝ) ≤ smoothBarrierLoss 0 - smoothBarrierLoss x_star := by
    rcases eq_or_lt_of_le hxs1 with rfl | hlt
    · norm_num
    · obtain ⟨c, _, h_eq⟩ := exists_slope_smoothBarrierLoss hlt
      have hgc : (-13 : ℝ) ≤ gradient smoothBarrierLoss c := by
        have hn := norm_gradient_smoothBarrierLoss_le c
        rw [Real.norm_eq_abs, abs_le] at hn; exact hn.1
      nlinarith
  linarith

/-- Linear `Ω(T)` cumulative regret lower bound and `D = 3` distance bound for
`(unconstrNoProgLoss, unconstrNoProgIter)` relative to any `x_star ∈ [-1 / 25, 0]`. -/
theorem unconstrNoProg_dist_le_and_regret_ge {T : ℕ} (hT : 1 ≤ T) {x_star : ℝ}
    (hxs : x_star ∈ Set.Icc (-1 / 25 : ℝ) 0) :
    (∀ t ∈ Finset.Icc 1 T, ‖unconstrNoProgIter t - x_star‖ ≤ (3 : ℝ)) ∧
      (7 / 25 : ℝ) * (T : ℝ) ≤ onlineRegret unconstrNoProgLoss unconstrNoProgIter x_star T := by
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have hx := unconstrNoProgIter_mem_Icc (Finset.mem_Icc.mp ht).1
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hx.1, hx.2, hxs.1, hxs.2]
  · have hpot := sum_potential_of_runLen_le_four (fun k ↦ 1 ≤ unconstrNoProgIter k) runLenUnconstr
      (by simp) runLenUnconstr_one (fun k _ ↦ runLenUnconstr_succ k)
      (fun _ ht ↦ runLenUnconstr_le_four ht)
      (a := 87 / 25) (b := -13 / 25) (c := 7 / 25) (w := 4 / 5)
      (by norm_num) (by norm_num) (by norm_num)
      (fun t ↦ unconstrNoProgLoss t (unconstrNoProgIter t) - unconstrNoProgLoss t x_star)
      (fun t _ hP ↦ by
        have heq : ∀ y, unconstrNoProgLoss t y = smoothBarrierLoss y := fun y ↦ by
          rw [unconstrNoProgLoss_def, ite_eq_left_iff.mpr (fun h ↦ (h hP).elim)]
        rw [heq, heq]
        exact smoothBarrierLoss_sub_ge_of_one_le hP hxs.1 hxs.2)
      (fun t ht hnP ↦ by
        have hx := unconstrNoProgIter_mem_Icc ht
        have heq : ∀ y, unconstrNoProgLoss t y = (-1 / 2 : ℝ) * y := fun y ↦ by
          rw [unconstrNoProgLoss_def, ite_eq_right_iff.mpr (fun h ↦ (hnP h).elim)]
        rw [heq, heq]
        have hlt : unconstrNoProgIter t < 1 := not_le.mp hnP
        linarith [hxs.1, hx.1])
      T hT
    have hr4 : (runLenUnconstr T : ℝ) ≤ 4 := by exact_mod_cast runLenUnconstr_le_four hT
    have hw_nn : 0 ≤ (4 / 5 : ℝ) * (4 - (runLenUnconstr T : ℝ)) := by linarith
    rw [onlineRegret_def]
    linarith

/-- **Unconstrained Refutation of Theorem 4 without `h_prog` (`X = Set.univ`, `γ = 1, β = 0`)**:
proves ALL literal Theorem 4 hypotheses on `Set.univ` (`D = 3, G = 13, γ = 1, β = 0, λ = 1 / 2`)
for EVERY horizon `T ≥ 1` with global minimizer `x_star`, yet `R(T) ≥ (7 / 25) T` for every
`T ≥ 1`, and at `T = 1000000`, `R(T)` strictly exceeds both `geoRegretBound 3 13 0 (1 / 2) T` and
`geoRegretBoundSq 3 13 1 0 (1 / 2) T`. -/
theorem refute_theorem4_unconstrained_no_prog :
    (∀ t : ℕ, 1 ≤ t → IsFirstOrderConvex (unconstrNoProgLoss t)) ∧
      (∀ t : ℕ, 1 ≤ t → ∀ x : ℝ, ‖gradient (unconstrNoProgLoss t) x‖ ≤ (13 : ℝ)) ∧
      (∀ t : ℕ, 1 ≤ t → unconstrNoProgIter (t + 1) =
        geoAdaLerParamStep (gammaSchedule 1 t) (unconstrNoProgIter t)
          (dynamicEma (betaSchedule 0 (1 / 2))
            (fun k ↦ gradient (unconstrNoProgLoss k) (unconstrNoProgIter k)) t)) ∧
      (∀ t : ℕ, 1 ≤ t → unconstrNoProgIter (t + 1) =
        geoAdaLerParamStep (gammaSchedule 1 t) (unconstrNoProgIter t)
          (dynamicEma (betaSchedulePow 0 (1 / 2))
            (fun k ↦ gradient (unconstrNoProgLoss k) (unconstrNoProgIter k)) t)) ∧
      (∀ T : ℕ, 1 ≤ T → ∃ x_star : ℝ,
        IsMinOn (fun x : ℝ ↦ ∑ t ∈ Finset.Icc 1 T, unconstrNoProgLoss t x) Set.univ x_star ∧
          (∀ t ∈ Finset.Icc 1 T, ‖unconstrNoProgIter t - x_star‖ ≤ (3 : ℝ)) ∧
          (7 / 25 : ℝ) * (T : ℝ) ≤ onlineRegret unconstrNoProgLoss unconstrNoProgIter x_star T) ∧
      (∃ x_star : ℝ,
        IsMinOn (fun x : ℝ ↦ ∑ t ∈ Finset.Icc 1 1000000, unconstrNoProgLoss t x)
          Set.univ x_star ∧
          (∀ t ∈ Finset.Icc 1 1000000, ‖unconstrNoProgIter t - x_star‖ ≤ (3 : ℝ)) ∧
          geoRegretBound 3 13 0 (1 / 2) 1000000 <
            onlineRegret unconstrNoProgLoss unconstrNoProgIter x_star 1000000 ∧
          geoRegretBoundSq 3 13 1 0 (1 / 2) 1000000 <
            onlineRegret unconstrNoProgLoss unconstrNoProgIter x_star 1000000) := by
  let m1 := dynamicEma (betaSchedule 0 (1 / 2))
    (fun k ↦ gradient (unconstrNoProgLoss k) (unconstrNoProgIter k))
  let m2 := dynamicEma (betaSchedulePow 0 (1 / 2))
    (fun k ↦ gradient (unconstrNoProgLoss k) (unconstrNoProgIter k))
  have hm1 : ∀ t : ℕ, 1 ≤ t → m1 t = gradient (unconstrNoProgLoss t) (unconstrNoProgIter t) :=
    fun t ht ↦ by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; rw [add_comm 1 k]; simp [m1]
  have hm2 : ∀ t : ℕ, 1 ≤ t → m2 t = gradient (unconstrNoProgLoss t) (unconstrNoProgIter t) :=
    fun t ht ↦ by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; rw [add_comm 1 k]; simp [m2]
  have hstep : ∀ t : ℕ, 1 ≤ t → unconstrNoProgIter (t + 1) =
      geoAdaLerParamStep (gammaSchedule 1 t) (unconstrNoProgIter t)
        (gradient (unconstrNoProgLoss t) (unconstrNoProgIter t)) := fun t ht ↦ by
    rw [gradient_unconstrNoProgLoss]; exact unconstrNoProgIter_succ ht
  refine ⟨fun t _ ↦ isFirstOrderConvex_unconstrNoProgLoss t,
    fun t _ x ↦ norm_gradient_unconstrNoProgLoss_le t x,
    fun t ht ↦ ?_, fun t ht ↦ ?_, fun T hT ↦ ?_, ?_⟩
  · change unconstrNoProgIter (t + 1) =
      geoAdaLerParamStep (gammaSchedule 1 t) (unconstrNoProgIter t) (m1 t)
    rw [hm1 t ht]; exact hstep t ht
  · change unconstrNoProgIter (t + 1) =
      geoAdaLerParamStep (gammaSchedule 1 t) (unconstrNoProgIter t) (m2 t)
    rw [hm2 t ht]; exact hstep t ht
  · obtain ⟨x_star, hxs, hmin⟩ := exists_isMinOn_sum_unconstrNoProgLoss hT
    obtain ⟨hdist, hreg⟩ := unconstrNoProg_dist_le_and_regret_ge hT hxs
    exact ⟨x_star, hmin, hdist, hreg⟩
  · obtain ⟨x_star, hxs, hmin⟩ := exists_isMinOn_sum_unconstrNoProgLoss (T := 1000000) (by decide)
    obtain ⟨hdist, hreg⟩ := unconstrNoProg_dist_le_and_regret_ge (T := 1000000) (by decide) hxs
    have hsqrt170 : Real.sqrt ((13 : ℝ) ^ 2 + 1) < 14 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsqrtT : Real.sqrt (1000000 : ℝ) = 1000 := by
      rw [show (1000000 : ℝ) = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hB1 : geoRegretBound 3 13 0 (1 / 2) 1000000 < 280000 := by
      rw [geoRegretBound_def]; push_cast; rw [hsqrtT]; norm_num at *; linarith
    have hB2 : geoRegretBoundSq 3 13 1 0 (1 / 2) 1000000 < 280000 := by
      rw [geoRegretBoundSq_def]; push_cast; rw [hsqrtT]; norm_num at *; linarith
    push_cast at hreg
    exact ⟨x_star, hmin, hdist, hB1.trans_le (by linarith), hB2.trans_le (by linarith)⟩

end UnconstrainedNoProg

end Papers.arxiv_2405_16255
