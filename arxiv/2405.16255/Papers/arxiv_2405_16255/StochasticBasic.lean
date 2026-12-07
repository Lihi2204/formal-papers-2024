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

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2405_16255.Geometry
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Online Optimization Preliminaries, Schedules, and Telescoping Inequalities

This module formalizes the online convex optimization definitions, first-order convexity bridge,
exponential moving average boundedness, momentum decay schedule inequalities, inverse-square-root
integral-test bound, one-step `GeoAdaLer` inner-product identities, and non-increasing stepsize
telescoping lemmas from Section 5.2 and Appendices B and C of Chinedu Eleh, Masuzyo Mwanza, Ekene
Aguegboh, and Hans-Werner van Wyk, *"GeoAdaLer: Geometric Insights into Adaptive Stochastic Gradient
Descent Algorithms"* (`arXiv:2405.16255v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_16255.onlineRegret`: cumulative online learning regret
  `R(T) = ∑_{t=1}^T (f_t(x_t) - f_t(x^*))`.
* `Papers.arxiv_2405_16255.IsFirstOrderConvex`, `IsFirstOrderConvex.sub_le_inner`,
  `IsFirstOrderConvex.convexOn`, `isFirstOrderConvex_of_convexOn_differentiable`,
  `convexOn_univ_iff_isFirstOrderConvex`: first-order gradient characterization of differentiable
  convex functions, proved via `ConvexOn.add_inner_le_of_hasFDerivAt`.
* `Papers.arxiv_2405_16255.onlineRegret_le_sum_inner`: convex regret linearization (Appendix B,
  Lemma 7).
* `Papers.arxiv_2405_16255.dynamicEma`, `norm_emaStep_le`, `norm_dynamicEma_le`,
  `norm_dynamicEma_le_of_le`, `norm_geoAdaLerMomentum_le`, `geom_weighted_norm_sum_le`:
  time-varying EMA boundedness (Appendix B, Lemma 4).
* `Papers.arxiv_2405_16255.betaSchedule`, `betaSchedulePow`, `betaSchedule_div_one_sub_le`,
  `one_div_one_sub_betaSchedule_le`, `sum_betaSchedule_div_one_sub_le`,
  `betaSchedulePow_div_one_sub_le`, `one_div_one_sub_betaSchedulePow_le`,
  `sum_betaSchedulePow_div_one_sub_le`: exponential decay schedule ratio and summation bounds
  (Appendix B, Lemma 5).
* `Papers.arxiv_2405_16255.sum_inv_sqrt_le_two_mul_sqrt_sub_one`,
  `integral_inv_sqrt_one_to_nat`, `sum_inv_sqrt_le_one_add_integral`: inverse-square-root
  integral-test bound (Appendix B, Lemma 6).
* `Papers.arxiv_2405_16255.gammaSchedule`, `norm_sq_geoAdaLerParamStep_sub`,
  `inner_grad_sub_eq_one_step`, `inner_grad_sub_le_one_step_aux`,
  `inner_grad_sub_le_one_step_sq`, `inner_grad_sub_le_one_step_norm`, `sum_mul_sub_succ_le`,
  `sum_inv_gamma_mul_norm_sq_sub_le`: stepsize schedule `γ / √t`, one-step identities, and
  telescoping inequalities (Appendix C).
-/

public section

noncomputable section

open Filter Set Real
open scoped Topology InnerProductSpace BigOperators

namespace Papers.arxiv_2405_16255

variable {E : Type*}

/-! ### Section 5.2 & Appendix B: Online Learning Regret and First-Order Convexity -/

/-- Cumulative online learning regret `R(T) = ∑_{t=1}^T (f_t(x_t) - f_t(x^*))` over a horizon
`T : ℕ` for loss functions `f : ℕ → E → ℝ`, predictions `x : ℕ → E`, and comparator
`x_star : E`. -/
@[expose] def onlineRegret (f : ℕ → E → ℝ) (x : ℕ → E) (x_star : E) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T, (f t (x t) - f t x_star)

theorem onlineRegret_def (f : ℕ → E → ℝ) (x : ℕ → E) (x_star : E) (T : ℕ) :
    onlineRegret f x x_star T = ∑ t ∈ Finset.Icc 1 T, (f t (x t) - f t x_star) :=
  rfl

@[simp, grind =]
theorem onlineRegret_zero (f : ℕ → E → ℝ) (x : ℕ → E) (x_star : E) :
    onlineRegret f x x_star 0 = 0 := by
  simp [onlineRegret]

theorem onlineRegret_succ (f : ℕ → E → ℝ) (x : ℕ → E) (x_star : E) (T : ℕ) :
    onlineRegret f x x_star (T + 1) =
      onlineRegret f x x_star T + (f (T + 1) (x (T + 1)) - f (T + 1) x_star) := by
  rw [onlineRegret, onlineRegret, Finset.sum_Icc_succ_top (Nat.le_add_left 1 T)]

@[simp, grind =]
theorem onlineRegret_one (f : ℕ → E → ℝ) (x : ℕ → E) (x_star : E) :
    onlineRegret f x x_star 1 = f 1 (x 1) - f 1 x_star := by
  rw [onlineRegret_succ, onlineRegret_zero, zero_add]

section FirstOrderConvex

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- First-order gradient characterization of a differentiable convex function `f : E → ℝ`:
`f` is differentiable on `E` and satisfies `f(x) + ⟪∇f(x), y - x⟫ ≤ f(y)` for all `x, y : E`. -/
@[expose] def IsFirstOrderConvex (f : E → ℝ) : Prop :=
  Differentiable ℝ f ∧ ∀ x y : E, f x + ⟪gradient f x, y - x⟫_ℝ ≤ f y

theorem isFirstOrderConvex_def (f : E → ℝ) :
    IsFirstOrderConvex f =
      (Differentiable ℝ f ∧ ∀ x y : E, f x + ⟪gradient f x, y - x⟫_ℝ ≤ f y) :=
  rfl

@[simp, grind =]
theorem isFirstOrderConvex_iff (f : E → ℝ) :
    IsFirstOrderConvex f ↔
      Differentiable ℝ f ∧ ∀ x y : E, f x + ⟪gradient f x, y - x⟫_ℝ ≤ f y :=
  Iff.rfl

theorem IsFirstOrderConvex.differentiable {f : E → ℝ} (hf : IsFirstOrderConvex f) :
    Differentiable ℝ f :=
  hf.1

theorem IsFirstOrderConvex.le_of_inner {f : E → ℝ} (hf : IsFirstOrderConvex f) (x y : E) :
    f x + ⟪gradient f x, y - x⟫_ℝ ≤ f y :=
  hf.2 x y

/-- Rearranged first-order convexity inequality `f(x) - f(y) ≤ ⟪∇f(x), x - y⟫`. -/
theorem IsFirstOrderConvex.sub_le_inner {f : E → ℝ} (hf : IsFirstOrderConvex f) (x y : E) :
    f x - f y ≤ ⟪gradient f x, x - y⟫_ℝ := by
  have h := hf.2 x y
  have hneg : ⟪gradient f x, y - x⟫_ℝ = -⟪gradient f x, x - y⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  linarith

/-- For a differentiable function `f : E → ℝ`, convexity on `Set.univ` is equivalent to
`IsFirstOrderConvex f`, via `ConvexOn.add_inner_le_of_hasFDerivAt`. -/
theorem convexOn_univ_iff_isFirstOrderConvex {f : E → ℝ} (hdiff : Differentiable ℝ f) :
    ConvexOn ℝ Set.univ f ↔ IsFirstOrderConvex f := by
  constructor
  · intro hconv
    refine ⟨hdiff, fun x y ↦ ?_⟩
    exact hconv.add_inner_le_of_hasFDerivAt (hdiff x).hasGradientAt.hasFDerivAt y
  · intro h
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    let z := a • x + b • y
    have hx := mul_le_mul_of_nonneg_left (h.2 z x) ha
    have hy := mul_le_mul_of_nonneg_left (h.2 z y) hb
    have hxy : a • (x - z) + b • (y - z) = 0 := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul, sub_self]
    have hinner : a * ⟪gradient f z, x - z⟫_ℝ + b * ⟪gradient f z, y - z⟫_ℝ = 0 := by
      rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right, hxy, inner_zero_right]
    have hfz : a * f z + b * f z = f z := by rw [← add_mul, hab, one_mul]
    calc
      f z = a * (f z + ⟪gradient f z, x - z⟫_ℝ) + b * (f z + ⟪gradient f z, y - z⟫_ℝ) := by
        linarith
      _ ≤ a • f x + b • f y := add_le_add hx hy

/-- Any function satisfying `IsFirstOrderConvex` is convex on `Set.univ`. -/
theorem IsFirstOrderConvex.convexOn {f : E → ℝ} (hf : IsFirstOrderConvex f) :
    ConvexOn ℝ Set.univ f :=
  (convexOn_univ_iff_isFirstOrderConvex hf.1).mpr hf

/-- Every differentiable function `f : E → ℝ` that is convex on `Set.univ` satisfies the
first-order gradient inequality `IsFirstOrderConvex f`. -/
theorem isFirstOrderConvex_of_convexOn_differentiable {f : E → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hdiff : Differentiable ℝ f) : IsFirstOrderConvex f :=
  (convexOn_univ_iff_isFirstOrderConvex hdiff).mp hconv

/-- **Convex Regret Linearization** (Appendix B, Lemma 7): if each loss `f_t` (`1 ≤ t ≤ T`)
satisfies `IsFirstOrderConvex`, then the cumulative regret is bounded above by
`∑_{t=1}^T ⟪∇f_t(x_t), x_t - x^*⟫`. -/
theorem onlineRegret_le_sum_inner {f : ℕ → E → ℝ} {x : ℕ → E} {x_star : E} {T : ℕ}
    (hconv : ∀ t ∈ Finset.Icc 1 T, IsFirstOrderConvex (f t)) :
    onlineRegret f x x_star T ≤ ∑ t ∈ Finset.Icc 1 T, ⟪gradient (f t) (x t), x t - x_star⟫_ℝ :=
  Finset.sum_le_sum fun t ht ↦ (hconv t ht).sub_le_inner (x t) x_star

end FirstOrderConvex

/-! ### Appendix B, Lemma 4: Time-Varying Exponential Moving Average Bounds -/

section DynamicEMA

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Time-varying exponential moving average `m_t` for `1`-indexed online optimization:
`m_0 = 0` and `m_{t+1} = emaStep (β (t + 1)) m_t (g (t + 1))`. -/
def dynamicEma (β : ℕ → ℝ) (g : ℕ → E) : ℕ → E
  | 0 => 0
  | t + 1 => emaStep (β (t + 1)) (dynamicEma β g t) (g (t + 1))

@[simp, grind =]
theorem dynamicEma_zero (β : ℕ → ℝ) (g : ℕ → E) : dynamicEma β g 0 = 0 := by
  rw [dynamicEma]

@[simp, grind =]
theorem dynamicEma_succ (β : ℕ → ℝ) (g : ℕ → E) (t : ℕ) :
    dynamicEma β g (t + 1) = emaStep (β (t + 1)) (dynamicEma β g t) (g (t + 1)) := by
  rw [dynamicEma]

/-- Recurrence equation for `dynamicEma` at any positive index `t ≥ 1`. -/
theorem dynamicEma_eq_emaStep {β : ℕ → ℝ} {g : ℕ → E} {t : ℕ} (ht : 1 ≤ t) :
    dynamicEma β g t = emaStep (β t) (dynamicEma β g (t - 1)) (g t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [add_comm 1 k, dynamicEma_succ, Nat.add_sub_cancel]

/-- Triangle-inequality norm bound for a single exponential moving average update `emaStep`:
if `β ∈ [0, 1]`, `‖m‖ ≤ G`, and `‖g‖ ≤ G`, then `‖emaStep β m g‖ ≤ G`. -/
theorem norm_emaStep_le {β : ℝ} {m g : E} (G : ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hm : ‖m‖ ≤ G) (hg : ‖g‖ ≤ G) : ‖emaStep β m g‖ ≤ G := by
  have h1 : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  calc
    ‖emaStep β m g‖ ≤ ‖β • m‖ + ‖(1 - β) • g‖ := norm_add_le _ _
    _ = β * ‖m‖ + (1 - β) * ‖g‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ0, Real.norm_of_nonneg h1]
    _ ≤ β * G + (1 - β) * G := by gcongr
    _ = G := by ring

/-- **Time-Varying EMA Boundedness**: if `‖g_t‖ ≤ G` (`G ≥ 0`) and `β_t ∈ [0, 1]` for all `t`,
then `‖dynamicEma β g t‖ ≤ G` for all `t : ℕ`. -/
theorem norm_dynamicEma_le {β : ℕ → ℝ} {g : ℕ → E} {G : ℝ}
    (hG : 0 ≤ G) (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1) (hg : ∀ t, ‖g t‖ ≤ G) (t : ℕ) :
    ‖dynamicEma β g t‖ ≤ G := by
  induction t with
  | zero => simp [hG]
  | succ t ih =>
    rw [dynamicEma_succ]
    exact norm_emaStep_le G (hβ0 (t + 1)) (hβ1 (t + 1)) ih (hg _)

/-- Horizon-scoped EMA norm bound: if `‖g_t‖ ≤ G` (`G ≥ 0`) and `β_t ∈ [0, 1]` for all
`t ∈ Finset.Icc 1 T`, then `‖dynamicEma β g t‖ ≤ G` for every `t ≤ T`. -/
theorem norm_dynamicEma_le_of_le {β : ℕ → ℝ} {g : ℕ → E} {G : ℝ} {T : ℕ}
    (hG : 0 ≤ G) (hβ0 : ∀ t ∈ Finset.Icc 1 T, 0 ≤ β t)
    (hβ1 : ∀ t ∈ Finset.Icc 1 T, β t ≤ 1) (hg : ∀ t ∈ Finset.Icc 1 T, ‖g t‖ ≤ G) :
    ∀ t ≤ T, ‖dynamicEma β g t‖ ≤ G := by
  intro t
  induction t with
  | zero => intro _; simp [hG]
  | succ t ih =>
    intro ht
    have hmem : t + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 t, ht⟩
    rw [dynamicEma_succ]
    exact norm_emaStep_le G (hβ0 (t + 1) hmem) (hβ1 (t + 1) hmem)
      (ih (Nat.le_of_succ_le ht)) (hg (t + 1) hmem)

/-- **Constant-Coefficient EMA Boundedness**: for the `0`-indexed momentum sequence
`geoAdaLerMomentum β g`, if `β ∈ [0, 1]` and `‖g_t‖ ≤ G` for all `t`, then
`‖geoAdaLerMomentum β g t‖ ≤ G` for all `t : ℕ`. -/
theorem norm_geoAdaLerMomentum_le {β : ℝ} {g : ℕ → E} {G : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hg : ∀ t, ‖g t‖ ≤ G) (t : ℕ) :
    ‖geoAdaLerMomentum β g t‖ ≤ G := by
  induction t with
  | zero => rw [geoAdaLerMomentum_zero]; exact hg 0
  | succ t ih =>
    rw [geoAdaLerMomentum_succ]
    exact norm_emaStep_le G hβ0 hβ1 ih (hg (t + 1))

private theorem one_sub_mul_sum_pow_sub (c : ℝ) (t : ℕ) :
    (1 - c) * ∑ i ∈ Finset.Icc 1 t, c ^ (t - i) = 1 - c ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 t), Nat.sub_self, pow_zero]
    have hsum :
        ∑ i ∈ Finset.Icc 1 t, c ^ (t + 1 - i) = c * ∑ i ∈ Finset.Icc 1 t, c ^ (t - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Nat.succ_sub (Finset.mem_Icc.mp hi).2, pow_succ']
    rw [hsum]
    calc
      (1 - c) * (c * ∑ i ∈ Finset.Icc 1 t, c ^ (t - i) + 1) =
          c * ((1 - c) * ∑ i ∈ Finset.Icc 1 t, c ^ (t - i)) + (1 - c) := by ring
      _ = c * (1 - c ^ t) + (1 - c) := by rw [ih]
      _ = 1 - c ^ (t + 1) := by ring

omit [NormedSpace ℝ E] in
/-- Geometric-series bound for weighted gradient norms (Appendix B, Lemma 4): for any
`c ∈ [0, 1]` and `‖g_i‖ ≤ G`, `(1 - c) * ∑_{i=1}^t c^{t - i + 1} ‖g_i‖ ≤ G * (1 - c^t)`. -/
theorem geom_weighted_norm_sum_le {c G : ℝ} {g : ℕ → E}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hg : ∀ i, ‖g i‖ ≤ G) (t : ℕ) :
    (1 - c) * ∑ i ∈ Finset.Icc 1 t, c ^ (t - i + 1) * ‖g i‖ ≤ G * (1 - c ^ t) := by
  have h1c : 0 ≤ 1 - c := sub_nonneg.mpr hc1
  have hterm : ∑ i ∈ Finset.Icc 1 t, c ^ (t - i + 1) * ‖g i‖ ≤
      ∑ i ∈ Finset.Icc 1 t, c ^ (t - i) * G := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [pow_succ]
    calc
      c ^ (t - i) * c * ‖g i‖ ≤ c ^ (t - i) * 1 * G :=
        mul_le_mul (mul_le_mul_of_nonneg_left hc1 (pow_nonneg hc0 _)) (hg i)
          (norm_nonneg _) (mul_nonneg (pow_nonneg hc0 _) zero_le_one)
      _ = c ^ (t - i) * G := by ring
  calc
    (1 - c) * ∑ i ∈ Finset.Icc 1 t, c ^ (t - i + 1) * ‖g i‖ ≤
        (1 - c) * ∑ i ∈ Finset.Icc 1 t, c ^ (t - i) * G :=
      mul_le_mul_of_nonneg_left hterm h1c
    _ = G * ((1 - c) * ∑ i ∈ Finset.Icc 1 t, c ^ (t - i)) := by rw [← Finset.sum_mul]; ring
    _ = G * (1 - c ^ t) := by rw [one_sub_mul_sum_pow_sub]

/-- For `c ≥ 0` and `G ≥ 0`, `G * (1 - c^t) ≤ G`. -/
theorem mul_one_sub_pow_le {c G : ℝ} (hc0 : 0 ≤ c) (hG : 0 ≤ G) (t : ℕ) :
    G * (1 - c ^ t) ≤ G := by
  have hpow : 0 ≤ c ^ t := pow_nonneg hc0 t
  nlinarith

end DynamicEMA

/-! ### Appendix B, Lemma 5: Exponential Decay Schedules and Ratio Summation Bounds -/

/-- The exponential momentum decay schedule `β_t = β λ^{t-1}` from Assumptions 1(6). -/
@[expose] def betaSchedule (β lam : ℝ) (t : ℕ) : ℝ :=
  β * lam ^ (t - 1)

theorem betaSchedule_def (β lam : ℝ) (t : ℕ) : betaSchedule β lam t = β * lam ^ (t - 1) :=
  rfl

@[simp, grind =]
theorem betaSchedule_one (β lam : ℝ) : betaSchedule β lam 1 = β := by
  simp [betaSchedule]

@[simp, grind =]
theorem betaSchedule_zero_left (lam : ℝ) (t : ℕ) : betaSchedule 0 lam t = 0 := by
  simp [betaSchedule]

/-- The shifted exponential momentum decay schedule `β̃_t = β λ^t` from Theorem 4. -/
@[expose] def betaSchedulePow (β lam : ℝ) (t : ℕ) : ℝ :=
  β * lam ^ t

theorem betaSchedulePow_def (β lam : ℝ) (t : ℕ) : betaSchedulePow β lam t = β * lam ^ t :=
  rfl

@[simp, grind =]
theorem betaSchedulePow_zero (β lam : ℝ) : betaSchedulePow β lam 0 = β := by
  simp [betaSchedulePow]

@[simp, grind =]
theorem betaSchedulePow_zero_left (lam : ℝ) (t : ℕ) : betaSchedulePow 0 lam t = 0 := by
  simp [betaSchedulePow]

theorem betaSchedule_nonneg {β lam : ℝ} (hβ0 : 0 ≤ β) (hlam0 : 0 ≤ lam) (t : ℕ) :
    0 ≤ betaSchedule β lam t :=
  mul_nonneg hβ0 (pow_nonneg hlam0 _)

theorem betaSchedule_le_beta {β lam : ℝ} (hβ0 : 0 ≤ β) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (t : ℕ) : betaSchedule β lam t ≤ β :=
  mul_le_of_le_one_right hβ0 (pow_le_one₀ hlam0 hlam1)

theorem betaSchedule_lt_one {β lam : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (t : ℕ) : betaSchedule β lam t < 1 :=
  (betaSchedule_le_beta hβ0 hlam0 hlam1 t).trans_lt hβ1

theorem one_sub_beta_le_one_sub_betaSchedule {β lam : ℝ} (hβ0 : 0 ≤ β)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (t : ℕ) : 1 - β ≤ 1 - betaSchedule β lam t :=
  sub_le_sub_left (betaSchedule_le_beta hβ0 hlam0 hlam1 t) 1

theorem one_sub_betaSchedule_pos {β lam : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (t : ℕ) : 0 < 1 - betaSchedule β lam t :=
  sub_pos.mpr (betaSchedule_lt_one hβ0 hβ1 hlam0 hlam1 t)

/-- **Momentum Schedule Ratio Bound (Part 1)**: for `β ∈ [0, 1)`, `λ ∈ (0, 1)`, and `t ≥ 1`,
`β_t / (1 - β_t) ≤ β / (1 - β)`. -/
theorem betaSchedule_div_one_sub_le {β lam : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1) {t : ℕ} (ht : 1 ≤ t) :
    betaSchedule β lam t / (1 - betaSchedule β lam t) ≤ β / (1 - β) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  exact div_le_div₀ hβ0 (betaSchedule_le_beta hβ0 hlam0.le hlam1.le (1 + k))
    (sub_pos.mpr hβ1) (one_sub_beta_le_one_sub_betaSchedule hβ0 hlam0.le hlam1.le (1 + k))

/-- **Momentum Schedule Reciprocal Bound (Part 2)**: for `β ∈ [0, 1)`, `λ ∈ (0, 1)`, and `t ≥ 1`,
`1 / (1 - β_t) ≤ 1 / (1 - β)`. -/
theorem one_div_one_sub_betaSchedule_le {β lam : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1) {t : ℕ} (ht : 1 ≤ t) :
    1 / (1 - betaSchedule β lam t) ≤ 1 / (1 - β) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  exact one_div_le_one_div_of_le (sub_pos.mpr hβ1)
    (one_sub_beta_le_one_sub_betaSchedule hβ0 hlam0.le hlam1.le (1 + k))

private theorem sum_pow_sub_one_Icc {lam : ℝ} (hlam1 : lam ≠ 1) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, lam ^ (t - 1) = (1 - lam ^ T) / (1 - lam) := by
  have h1lam : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam1.symm
  rw [eq_div_iff h1lam]
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 T), Nat.add_sub_cancel, add_mul, ih]
    ring

/-- **Momentum Schedule Geometric Sum Bound (Part 3)**: for `β ∈ [0, 1)`, `λ ∈ (0, 1)`, and any
horizon `T : ℕ`, `∑_{t=1}^T β_t / (1 - β_t) ≤ β (1 - λ^T) / ((1 - β) (1 - λ))`. -/
theorem sum_betaSchedule_div_one_sub_le {β lam : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, betaSchedule β lam t / (1 - betaSchedule β lam t) ≤
      β * (1 - lam ^ T) / ((1 - β) * (1 - lam)) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  calc
    ∑ t ∈ Finset.Icc 1 T, betaSchedule β lam t / (1 - betaSchedule β lam t) ≤
        ∑ t ∈ Finset.Icc 1 T, betaSchedule β lam t / (1 - β) :=
      Finset.sum_le_sum fun t _ ↦
        div_le_div_of_nonneg_left (betaSchedule_nonneg hβ0 hlam0.le t) h1β
          (one_sub_beta_le_one_sub_betaSchedule hβ0 hlam0.le hlam1.le t)
    _ = (β / (1 - β)) * ∑ t ∈ Finset.Icc 1 T, lam ^ (t - 1) := by
      simp only [betaSchedule, ← Finset.mul_sum, mul_div_right_comm]
    _ = β * (1 - lam ^ T) / ((1 - β) * (1 - lam)) := by
      rw [sum_pow_sub_one_Icc hlam1.ne T, div_mul_div_comm]

theorem betaSchedulePow_nonneg {β lam : ℝ} (hβ0 : 0 ≤ β) (hlam0 : 0 ≤ lam) (t : ℕ) :
    0 ≤ betaSchedulePow β lam t :=
  mul_nonneg hβ0 (pow_nonneg hlam0 _)

theorem betaSchedulePow_le_betaSchedule {β lam : ℝ}
    (hβ0 : 0 ≤ β) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) {t : ℕ} (ht : 1 ≤ t) :
    betaSchedulePow β lam t ≤ betaSchedule β lam t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [betaSchedulePow, betaSchedule, Nat.add_sub_cancel_left, add_comm 1 k, pow_succ]
  calc
    β * (lam ^ k * lam) ≤ β * (lam ^ k * 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlam1 (pow_nonneg hlam0 k)) hβ0
    _ = β * lam ^ k := by ring

theorem betaSchedulePow_le_beta {β lam : ℝ} (hβ0 : 0 ≤ β) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (t : ℕ) : betaSchedulePow β lam t ≤ β :=
  mul_le_of_le_one_right hβ0 (pow_le_one₀ hlam0 hlam1)

/-- Ratio bound for the shifted schedule `β̃_t = β λ^t`:
`β̃_t / (1 - β̃_t) ≤ β / (1 - β)`. -/
theorem betaSchedulePow_div_one_sub_le {β lam : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1) (t : ℕ) :
    betaSchedulePow β lam t / (1 - betaSchedulePow β lam t) ≤ β / (1 - β) := by
  have hle : betaSchedulePow β lam t ≤ β := betaSchedulePow_le_beta hβ0 hlam0.le hlam1.le t
  exact div_le_div₀ hβ0 hle (sub_pos.mpr hβ1) (sub_le_sub_left hle 1)

/-- Reciprocal bound for the shifted schedule `β̃_t = β λ^t`:
`1 / (1 - β̃_t) ≤ 1 / (1 - β)`. -/
theorem one_div_one_sub_betaSchedulePow_le {β lam : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1) (t : ℕ) :
    1 / (1 - betaSchedulePow β lam t) ≤ 1 / (1 - β) :=
  one_div_le_one_div_of_le (sub_pos.mpr hβ1)
    (sub_le_sub_left (betaSchedulePow_le_beta hβ0 hlam0.le hlam1.le t) 1)

/-- Cumulative ratio bound for the shifted schedule `β̃_t = β λ^t`:
`∑_{t=1}^T β̃_t / (1 - β̃_t) ≤ β (1 - λ^T) / ((1 - β) (1 - λ))`. -/
theorem sum_betaSchedulePow_div_one_sub_le {β lam : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, betaSchedulePow β lam t / (1 - betaSchedulePow β lam t) ≤
      β * (1 - lam ^ T) / ((1 - β) * (1 - lam)) := by
  refine (Finset.sum_le_sum fun t ht ↦ ?_).trans
    (sum_betaSchedule_div_one_sub_le hβ0 hβ1 hlam0 hlam1 T)
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have hle := betaSchedulePow_le_betaSchedule hβ0 hlam0.le hlam1.le ht1
  exact div_le_div₀ (betaSchedule_nonneg hβ0 hlam0.le t) hle
    (one_sub_betaSchedule_pos hβ0 hβ1 hlam0.le hlam1.le t) (sub_le_sub_left hle 1)

/-! ### Appendix B, Lemma 6: Inverse-Square-Root Sum and Integral Test -/

private theorem inv_sqrt_add_one_le_two_mul_sub {x : ℝ} (hx : 0 ≤ x) :
    1 / Real.sqrt (x + 1) ≤ 2 * (Real.sqrt (x + 1) - Real.sqrt x) := by
  have hx1 : 0 < x + 1 := by linarith
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hx1)]
  have hsq1 : Real.sqrt (x + 1) * Real.sqrt (x + 1) = x + 1 := Real.mul_self_sqrt hx1.le
  have hsq0 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx
  have h_ident : 2 * (Real.sqrt (x + 1) - Real.sqrt x) * Real.sqrt (x + 1) - 1 =
      (Real.sqrt (x + 1) - Real.sqrt x) ^ 2 := by
    calc
      2 * (Real.sqrt (x + 1) - Real.sqrt x) * Real.sqrt (x + 1) - 1 =
          2 * (Real.sqrt (x + 1) * Real.sqrt (x + 1)) -
            2 * Real.sqrt (x + 1) * Real.sqrt x - 1 := by ring
      _ = (x + 1) - 2 * Real.sqrt (x + 1) * Real.sqrt x + x := by rw [hsq1]; ring
      _ = Real.sqrt (x + 1) * Real.sqrt (x + 1) -
            2 * Real.sqrt (x + 1) * Real.sqrt x + Real.sqrt x * Real.sqrt x := by rw [hsq1, hsq0]
      _ = (Real.sqrt (x + 1) - Real.sqrt x) ^ 2 := by ring
  linarith [sq_nonneg (Real.sqrt (x + 1) - Real.sqrt x)]

/-- Explicit upper bound on the harmonic-root sum: for all `T ≥ 1`,
`∑_{t=1}^T 1 / √t ≤ 2 √T - 1`. -/
theorem sum_inv_sqrt_le_two_mul_sqrt_sub_one {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, (1 / Real.sqrt (t : ℝ)) ≤ 2 * Real.sqrt (T : ℝ) - 1 := by
  induction T, hT using Nat.le_induction with
  | base => simp; norm_num
  | succ k _ ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), Nat.cast_add, Nat.cast_one]
    linarith [inv_sqrt_add_one_le_two_mul_sub (Nat.cast_nonneg k)]

/-- Fundamental Theorem of Calculus evaluation of `∫_1^T (1 / √t) dt = 2 √T - 2` for `T ≥ 1`. -/
theorem integral_inv_sqrt_one_to_nat {T : ℕ} (hT : 1 ≤ T) :
    (∫ t in (1 : ℝ)..(T : ℝ), (1 / Real.sqrt t)) = 2 * Real.sqrt (T : ℝ) - 2 := by
  have hab : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hcont : ContinuousOn (fun t : ℝ ↦ 2 * Real.sqrt t) (Set.Icc 1 (T : ℝ)) :=
    (continuous_const.mul Real.continuous_sqrt).continuousOn
  have hderiv : ∀ t ∈ Set.Ioo (1 : ℝ) (T : ℝ),
      HasDerivAt (fun x : ℝ ↦ 2 * Real.sqrt x) (1 / Real.sqrt t) t := fun t ht ↦ by
    have hd := (Real.hasDerivAt_sqrt (zero_lt_one.trans ht.1).ne').const_mul 2
    have h_eq : 2 * (1 / (2 * Real.sqrt t)) = 1 / Real.sqrt t := by ring
    rwa [h_eq] at hd
  have hint :
      IntervalIntegrable (fun t : ℝ ↦ 1 / Real.sqrt t) MeasureTheory.volume 1 (T : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact continuousOn_const.div Real.continuous_sqrt.continuousOn fun t ht ↦
      (Real.sqrt_pos.mpr (zero_lt_one.trans_le ht.1)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint,
    Real.sqrt_one, mul_one]

/-- **Integral-Test Bound for the Inverse-Square-Root Sum** (Appendix B, Lemma 6): for all
`T ≥ 1`, `∑_{t=1}^T 1 / √t ≤ 1 + ∫_1^T (1 / √t) dt`. -/
theorem sum_inv_sqrt_le_one_add_integral {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, (1 / Real.sqrt (t : ℝ)) ≤
      1 + ∫ t in (1 : ℝ)..(T : ℝ), (1 / Real.sqrt t) := by
  rw [integral_inv_sqrt_one_to_nat hT]
  linarith [sum_inv_sqrt_le_two_mul_sqrt_sub_one hT]

/-! ### Appendix C: Stepsize Schedule, One-Step Identities, and Telescoping -/

/-- The inverse-square-root stepsize schedule `γ_t = γ / √t`. -/
@[expose] def gammaSchedule (γ : ℝ) (t : ℕ) : ℝ :=
  γ / Real.sqrt (t : ℝ)

theorem gammaSchedule_def (γ : ℝ) (t : ℕ) : gammaSchedule γ t = γ / Real.sqrt (t : ℝ) :=
  rfl

@[simp, grind =]
theorem gammaSchedule_one (γ : ℝ) : gammaSchedule γ 1 = γ := by
  simp [gammaSchedule]

theorem gammaSchedule_pos {γ : ℝ} (hγ : 0 < γ) {t : ℕ} (ht : 1 ≤ t) :
    0 < gammaSchedule γ t := by
  rw [gammaSchedule]
  have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp ht)
  positivity

theorem gammaSchedule_anti {γ : ℝ} (hγ : 0 ≤ γ) {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) :
    gammaSchedule γ t ≤ gammaSchedule γ s := by
  rw [gammaSchedule, gammaSchedule]
  have hs_pos : 0 < (s : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hs)
  exact div_le_div_of_nonneg_left hγ (Real.sqrt_pos.mpr hs_pos)
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr hst))

section OneStepAnalysis

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Norm-squared expansion of one `GeoAdaLer` parameter update step relative to a comparator
`x_star : E`. -/
theorem norm_sq_geoAdaLerParamStep_sub (γ_t : ℝ) (x_t x_star m_t : E) :
    ‖geoAdaLerParamStep γ_t x_t m_t - x_star‖ ^ 2 =
      ‖x_t - x_star‖ ^ 2 -
        (2 * γ_t / Real.sqrt (‖m_t‖ ^ 2 + 1)) * ⟪m_t, x_t - x_star⟫_ℝ +
        γ_t ^ 2 * (‖m_t‖ ^ 2 / (‖m_t‖ ^ 2 + 1)) := by
  let c : ℝ := γ_t / Real.sqrt (‖m_t‖ ^ 2 + 1)
  have hsub : geoAdaLerParamStep γ_t x_t m_t - x_star = (x_t - x_star) - c • m_t := by
    rw [geoAdaLerParamStep_def]; abel
  have hsq : Real.sqrt (‖m_t‖ ^ 2 + 1) ^ 2 = ‖m_t‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
  rw [hsub, norm_sub_sq_real, inner_smul_right, real_inner_comm (x_t - x_star) m_t,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  dsimp [c]
  rw [div_pow, hsq]
  ring

/-- **One-Step GeoAdaLer Inner-Product Identity**: decomposes `⟪g_t, x_t - x^*⟫` into the scaled
squared-distance change, historical momentum cross-term, and squared-step norm term. -/
theorem inner_grad_sub_eq_one_step {γ_t β_t : ℝ} (hγ : γ_t ≠ 0) (hβ : β_t ≠ 1)
    (x_t x_star m_prev g_t : E) :
    let m_t := emaStep β_t m_prev g_t
    let x_next := geoAdaLerParamStep γ_t x_t m_t
    ⟪g_t, x_t - x_star⟫_ℝ =
      (Real.sqrt (‖m_t‖ ^ 2 + 1) / (2 * γ_t * (1 - β_t))) *
          (‖x_t - x_star‖ ^ 2 - ‖x_next - x_star‖ ^ 2) -
        (β_t / (1 - β_t)) * ⟪m_prev, x_t - x_star⟫_ℝ +
        (γ_t / (2 * (1 - β_t))) * (‖m_t‖ ^ 2 / Real.sqrt (‖m_t‖ ^ 2 + 1)) := by
  dsimp only
  set m_t := emaStep β_t m_prev g_t
  set S := Real.sqrt (‖m_t‖ ^ 2 + 1)
  have hS_ne : S ≠ 0 := (by positivity : 0 < S).ne'
  have hS_sq : S ^ 2 = ‖m_t‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have h1β : 1 - β_t ≠ 0 := sub_ne_zero.mpr hβ.symm
  have h_inner :
      ⟪m_t, x_t - x_star⟫_ℝ =
        β_t * ⟪m_prev, x_t - x_star⟫_ℝ + (1 - β_t) * ⟪g_t, x_t - x_star⟫_ℝ := by
    simp [m_t, emaStep_def, inner_add_left, inner_smul_left]
  have h_norm := norm_sq_geoAdaLerParamStep_sub γ_t x_t x_star m_t
  change ‖geoAdaLerParamStep γ_t x_t m_t - x_star‖ ^ 2 =
    ‖x_t - x_star‖ ^ 2 - (2 * γ_t / S) * ⟪m_t, x_t - x_star⟫_ℝ +
      γ_t ^ 2 * (‖m_t‖ ^ 2 / (‖m_t‖ ^ 2 + 1)) at h_norm
  rw [← hS_sq, h_inner] at h_norm
  have h_zero := sub_eq_zero.mpr h_norm
  have h_key :
      ⟪g_t, x_t - x_star⟫_ℝ -
        ((S / (2 * γ_t * (1 - β_t))) *
            (‖x_t - x_star‖ ^ 2 - ‖geoAdaLerParamStep γ_t x_t m_t - x_star‖ ^ 2) -
          (β_t / (1 - β_t)) * ⟪m_prev, x_t - x_star⟫_ℝ +
          (γ_t / (2 * (1 - β_t))) * (‖m_t‖ ^ 2 / S)) =
      (S / (2 * γ_t * (1 - β_t))) *
        (‖geoAdaLerParamStep γ_t x_t m_t - x_star‖ ^ 2 -
          (‖x_t - x_star‖ ^ 2 -
            (2 * γ_t / S) *
              (β_t * ⟪m_prev, x_t - x_star⟫_ℝ + (1 - β_t) * ⟪g_t, x_t - x_star⟫_ℝ) +
            γ_t ^ 2 * (‖m_t‖ ^ 2 / S ^ 2))) := by
    field_simp [hγ, h1β, hS_ne]; ring
  rw [h_zero, mul_zero] at h_key
  exact sub_eq_zero.mp h_key

/-- Parametric Cauchy–Schwarz one-step inner-product bound for any third-term upper bound
`‖m_t‖² / √(‖m_t‖² + 1) ≤ C`. -/
theorem inner_grad_sub_le_one_step_aux {γ_t β_t : ℝ} (C : ℝ)
    (hγ : 0 < γ_t) (hβ0 : 0 ≤ β_t) (hβ1 : β_t < 1) (x_t x_star m_prev g_t : E)
    (hC : ‖emaStep β_t m_prev g_t‖ ^ 2 / Real.sqrt (‖emaStep β_t m_prev g_t‖ ^ 2 + 1) ≤ C) :
    ⟪g_t, x_t - x_star⟫_ℝ ≤
      (Real.sqrt (‖emaStep β_t m_prev g_t‖ ^ 2 + 1) / (2 * γ_t * (1 - β_t))) *
          (‖x_t - x_star‖ ^ 2 -
            ‖geoAdaLerParamStep γ_t x_t (emaStep β_t m_prev g_t) - x_star‖ ^ 2) +
        (β_t / (1 - β_t)) * (‖m_prev‖ * ‖x_t - x_star‖) + (γ_t / (2 * (1 - β_t))) * C := by
  have h1β : 0 < 1 - β_t := sub_pos.mpr hβ1
  have h_eq := inner_grad_sub_eq_one_step hγ.ne' hβ1.ne x_t x_star m_prev g_t
  dsimp only at h_eq
  have h_cs : -⟪m_prev, x_t - x_star⟫_ℝ ≤ ‖m_prev‖ * ‖x_t - x_star‖ := by
    rw [← inner_neg_right, neg_sub, norm_sub_rev x_t x_star]
    exact real_inner_le_norm m_prev (x_star - x_t)
  have h_cs_mul : -(β_t / (1 - β_t)) * ⟪m_prev, x_t - x_star⟫_ℝ ≤
      (β_t / (1 - β_t)) * (‖m_prev‖ * ‖x_t - x_star‖) := by
    have hcoeff : 0 ≤ β_t / (1 - β_t) := div_nonneg hβ0 h1β.le
    nlinarith
  have h_mul := mul_le_mul_of_nonneg_left hC (by positivity : 0 ≤ γ_t / (2 * (1 - β_t)))
  linarith

/-- **One-Step Cauchy–Schwarz Bound (Squared-Momentum Form)**: bounds `⟪g_t, x_t - x^*⟫` with
third term `(γ_t / (2 (1 - β_t))) ‖m_t‖²`. -/
theorem inner_grad_sub_le_one_step_sq {γ_t β_t : ℝ}
    (hγ : 0 < γ_t) (hβ0 : 0 ≤ β_t) (hβ1 : β_t < 1) (x_t x_star m_prev g_t : E) :
    let m_t := emaStep β_t m_prev g_t
    let x_next := geoAdaLerParamStep γ_t x_t m_t
    ⟪g_t, x_t - x_star⟫_ℝ ≤
      (Real.sqrt (‖m_t‖ ^ 2 + 1) / (2 * γ_t * (1 - β_t))) *
          (‖x_t - x_star‖ ^ 2 - ‖x_next - x_star‖ ^ 2) +
        (β_t / (1 - β_t)) * (‖m_prev‖ * ‖x_t - x_star‖) +
        (γ_t / (2 * (1 - β_t))) * ‖m_t‖ ^ 2 :=
  inner_grad_sub_le_one_step_aux _ hγ hβ0 hβ1 x_t x_star m_prev g_t
    (div_le_self (sq_nonneg _)
      (Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖emaStep β_t m_prev g_t‖])))

/-- **One-Step Cauchy–Schwarz Bound (Linear-Momentum Form)**: uses
`‖m_t‖² / √(‖m_t‖² + 1) ≤ ‖m_t‖` to obtain a linear `‖m_t‖` third term. -/
theorem inner_grad_sub_le_one_step_norm {γ_t β_t : ℝ}
    (hγ : 0 < γ_t) (hβ0 : 0 ≤ β_t) (hβ1 : β_t < 1) (x_t x_star m_prev g_t : E) :
    let m_t := emaStep β_t m_prev g_t
    let x_next := geoAdaLerParamStep γ_t x_t m_t
    ⟪g_t, x_t - x_star⟫_ℝ ≤
      (Real.sqrt (‖m_t‖ ^ 2 + 1) / (2 * γ_t * (1 - β_t))) *
          (‖x_t - x_star‖ ^ 2 - ‖x_next - x_star‖ ^ 2) +
        (β_t / (1 - β_t)) * (‖m_prev‖ * ‖x_t - x_star‖) + (γ_t / (2 * (1 - β_t))) * ‖m_t‖ := by
  refine inner_grad_sub_le_one_step_aux _ hγ hβ0 hβ1 x_t x_star m_prev g_t ?_
  set m_t := emaStep β_t m_prev g_t
  calc
    ‖m_t‖ ^ 2 / Real.sqrt (‖m_t‖ ^ 2 + 1) = ‖m_t‖ * geoAnnealingFactor m_t := by
      rw [geoAnnealingFactor_def, sq, mul_div_assoc]
    _ ≤ ‖m_t‖ * 1 := mul_le_mul_of_nonneg_left (geoAnnealingFactor_le_one m_t) (norm_nonneg m_t)
    _ = ‖m_t‖ := mul_one _

end OneStepAnalysis

section Telescoping

private theorem sum_mul_sub_succ_le_sub {a d : ℕ → ℝ} {M : ℝ} {T : ℕ} (hT : 1 ≤ T)
    (ha_nonneg : ∀ t ∈ Finset.Icc 1 T, 0 ≤ a t) (ha_mono : ∀ t ∈ Finset.Icc 2 T, a (t - 1) ≤ a t)
    (hd_le : ∀ t ∈ Finset.Icc 1 T, d t ≤ M) :
    ∑ t ∈ Finset.Icc 1 T, a t * (d t - d (t + 1)) ≤ a T * M - a T * d (T + 1) := by
  induction T, hT using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have ha1 := ha_nonneg 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
    have hd1 := hd_le 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
    nlinarith
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k)]
    have h_ih := ih
      (fun t ht ↦ ha_nonneg t (Finset.Icc_subset_Icc_right (Nat.le_succ k) ht))
      (fun t ht ↦ ha_mono t (Finset.Icc_subset_Icc_right (Nat.le_succ k) ht))
      (fun t ht ↦ hd_le t (Finset.Icc_subset_Icc_right (Nat.le_succ k) ht))
    have h_ak : a k ≤ a (k + 1) := by
      simpa using ha_mono (k + 1) (Finset.mem_Icc.mpr ⟨Nat.add_le_add_right hk 1, le_rfl⟩)
    have h_dk := hd_le (k + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 k, le_rfl⟩)
    linarith [mul_le_mul_of_nonneg_left h_dk (sub_nonneg.mpr h_ak)]

/-- General scalar telescoping inequality for a nonnegative non-decreasing weight sequence `a_t`
and bounded nonnegative sequence `0 ≤ d_t ≤ M`:
`∑_{t=1}^T a_t (d_t - d_{t+1}) ≤ a_T M`. -/
theorem sum_mul_sub_succ_le {a d : ℕ → ℝ} {M : ℝ} {T : ℕ} (hT : 1 ≤ T)
    (ha_nonneg : ∀ t ∈ Finset.Icc 1 T, 0 ≤ a t) (ha_mono : ∀ t ∈ Finset.Icc 2 T, a (t - 1) ≤ a t)
    (hd_nonneg : 0 ≤ d (T + 1)) (hd_le : ∀ t ∈ Finset.Icc 1 T, d t ≤ M) :
    ∑ t ∈ Finset.Icc 1 T, a t * (d t - d (t + 1)) ≤ a T * M := by
  have hsub := sum_mul_sub_succ_le_sub hT ha_nonneg ha_mono hd_le
  linarith [mul_nonneg (ha_nonneg T (Finset.mem_Icc.mpr ⟨hT, le_rfl⟩)) hd_nonneg]

/-- **Non-Increasing Stepsize Telescoping Lemma**: for any positive non-increasing stepsize
sequence `γ_t` and `‖x_t - x^*‖ ≤ D` (`1 ≤ t ≤ T`),
`∑_{t=1}^T (1 / γ_t) (‖x_t - x^*‖² - ‖x_{t+1} - x^*‖²) ≤ D² / γ_T`. -/
theorem sum_inv_gamma_mul_norm_sq_sub_le [NormedAddCommGroup E]
    {γ : ℕ → ℝ} {x : ℕ → E} {x_star : E} {D : ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hγ_pos : ∀ t ∈ Finset.Icc 1 T, 0 < γ t) (hγ_anti : ∀ t ∈ Finset.Icc 2 T, γ t ≤ γ (t - 1))
    (hx : ∀ t ∈ Finset.Icc 1 T, ‖x t - x_star‖ ≤ D) :
    ∑ t ∈ Finset.Icc 1 T, (1 / γ t) * (‖x t - x_star‖ ^ 2 - ‖x (t + 1) - x_star‖ ^ 2) ≤
      D ^ 2 / γ T := by
  have h := sum_mul_sub_succ_le (a := fun t ↦ 1 / γ t) (d := fun t ↦ ‖x t - x_star‖ ^ 2)
    (M := D ^ 2) hT (fun t ht ↦ one_div_nonneg.mpr (hγ_pos t ht).le)
    (fun t ht ↦ by
      have ht2 := Finset.mem_Icc.mp ht
      exact one_div_le_one_div_of_le (hγ_pos t (Finset.mem_Icc.mpr ⟨by omega, ht2.2⟩))
        (hγ_anti t ht))
    (sq_nonneg _) (fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _) (hx t ht) 2)
  rwa [one_div_mul_eq_div] at h

end Telescoping

end Papers.arxiv_2405_16255
