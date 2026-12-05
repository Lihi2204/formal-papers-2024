module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashok Vardhan Makkuva, Marco Bondaschi,
   Chanakya Ekbote, Adway Girish, Alliot Nagle, Hyeji Kim, Michael Gastpar, "Local to Global:
   Learning Dynamics and Effect of Initialization for Transformers", arXiv:2406.03072 (v1),
   https://arxiv.org/abs/2406.03072v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2406_03072.LinearAttentionLoss

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Linear-Attention 4D Critical-Point Landscape and Hessian

This module formalizes under standard Lean axioms the complete classification of 4D critical
points, global minima, bad local minima, non-existence of local maxima, strict saddle points,
stationary points, strict loss-value ordering, and the `(b, e, w, a)` 4×4 Hessian at
`(log(p/q), 0, w, a)` for the linear-attention population loss.

## Main declarations

- `Papers.arxiv_2406_03072.attnGammaGlobalSet`, `attnGammaLocalMinSet`,
  `attnGammaSaddleSet`, `attnGammaStationSet`, `isMinOn_linearAttnLoss4D_iff`,
  `not_isLocalMax_linearAttnLoss4D`, `isLocalMin_of_mem_attnGammaLocalMinSet`,
  `hasGradientAt_of_mem_attnGammaStationSet`, `saddle_of_mem_attnGammaSaddleSet`,
  `setOf_hasGradientAt_linearAttnLoss4D`, `linearAttnLoss4D_strict_ordering`: 4D critical-point
  classification and strict loss-value ordering.
- `Papers.arxiv_2406_03072.linearAttnLoss4DReordered`,
  `hasFDerivAt_gradient_linearAttnLoss4DReordered`,
  `hessianMatrix_linearAttnLoss4DReordered`: `(b, e, w, a)` 4×4 Hessian at
  `e = 0, b = log(p / q)` for all `w, a : ℝ`.

## Source correspondence

- `arXiv:2406.03072v1`, `gf_analysis_linear_attn.tex`.
- `arXiv:2406.03072v1`, `optimality_conditions_linear_attn.tex`.

## Formalization Notes

- In `gf_analysis_linear_attn.tex` (`\label{thm:all_character_lin_attn}`, `arXiv:2406.03072v1`),
  the 4D loss-ordering display includes a spurious `L(θ_max)` term (4D has no local maxima,
  `not_isLocalMax_linearAttnLoss4D`) and omits `Γ_station` (whose loss equals
  `marginalEntropy p q`, `linearAttnLoss4D_eq_marginalEntropy_of_mem_attnGammaStationSet`).
-/

@[expose] public section

namespace Papers.arxiv_2406_03072

open Filter Set
open scoped InnerProductSpace RealInnerProductSpace Topology Matrix

/-! ### Private derivative, convexity, and perturbation helpers -/

private lemma norm_le_sum_abs {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ≤ ∑ i : Fin n, |x i| := by
  rw [PiLp.norm_eq_of_L2]
  exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, by
    simpa [Real.norm_eq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun i : Fin n ↦ |x i|) (fun _ _ ↦ abs_nonneg _)⟩

private lemma not_isLocalMin_of_ball_lt {E : Type*} [PseudoMetricSpace E] {f : E → ℝ} {x : E}
    (h : ∀ r > 0, ∃ y ∈ Metric.ball x r, f y < f x) : ¬ IsLocalMin f x := fun hmin ↦ by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hmin
  obtain ⟨y, hyb, hylt⟩ := h r hr; exact not_lt_of_ge (hball y hyb) hylt

private lemma hasDerivAt_mul_abs' (w : ℝ) : HasDerivAt (fun t : ℝ ↦ t * |t|) (2 * |w|) w := by
  rcases lt_trichotomy w 0 with hlt | rfl | hgt
  · have hev : (fun t : ℝ ↦ t * |t|) =ᶠ[𝓝 w] fun t : ℝ ↦ -(t ^ 2) := by
      filter_upwards [eventually_lt_nhds hlt] with t ht; rw [abs_of_neg ht]; ring
    exact ((hasDerivAt_pow 2 w).neg.congr_of_eventuallyEq hev).congr_deriv (by
      rw [abs_of_neg hlt]; ring)
  · rw [abs_zero, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, zero_mul, mul_zero, sub_zero, smul_eq_mul]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    simp only [Real.norm_eq_abs, abs_mul, abs_abs]
    exact mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
  · have hev : (fun t : ℝ ↦ t * |t|) =ᶠ[𝓝 w] fun t : ℝ ↦ t ^ 2 := by
      filter_upwards [eventually_gt_nhds hgt] with t ht; rw [abs_of_pos ht, sq]
    exact ((hasDerivAt_pow 2 w).congr_of_eventuallyEq hev).congr_deriv (by
      rw [abs_of_pos hgt]; ring)

private lemma strictMono_one_add_two_mul_abs : StrictMono (fun w : ℝ ↦ 1 + 2 * w * |w|) := by
  intro a b hab
  have hmul : a * |a| < b * |b| := by
    rcases le_or_gt a 0 with ha | ha <;> rcases le_or_gt b 0 with hb | hb
    · rw [abs_of_nonpos ha, abs_of_nonpos hb]; nlinarith
    · rw [abs_of_nonpos ha, abs_of_pos hb]; nlinarith [sq_nonneg a, sq_nonneg b]
    · exact absurd (ha.trans hab) (not_lt.mpr hb)
    · rw [abs_of_pos ha, abs_of_pos hb]; nlinarith
  linarith

private lemma one_add_two_mul_abs_eq_zero_iff (w : ℝ) :
    1 + 2 * w * |w| = 0 ↔ w = -1 / Real.sqrt 2 := by
  constructor
  · intro hw
    have hw_neg : w < 0 := by
      by_contra hle; rw [abs_of_nonneg (not_lt.mp hle)] at hw; nlinarith [sq_nonneg w]
    rw [abs_of_neg hw_neg] at hw
    have h := congrArg Real.sqrt (show w ^ 2 = 1 / 2 by linarith)
    rw [Real.sqrt_sq_eq_abs, abs_of_neg hw_neg, Real.sqrt_div (by norm_num), Real.sqrt_one] at h
    rw [← neg_neg w, h]; ring
  · rintro rfl
    rw [abs_div, abs_neg, abs_one, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); field_simp; linarith

private lemma deriv_phi_comp_nonneg {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {E : ℝ} (hsign : 0 ≤ (p + q - 1) * E) :
    phi p q 0 ≤ phi p q E := by
  have hd : HasDerivAt (phi p q) (deriv (phi p q) 0) 0 := by
    rw [deriv_phi hp hq 0]; exact hasDerivAt_phi hp hq 0
  have hpi : 0 < piZero p q * piOne p q := mul_pos (piZero_pos hp hq) (piOne_pos hp hq)
  rcases lt_trichotomy E 0 with hlt | rfl | hgt
  · have hs := (strictConvexOn_phi hp hq).slope_lt_of_hasDerivAt (Set.mem_univ E)
      (Set.mem_univ 0) hlt hd
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hlt), deriv_phi_zero hp hq] at hs
    have hpq : p + q - 1 ≤ 0 := by nlinarith
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hpi.le hpq]
  · exact le_rfl
  · have hs := (strictConvexOn_phi hp hq).lt_slope_of_hasDerivAt (Set.mem_univ 0)
      (Set.mem_univ E) hgt hd
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hgt), deriv_phi_zero hp hq] at hs
    have hpq : 0 ≤ p + q - 1 := by nlinarith
    nlinarith [mul_nonneg hpi.le hpq]

private lemma eStar_neg_iff {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) : eStar p q < 0 ↔ 1 < p + q := by
  have hnum : 0 < (1 - p) * (1 - q) := mul_pos (sub_pos.mpr hp.2) (sub_pos.mpr hq.2)
  have hden : 0 < p * q := mul_pos hp.1 hq.1
  rw [eStar_def, Real.log_neg_iff (div_pos hnum hden), div_lt_one hden]
  constructor <;> intro h <;> nlinarith

private lemma eStar_pos_iff {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) : 0 < eStar p q ↔ p + q < 1 := by
  have hnum : 0 < (1 - p) * (1 - q) := mul_pos (sub_pos.mpr hp.2) (sub_pos.mpr hq.2)
  have hden : 0 < p * q := mul_pos hp.1 hq.1
  rw [eStar_def, Real.log_pos_iff (div_pos hnum hden).le, one_lt_div hden]
  constructor <;> intro h <;> nlinarith

private lemma eStar_ne_zero {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q ≠ 1) : eStar p q ≠ 0 := by
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · exact ((eStar_pos_iff hp hq).mpr hlt).ne'
  · exact ((eStar_neg_iff hp hq).mpr hgt).ne

private lemma sigmoid_log_div_pos' {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sigmoid (Real.log (a / b)) = a / (a + b) := by
  rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log (div_pos ha hb)]; field_simp

private lemma hasFDerivAt_cont_mul_zero' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E}
    (hg : ContinuousAt g x) (hf : HasFDerivAt f f' x) (hf0 : f x = 0) :
    HasFDerivAt (fun y ↦ g y * f y) (g x • f') x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hf' := hf
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hf'
  simp only [hf0, sub_zero] at hf'
  have ht0 : Tendsto (fun h : E ↦ x + h) (𝓝 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (tendsto_id : Tendsto id (𝓝 (0 : E)) (𝓝 0))
  have hgo : (fun h ↦ g (x + h) - g x) =o[𝓝 0] (fun _ : E ↦ (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_one_iff]; simpa using (hg.tendsto.comp ht0).sub_const (g x)
  have hfO : (fun h ↦ f (x + h)) =O[𝓝 0] (fun h ↦ ‖h‖) := by
    have hsub := hf.isBigO_sub.comp_tendsto ht0
    simp only [Function.comp_def, hf0, sub_zero, add_sub_cancel_left] at hsub
    exact hsub.norm_right
  have h1 : (fun h ↦ (g (x + h) - g x) * f (x + h)) =o[𝓝 0] (fun h ↦ h) := by
    have hmul := hgo.mul_isBigO hfO; simp only [one_mul] at hmul
    rwa [← Asymptotics.isLittleO_norm_right]
  have heq : (fun h ↦ g (x + h) * f (x + h) - g x * f x - (g x • f') h) =
      fun h ↦ (g (x + h) - g x) * f (x + h) + g x * (f (x + h) - f' h) := by
    ext h; simp only [hf0, mul_zero, sub_zero, smul_apply, smul_eq_mul]; ring
  rw [heq]; exact h1.add (hf'.const_mul_left (g x))

private lemma hasFDerivAt_E_sq_zero' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a e : E → ℝ} {e' : E →L[ℝ] ℝ} {x : E} (ha : ContinuousAt a x)
    (he : HasFDerivAt e e' x) (he0 : e x = 0) :
    HasFDerivAt (fun y ↦ a y * e y ^ 2) (0 : E →L[ℝ] ℝ) x := by
  have h := hasFDerivAt_cont_mul_zero' (g := fun y ↦ a y * e y) (ha.mul he.continuousAt) he he0
  have h0 : (a x * e x) • e' = 0 := by simp [he0]
  rw [h0] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by dsimp only; ring)

private lemma isBigO_one_of_cont {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {γ : EuclideanSpace ℝ (Fin n)} (hf : ContinuousAt f γ) :
    (fun δ ↦ f (γ + δ)) =O[𝓝 0] fun _ ↦ (1 : ℝ) := by
  have ht0 : Tendsto (fun δ : EuclideanSpace ℝ (Fin n) ↦ γ + δ) (𝓝 0) (𝓝 γ) := by
    simpa using (tendsto_const_nhds (x := γ)).add
      (tendsto_id : Tendsto id (𝓝 (0 : EuclideanSpace ℝ (Fin n))) (𝓝 0))
  refine Asymptotics.isBigO_iff.mpr ⟨|f γ| + 1, ?_⟩
  refine (ht0.eventually (hf.abs.eventually (gt_mem_nhds (lt_add_one _)))).mono fun _ h ↦ ?_
  simpa [Real.norm_eq_abs] using h.le

private lemma isBigO_of_diff_zero {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {γ : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f γ) (hf0 : f γ = 0) :
    (fun δ ↦ f (γ + δ)) =O[𝓝 0] fun δ ↦ ‖δ‖ := by
  have ht0 : Tendsto (fun δ : EuclideanSpace ℝ (Fin n) ↦ γ + δ) (𝓝 0) (𝓝 γ) := by
    simpa using (tendsto_const_nhds (x := γ)).add
      (tendsto_id : Tendsto id (𝓝 (0 : EuclideanSpace ℝ (Fin n))) (𝓝 0))
  have hs := (hf.hasFDerivAt.isBigO_sub.comp_tendsto ht0).norm_right
  simpa [Function.comp_def, hf0, sub_zero, add_sub_cancel_left] using hs

private lemma isBigO_prod_of {α : Type*} {l : Filter α} {f₁ f₂ g : α → ℝ}
    (h1 : f₁ =O[l] g) (h2 : f₂ =O[l] g) : (fun x ↦ (f₁ x, f₂ x)) =O[l] g := by
  obtain ⟨c₁, hc₁⟩ := h1.bound; obtain ⟨c₂, hc₂⟩ := h2.bound
  refine Asymptotics.IsBigO.of_bound (max c₁ c₂) ?_
  filter_upwards [hc₁, hc₂] with x hx₁ hx₂
  rw [Prod.norm_def]
  exact max_le (hx₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    (hx₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

/-! ### 4D critical-point landscape and Hessian -/

/-- Set of 4D global minima $\Gamma_\ast(p, q) \subseteq \mathbb{R}^4$ for linear attention. -/
noncomputable def attnGammaGlobalSet (p q : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {γ | linearAttnShiftAbs (γ 0) (γ 1) (γ 3) + γ 2 =
      (1 / 2 : ℝ) * Real.log (p * (1 - q) / (q * (1 - p))) ∧
    linearAttnEnergy (γ 0) (γ 1) (γ 3) = eStar p q}

/-- Membership characterization for `attnGammaGlobalSet`. -/
theorem mem_attnGammaGlobalSet_iff (p q : ℝ) (γ : EuclideanSpace ℝ (Fin 4)) :
    γ ∈ attnGammaGlobalSet p q ↔
      (γ 0) ^ 2 * γ 1 * |γ 1 * (1 + γ 3 * (γ 0) ^ 2)| + γ 2 =
          (1 / 2 : ℝ) * Real.log (p * (1 - q) / (q * (1 - p))) ∧
        linearAttnEnergy (γ 0) (γ 1) (γ 3) = Real.log ((1 - q) * (1 - p) / (p * q)) := by
  rw [attnGammaGlobalSet, Set.mem_ofPred_eq, linearAttnShiftAbs_def, eStar_def, mul_comm (1 - q)]

/-- Set of 4D local minima $\Gamma_{\mathrm{min}}(p, q) \subseteq \mathbb{R}^4$. -/
noncomputable def attnGammaLocalMinSet (p q : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {γ | γ 0 = 0 ∧ 0 < (p + q - 1) * (1 + 2 * γ 1 * |γ 1|) ∧ γ 2 = Real.log (p / q)}

/-- Membership characterization for `attnGammaLocalMinSet`. -/
theorem mem_attnGammaLocalMinSet_iff (p q : ℝ) (γ : EuclideanSpace ℝ (Fin 4)) :
    γ ∈ attnGammaLocalMinSet p q ↔
      γ 0 = 0 ∧ 0 < (p + q - 1) * (1 + 2 * γ 1 * |γ 1|) ∧ γ 2 = Real.log (p / q) := Iff.rfl

/-- Set of 4D saddle points $\Gamma_{\mathrm{sad}}(p, q) \subseteq \mathbb{R}^4$. -/
noncomputable def attnGammaSaddleSet (p q : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {γ | γ 0 = 0 ∧ (p + q - 1) * (1 + 2 * γ 1 * |γ 1|) ≤ 0 ∧ γ 2 = Real.log (p / q)}

/-- Membership characterization for `attnGammaSaddleSet`. -/
theorem mem_attnGammaSaddleSet_iff (p q : ℝ) (γ : EuclideanSpace ℝ (Fin 4)) :
    γ ∈ attnGammaSaddleSet p q ↔
      γ 0 = 0 ∧ (p + q - 1) * (1 + 2 * γ 1 * |γ 1|) ≤ 0 ∧ γ 2 = Real.log (p / q) := Iff.rfl

/-- Set of 4D stationary points $\Gamma_{\mathrm{station}}(p, q) \subseteq \mathbb{R}^4$. -/
noncomputable def attnGammaStationSet (p q : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {γ | γ 0 ≠ 0 ∧ 1 + γ 3 * (γ 0) ^ 2 = 0 ∧ 1 + 2 * γ 1 * |γ 1| = 0 ∧ γ 2 = Real.log (p / q)}

/-- Membership characterization for `attnGammaStationSet`. -/
theorem mem_attnGammaStationSet_iff (p q : ℝ) (γ : EuclideanSpace ℝ (Fin 4)) :
    γ ∈ attnGammaStationSet p q ↔
      γ 0 ≠ 0 ∧ 1 + γ 3 * (γ 0) ^ 2 = 0 ∧ 1 + 2 * γ 1 * |γ 1| = 0 ∧
        γ 2 = Real.log (p / q) := Iff.rfl

private lemma attnGammaGlobalSet_optimalShift_eq {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (e w b a : ℝ) :
    (linearAttnShiftAbs e w a + b = (1 / 2 : ℝ) * Real.log (p * (1 - q) / (q * (1 - p))) ∧
        linearAttnEnergy e w a = eStar p q) ↔
      (b + linearAttnShiftAbs e w a - linearAttnEnergy e w a / 2 =
          optimalShift p q (linearAttnEnergy e w a) ∧
        linearAttnEnergy e w a = eStar p q) := by
  have hp0 := hp.1.ne'; have hq0 := hq.1.ne'
  have h1p0 := (sub_pos.mpr hp.2).ne'; have h1q0 := (sub_pos.mpr hq.2).ne'
  have hpos1 : 0 < p / (1 - p) := div_pos hp.1 (sub_pos.mpr hp.2)
  have hpos2 : 0 < (1 - p) * (1 - q) / (p * q) :=
    div_pos (mul_pos (sub_pos.mpr hp.2) (sub_pos.mpr hq.2)) (mul_pos hp.1 hq.1)
  have hlog : Real.log (p / (1 - p)) + (1 / 2 : ℝ) * eStar p q =
      (1 / 2 : ℝ) * Real.log (p * (1 - q) / (q * (1 - p))) := by
    rw [eStar_def]
    calc Real.log (p / (1 - p)) + (1 / 2 : ℝ) * Real.log ((1 - p) * (1 - q) / (p * q))
        = (1 / 2 : ℝ) * (Real.log ((p / (1 - p)) ^ 2) +
            Real.log ((1 - p) * (1 - q) / (p * q))) := by rw [Real.log_pow]; ring
      _ = (1 / 2 : ℝ) * Real.log (p * (1 - q) / (q * (1 - p))) := by
            rw [← Real.log_mul (pow_pos hpos1 2).ne' hpos2.ne',
              show (p / (1 - p)) ^ 2 * ((1 - p) * (1 - q) / (p * q)) =
                p * (1 - q) / (q * (1 - p)) by field_simp]
  constructor
  · rintro ⟨hb, hE⟩; refine ⟨?_, hE⟩
    rw [hE, eStar_def, optimalShift_target hp hq, ← eStar_def]; linarith
  · rintro ⟨hB, hE⟩; refine ⟨?_, hE⟩
    rw [hE, eStar_def, optimalShift_target hp hq, ← eStar_def] at hB; linarith

/-- Lower bound `entropyRate p q ≤ linearAttnLoss4D` everywhere on `ℝ^4` when `1 ≤ N`. -/
theorem entropyRate_le_linearAttnLoss4D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (γ : EuclideanSpace ℝ (Fin 4)) :
    entropyRate p q ≤ linearAttnLoss4D p q hp hq N γ := by
  rw [linearAttnLoss4D_eq_psi hp hq hN, ← phi_eStar_eq_entropyRate hp hq]
  exact (isMinOn_phi_eStar hp hq (Set.mem_univ _)).trans
    (isMinOn_psi_optimalShift hp hq _ (Set.mem_univ _))

/-- On `attnGammaGlobalSet p q`, `linearAttnLoss4D` equals `entropyRate p q`. -/
theorem linearAttnLoss4D_eq_entropyRate_of_mem_attnGammaGlobalSet {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N)
    {γ : EuclideanSpace ℝ (Fin 4)} (hγ : γ ∈ attnGammaGlobalSet p q) :
    linearAttnLoss4D p q hp hq N γ = entropyRate p q := by
  rw [attnGammaGlobalSet, Set.mem_ofPred_eq, attnGammaGlobalSet_optimalShift_eq hp hq] at hγ
  rw [linearAttnLoss4D_eq_psi hp hq hN, hγ.1, hγ.2, ← phi_def, phi_eStar_eq_entropyRate hp hq]

/-- Global minimality characterization in 4D: `IsMinOn (linearAttnLoss4D ...) Set.univ γ` holds if
and only if `γ ∈ attnGammaGlobalSet p q`. -/
theorem isMinOn_linearAttnLoss4D_iff {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (γ : EuclideanSpace ℝ (Fin 4)) :
    IsMinOn (linearAttnLoss4D p q hp hq N) Set.univ γ ↔ γ ∈ attnGammaGlobalSet p q := by
  constructor
  · intro hmin
    have hwit : !₂[(1 : ℝ), 0, (1 / 2 : ℝ) * Real.log (p * (1 - q) / (q * (1 - p))),
        eStar p q - 1] ∈ attnGammaGlobalSet p q := by
      refine ⟨?_, ?_⟩
      · change linearAttnShiftAbs 1 0 (eStar p q - 1) + _ = _
        rw [linearAttnShiftAbs_zero_w, zero_add]; rfl
      · change linearAttnEnergy 1 0 (eStar p q - 1) = eStar p q
        rw [linearAttnEnergy_def]; norm_num
    have heq_ent : linearAttnLoss4D p q hp hq N γ = entropyRate p q :=
      le_antisymm ((hmin (Set.mem_univ _)).trans
        (linearAttnLoss4D_eq_entropyRate_of_mem_attnGammaGlobalSet hp hq hN hwit).le)
        (entropyRate_le_linearAttnLoss4D hp hq hN γ)
    rw [linearAttnLoss4D_eq_psi hp hq hN] at heq_ent
    set E := linearAttnEnergy (γ 0) (γ 1) (γ 3)
    set B := γ 2 + linearAttnShiftAbs (γ 0) (γ 1) (γ 3) - E / 2
    have h1 : phi p q E ≤ psi p q E B := isMinOn_psi_optimalShift hp hq E (Set.mem_univ B)
    have h2 : entropyRate p q ≤ phi p q E := by
      rw [← phi_eStar_eq_entropyRate hp hq]; exact isMinOn_phi_eStar hp hq (Set.mem_univ E)
    have hphi_eq : phi p q E = phi p q (eStar p q) := by
      rw [phi_eStar_eq_entropyRate hp hq]; linarith
    rw [attnGammaGlobalSet, Set.mem_ofPred_eq, attnGammaGlobalSet_optimalShift_eq hp hq]
    exact ⟨(psi_eq_optimalShift_iff hp hq E B).mp (by
      rw [← phi_def, hphi_eq, phi_eStar_eq_entropyRate hp hq, heq_ent]),
      (phi_eq_phi_eStar_iff hp hq E).mp hphi_eq⟩
  · intro hγ γ' _
    rw [linearAttnLoss4D_eq_entropyRate_of_mem_attnGammaGlobalSet hp hq hN hγ]
    exact entropyRate_le_linearAttnLoss4D hp hq hN γ'

/-- `linearAttnLoss4D` has no local maxima anywhere on `ℝ^4` when `1 ≤ N`. -/
theorem not_isLocalMax_linearAttnLoss4D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (γ : EuclideanSpace ℝ (Fin 4)) :
    ¬ IsLocalMax (linearAttnLoss4D p q hp hq N) γ := by
  intro hmax
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hmax
  let e3 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 2 1
  have he3_norm : ‖e3‖ = 1 := by simp [e3, PiLp.norm_single]
  set δ := r / 2; have hδ : 0 < δ := half_pos hr
  have h1 := hball (γ + δ • e3) (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le,
      he3_norm, mul_one]; dsimp [δ]; linarith)
  have h2 := hball (γ - δ • e3) (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hδ.le, he3_norm, mul_one]; dsimp [δ]; linarith)
  rw [linearAttnLoss4D_eq_psi hp hq hN, linearAttnLoss4D_eq_psi hp hq hN] at h1 h2
  set E := linearAttnEnergy (γ 0) (γ 1) (γ 3)
  set B := γ 2 + linearAttnShiftAbs (γ 0) (γ 1) (γ 3) - E / 2
  have hc1 : (γ + δ • e3) 0 = γ 0 ∧ (γ + δ • e3) 1 = γ 1 ∧
      (γ + δ • e3) 2 = γ 2 + δ ∧ (γ + δ • e3) 3 = γ 3 := by simp [e3, EuclideanSpace.single]
  have hc2 : (γ - δ • e3) 0 = γ 0 ∧ (γ - δ • e3) 1 = γ 1 ∧
      (γ - δ • e3) 2 = γ 2 - δ ∧ (γ - δ • e3) 3 = γ 3 := by simp [e3, EuclideanSpace.single]
  rw [hc1.1, hc1.2.1, hc1.2.2.1, hc1.2.2.2] at h1; rw [hc2.1, hc2.2.1, hc2.2.2.1, hc2.2.2.2] at h2
  have h1' : psi p q E (B + δ) ≤ psi p q E B := by convert h1 using 2; dsimp [B]; ring
  have h2' : psi p q E (B - δ) ≤ psi p q E B := by convert h2 using 2; dsimp [B]; ring
  have hsc := (strictConvexOn_psi_shift hp hq E).2 (Set.mem_univ (B + δ)) (Set.mem_univ (B - δ))
    (by linarith) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • (B + δ) + (1 / 2 : ℝ) • (B - δ) = B by simp [smul_eq_mul]; ring] at hsc
  simp only [smul_eq_mul] at hsc; linarith

/-- On `attnGammaLocalMinSet p q`, `linearAttnLoss4D` equals `marginalEntropy p q`. -/
theorem linearAttnLoss4D_eq_marginalEntropy_of_mem_attnGammaLocalMinSet {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N)
    {γ : EuclideanSpace ℝ (Fin 4)} (hγ : γ ∈ attnGammaLocalMinSet p q) :
    linearAttnLoss4D p q hp hq N γ = marginalEntropy p q := by
  rw [mem_attnGammaLocalMinSet_iff] at hγ
  rw [linearAttnLoss4D_eq_psi hp hq hN, hγ.1, linearAttnEnergy_zero_e, linearAttnShiftAbs_zero_e,
    hγ.2.2, zero_div, add_zero, sub_zero, ← optimalShift_zero hp hq, ← phi_def,
    phi_zero_eq_marginalEntropy hp hq]

/-- On `attnGammaSaddleSet p q`, `linearAttnLoss4D` equals `marginalEntropy p q`. -/
theorem linearAttnLoss4D_eq_marginalEntropy_of_mem_attnGammaSaddleSet {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N)
    {γ : EuclideanSpace ℝ (Fin 4)} (hγ : γ ∈ attnGammaSaddleSet p q) :
    linearAttnLoss4D p q hp hq N γ = marginalEntropy p q := by
  rw [mem_attnGammaSaddleSet_iff] at hγ
  rw [linearAttnLoss4D_eq_psi hp hq hN, hγ.1, linearAttnEnergy_zero_e, linearAttnShiftAbs_zero_e,
    hγ.2.2, zero_div, add_zero, sub_zero, ← optimalShift_zero hp hq, ← phi_def,
    phi_zero_eq_marginalEntropy hp hq]

/-- On `attnGammaStationSet p q`, `linearAttnLoss4D` equals `marginalEntropy p q`. -/
theorem linearAttnLoss4D_eq_marginalEntropy_of_mem_attnGammaStationSet {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N)
    {γ : EuclideanSpace ℝ (Fin 4)} (hγ : γ ∈ attnGammaStationSet p q) :
    linearAttnLoss4D p q hp hq N γ = marginalEntropy p q := by
  rw [mem_attnGammaStationSet_iff] at hγ
  rw [linearAttnLoss4D_eq_psi hp hq hN, linearAttnEnergy_def, linearAttnShiftAbs_def,
    hγ.2.1, hγ.2.2.1, hγ.2.2.2]
  simp only [mul_zero, abs_zero, add_zero, zero_div, sub_zero]
  rw [← optimalShift_zero hp hq, ← phi_def, phi_zero_eq_marginalEntropy hp hq]

/-- Every point of `attnGammaLocalMinSet p q` is a local minimum of `linearAttnLoss4D`. -/
theorem isLocalMin_of_mem_attnGammaLocalMinSet {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {γ : EuclideanSpace ℝ (Fin 4)}
    (hγ : γ ∈ attnGammaLocalMinSet p q) :
    IsLocalMin (linearAttnLoss4D p q hp hq N) γ := by
  have hval := linearAttnLoss4D_eq_marginalEntropy_of_mem_attnGammaLocalMinSet hp hq hN hγ
  rw [mem_attnGammaLocalMinSet_iff] at hγ
  have hc0 : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ 1 + x 3 * (x 0) ^ 2) γ := by
    fun_prop
  have hc1 : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 4) ↦
      (p + q - 1) * (1 + 2 * x 1 * |x 1|)) γ := by fun_prop
  have hnb : ∀ᶠ x in 𝓝 γ,
      0 < 1 + x 3 * (x 0) ^ 2 ∧ 0 < (p + q - 1) * (1 + 2 * x 1 * |x 1|) :=
    (hc0.eventually (lt_mem_nhds (by dsimp only; rw [hγ.1]; norm_num))).and
      (hc1.eventually (lt_mem_nhds hγ.2.1))
  rw [IsLocalMin, IsMinFilter]
  filter_upwards [hnb] with x hx
  rw [hval, ← phi_zero_eq_marginalEntropy hp hq, linearAttnLoss4D_eq_psi hp hq hN]
  refine (deriv_phi_comp_nonneg hp hq ?_).trans
    (isMinOn_psi_optimalShift hp hq _ (Set.mem_univ _))
  rw [linearAttnEnergy_def, show (p + q - 1) *
      (x 0 ^ 2 * (1 + x 3 * x 0 ^ 2) * (1 + 2 * x 1 * |x 1|)) =
      (x 0 ^ 2 * (1 + x 3 * x 0 ^ 2)) * ((p + q - 1) * (1 + 2 * x 1 * |x 1|)) by ring]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) hx.1.le) hx.2.le

private lemma hasFDerivAt_psi_prod (p q E B : ℝ) :
    HasFDerivAt (fun x : ℝ × ℝ ↦ psi p q x.1 x.2)
      ((piOne p q * (Real.sigmoid (E + B) - (1 - q))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (deriv (psi p q E) B) • ContinuousLinearMap.snd ℝ ℝ ℝ) (E, B) := by
  let fst := ContinuousLinearMap.fst ℝ ℝ ℝ
  let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
  have h1 : HasFDerivAt (fun x : ℝ × ℝ ↦ logisticLoss (-x.2)) (Real.sigmoid B • snd) (E, B) := by
    refine ((hasDerivAt_logisticLoss (-B)).comp_hasFDerivAt_of_eq (E, B) snd.hasFDerivAt.neg
      rfl).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [snd, Real.sigmoid_neg]
  have h2 : HasFDerivAt (fun x : ℝ × ℝ ↦ logisticLoss x.2) ((Real.sigmoid B - 1) • snd) (E, B) :=
    (hasDerivAt_logisticLoss B).comp_hasFDerivAt_of_eq (E, B) snd.hasFDerivAt rfl
  have h3 : HasFDerivAt (fun x : ℝ × ℝ ↦ logisticLoss (-(x.1 + x.2)))
      (Real.sigmoid (E + B) • (fst + snd)) (E, B) := by
    refine ((hasDerivAt_logisticLoss (-(E + B))).comp_hasFDerivAt_of_eq (E, B)
      (fst.hasFDerivAt.add snd.hasFDerivAt).neg rfl).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [neg_apply, add_apply, smul_apply, smul_eq_mul, fst, snd,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Real.sigmoid_neg]; ring
  have h4 : HasFDerivAt (fun x : ℝ × ℝ ↦ logisticLoss (x.1 + x.2))
      ((Real.sigmoid (E + B) - 1) • (fst + snd)) (E, B) :=
    (hasDerivAt_logisticLoss (E + B)).comp_hasFDerivAt_of_eq (E, B)
      (fst.hasFDerivAt.add snd.hasFDerivAt) rfl
  have htot := ((h1.const_mul (1 - p)).add (h2.const_mul p)).const_mul (piZero p q) |>.add
    (((h3.const_mul q).add (h4.const_mul (1 - q))).const_mul (piOne p q))
  refine (htot.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ (psi_def p q x.1 x.2).symm)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [fst, snd, deriv_psi_shift]; ring

private lemma hasFDerivAt_psi_at_zero {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    HasFDerivAt (fun x : ℝ × ℝ ↦ psi p q x.1 x.2)
      (deriv (phi p q) 0 • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, optimalShift p q 0) := by
  have hopt := deriv_psi_shift_optimalShift_eq_zero hp hq 0
  have hcoef :
      piOne p q * (Real.sigmoid (0 + optimalShift p q 0) - (1 - q)) = deriv (phi p q) 0 := by
    have hopt' := hopt; rw [deriv_psi_shift] at hopt'; rw [deriv_phi hp hq 0]; linarith
  convert hasFDerivAt_psi_prod p q 0 (optimalShift p q 0) using 2
  rw [hopt, zero_smul, add_zero, hcoef]

private lemma hasGradientAt_psi_zero_of_bigO {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {γ : EuclideanSpace ℝ (Fin 4)}
    (hE0 : linearAttnEnergy (γ 0) (γ 1) (γ 3) = 0)
    (hB0 : γ 2 + linearAttnShiftAbs (γ 0) (γ 1) (γ 3) -
        linearAttnEnergy (γ 0) (γ 1) (γ 3) / 2 = optimalShift p q 0)
    (hE_bigO : (fun δ : EuclideanSpace ℝ (Fin 4) ↦
        linearAttnEnergy ((γ + δ) 0) ((γ + δ) 1) ((γ + δ) 3)) =O[𝓝 0] fun δ ↦ ‖δ‖ ^ 2)
    (hS_bigO : (fun δ : EuclideanSpace ℝ (Fin 4) ↦
        linearAttnShiftAbs ((γ + δ) 0) ((γ + δ) 1) ((γ + δ) 3)) =O[𝓝 0] fun δ ↦ ‖δ‖)
    (hb : γ 2 = optimalShift p q 0) :
    HasGradientAt (linearAttnLoss4D p q hp hq N) 0 γ := by
  set b₀ := optimalShift p q 0
  let u : EuclideanSpace ℝ (Fin 4) → ℝ × ℝ := fun δ ↦
    (linearAttnEnergy ((γ + δ) 0) ((γ + δ) 1) ((γ + δ) 3),
      (γ + δ) 2 + linearAttnShiftAbs ((γ + δ) 0) ((γ + δ) 1) ((γ + δ) 3) -
        linearAttnEnergy ((γ + δ) 0) ((γ + δ) 1) ((γ + δ) 3) / 2)
  have hsq_O : (fun δ : EuclideanSpace ℝ (Fin 4) ↦ ‖δ‖ ^ 2) =O[𝓝 0] fun δ ↦ ‖δ‖ :=
    Asymptotics.isBigO_iff.mpr ⟨1, Filter.eventually_iff_exists_mem.mpr
      ⟨Metric.ball 0 1, Metric.ball_mem_nhds 0 one_pos, fun δ hδ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (norm_nonneg _), sq, one_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (mem_ball_zero_iff.mp hδ).le⟩⟩
  have hE1 : (fun δ : EuclideanSpace ℝ (Fin 4) ↦ (u δ).1) =O[𝓝 0] fun δ ↦ ‖δ‖ :=
    hE_bigO.trans hsq_O
  have hc2 : (fun δ : EuclideanSpace ℝ (Fin 4) ↦ δ 2) =O[𝓝 0] fun δ ↦ ‖δ‖ := by
    simpa using isBigO_of_diff_zero (γ := 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).differentiableAt rfl
  have hB1 : (fun δ : EuclideanSpace ℝ (Fin 4) ↦ (u δ).2 - b₀) =O[𝓝 0] fun δ ↦ ‖δ‖ :=
    ((hc2.add hS_bigO).sub (hE1.const_mul_left (1 / 2 : ℝ))).congr'
      (Filter.Eventually.of_forall fun δ ↦ by simp only [u, PiLp.add_apply, hb]; ring)
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hu_O : (fun δ : EuclideanSpace ℝ (Fin 4) ↦ u δ - (0, b₀)) =O[𝓝 0] fun δ ↦ ‖δ‖ := by
    simpa [Prod.fst_sub, Prod.snd_sub, sub_zero] using isBigO_prod_of hE1 hB1
  have hu_tend : Tendsto u (𝓝 0) (𝓝 (0, b₀)) := by
    simpa using (hu_O.trans_tendsto tendsto_norm_zero).add_const (0, b₀)
  have hrem := ((hasFDerivAt_psi_at_zero hp hq).isLittleO.comp_tendsto hu_tend).trans_isBigO hu_O
  have hsq : (fun δ : EuclideanSpace ℝ (Fin 4) ↦ ‖δ‖ ^ 2) =o[𝓝 0] fun δ ↦ ‖δ‖ :=
    Asymptotics.isLittleO_iff.mpr fun c hc ↦ Filter.eventually_iff_exists_mem.mpr
      ⟨Metric.ball 0 c, Metric.ball_mem_nhds 0 hc, fun δ hδ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (norm_nonneg _), sq]
        exact mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hδ).le (norm_nonneg _)⟩
  have hE_o : (fun δ : EuclideanSpace ℝ (Fin 4) ↦ (u δ).1) =o[𝓝 0] fun δ ↦ ‖δ‖ :=
    hE_bigO.trans_isLittleO hsq
  have hlin : (fun δ : EuclideanSpace ℝ (Fin 4) ↦
      (deriv (phi p q) 0 • ContinuousLinearMap.fst ℝ ℝ ℝ) (u δ - (0, b₀))) =o[𝓝 0]
      fun δ ↦ ‖δ‖ := by
    simpa [smul_apply, smul_eq_mul, sub_zero] using hE_o.const_mul_left (deriv (phi p q) 0)
  have htot := Asymptotics.isLittleO_norm_right.mp (hrem.add hlin)
  rw [hasGradientAt_iff_isLittleO_nhds_zero]; simp only [inner_zero_left, sub_zero]
  refine htot.congr'
    (Filter.Eventually.of_forall fun δ ↦ ?_) (Filter.Eventually.of_forall fun _ ↦ rfl)
  change psi p q (u δ).1 (u δ).2 - psi p q 0 b₀ -
      (deriv (phi p q) 0 • ContinuousLinearMap.fst ℝ ℝ ℝ) (u δ - (0, b₀)) +
      (deriv (phi p q) 0 • ContinuousLinearMap.fst ℝ ℝ ℝ) (u δ - (0, b₀)) =
    linearAttnLoss4D p q hp hq N (γ + δ) - linearAttnLoss4D p q hp hq N γ
  rw [linearAttnLoss4D_eq_psi hp hq hN (γ + δ), linearAttnLoss4D_eq_psi hp hq hN γ]
  dsimp only [u]; rw [hB0, hE0]; ring

private lemma hasGradientAt_linearAttnLoss4D_of_e_zero {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {γ : EuclideanSpace ℝ (Fin 4)}
    (he0 : γ 0 = 0) (hb : γ 2 = Real.log (p / q)) :
    HasGradientAt (linearAttnLoss4D p q hp hq N) 0 γ := by
  have h0 : (fun δ : EuclideanSpace ℝ (Fin 4) ↦ (γ + δ) 0) =O[𝓝 0] fun δ ↦ ‖δ‖ :=
    isBigO_of_diff_zero (f := fun x ↦ x 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).differentiableAt he0
  have h1a : (fun δ : EuclideanSpace ℝ (Fin 4) ↦ 1 + (γ + δ) 3 * (γ + δ) 0 ^ 2) =O[𝓝 0]
      fun _ ↦ (1 : ℝ) := by
    refine isBigO_one_of_cont (f := fun x ↦ 1 + x 3 * x 0 ^ 2) ?_; fun_prop
  have h2w : (fun δ : EuclideanSpace ℝ (Fin 4) ↦ 1 + 2 * (γ + δ) 1 * |(γ + δ) 1|) =O[𝓝 0]
      fun _ ↦ (1 : ℝ) := by
    refine isBigO_one_of_cont (f := fun x ↦ 1 + 2 * x 1 * |x 1|) ?_; fun_prop
  have hw1 : (fun δ : EuclideanSpace ℝ (Fin 4) ↦ (γ + δ) 1) =O[𝓝 0] fun _ ↦ (1 : ℝ) := by
    refine isBigO_one_of_cont (f := fun x ↦ x 1) ?_; fun_prop
  have h0c : (fun δ : EuclideanSpace ℝ (Fin 4) ↦ (γ + δ) 0) =O[𝓝 0] fun _ ↦ (1 : ℝ) := by
    refine isBigO_one_of_cont (f := fun x ↦ x 0) ?_; fun_prop
  have hE_bigO : (fun δ : EuclideanSpace ℝ (Fin 4) ↦
      linearAttnEnergy ((γ + δ) 0) ((γ + δ) 1) ((γ + δ) 3)) =O[𝓝 0] fun δ ↦ ‖δ‖ ^ 2 :=
    ((h0.mul h0).mul (h1a.mul h2w)).congr'
      (Filter.Eventually.of_forall fun δ ↦ by dsimp only; rw [linearAttnEnergy_def]; ring)
      (Filter.Eventually.of_forall fun δ ↦ by dsimp only; ring)
  have hS_bigO : (fun δ : EuclideanSpace ℝ (Fin 4) ↦
      linearAttnShiftAbs ((γ + δ) 0) ((γ + δ) 1) ((γ + δ) 3)) =O[𝓝 0] fun δ ↦ ‖δ‖ :=
    (h0.mul ((h0c.mul (hw1.mul hw1.norm_left)).mul h1a.norm_left)).congr'
      (Filter.Eventually.of_forall fun δ ↦ by
        simp only [Real.norm_eq_abs, linearAttnShiftAbs_def, abs_mul]; ring)
      (Filter.Eventually.of_forall fun δ ↦ by dsimp only; ring)
  exact hasGradientAt_psi_zero_of_bigO hp hq hN (by rw [he0, linearAttnEnergy_zero_e])
    (by rw [he0, linearAttnShiftAbs_zero_e, linearAttnEnergy_zero_e, hb, optimalShift_zero hp hq]
        ring)
    hE_bigO hS_bigO (by rw [hb, optimalShift_zero hp hq])

/-- Every point of `attnGammaStationSet p q` is a Fréchet critical point
(`HasGradientAt (linearAttnLoss4D p q hp hq N) 0 γ`). -/
theorem hasGradientAt_of_mem_attnGammaStationSet {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {γ : EuclideanSpace ℝ (Fin 4)}
    (hγ : γ ∈ attnGammaStationSet p q) :
    HasGradientAt (linearAttnLoss4D p q hp hq N) 0 γ := by
  rw [mem_attnGammaStationSet_iff] at hγ; rcases hγ with ⟨_, hae, hw, hb⟩
  have h1a_d : DifferentiableAt ℝ
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ 1 + x 3 * x 0 ^ 2) γ :=
    (differentiableAt_const (1 : ℝ)).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).differentiableAt.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).differentiableAt.pow 2))
  have h1a_O : (fun δ : EuclideanSpace ℝ (Fin 4) ↦ 1 + (γ + δ) 3 * (γ + δ) 0 ^ 2) =O[𝓝 0]
      fun δ ↦ ‖δ‖ := isBigO_of_diff_zero (f := fun x ↦ 1 + x 3 * x 0 ^ 2) h1a_d hae
  have h2w_d : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 4) ↦ 1 + 2 * x 1 * |x 1|) γ := by
    have hd := ((hasDerivAt_mul_abs' (γ 1)).comp_hasFDerivAt γ
      (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt).const_mul 2 |>.const_add 1
    exact hd.differentiableAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      simp only [Function.comp_def, EuclideanSpace.coe_proj]; ring)
  have h2w_O : (fun δ : EuclideanSpace ℝ (Fin 4) ↦ 1 + 2 * (γ + δ) 1 * |(γ + δ) 1|) =O[𝓝 0]
      fun δ ↦ ‖δ‖ := isBigO_of_diff_zero (f := fun x ↦ 1 + 2 * x 1 * |x 1|) h2w_d hw
  have he_c : (fun δ : EuclideanSpace ℝ (Fin 4) ↦ (γ + δ) 0 ^ 2) =O[𝓝 0] fun _ ↦ (1 : ℝ) := by
    refine isBigO_one_of_cont (f := fun x ↦ x 0 ^ 2) ?_; fun_prop
  have hw_c : (fun δ : EuclideanSpace ℝ (Fin 4) ↦ (γ + δ) 1) =O[𝓝 0] fun _ ↦ (1 : ℝ) := by
    refine isBigO_one_of_cont (f := fun x ↦ x 1) ?_; fun_prop
  have hE_bigO : (fun δ : EuclideanSpace ℝ (Fin 4) ↦
      linearAttnEnergy ((γ + δ) 0) ((γ + δ) 1) ((γ + δ) 3)) =O[𝓝 0] fun δ ↦ ‖δ‖ ^ 2 :=
    (he_c.mul (h1a_O.mul h2w_O)).congr'
      (Filter.Eventually.of_forall fun δ ↦ by dsimp only; rw [linearAttnEnergy_def]; ring)
      (Filter.Eventually.of_forall fun δ ↦ by dsimp only; ring)
  have hS_bigO : (fun δ : EuclideanSpace ℝ (Fin 4) ↦
      linearAttnShiftAbs ((γ + δ) 0) ((γ + δ) 1) ((γ + δ) 3)) =O[𝓝 0] fun δ ↦ ‖δ‖ :=
    (he_c.mul ((hw_c.mul hw_c.norm_left).mul h1a_O.norm_left)).congr'
      (Filter.Eventually.of_forall fun δ ↦ by
        simp only [Real.norm_eq_abs, linearAttnShiftAbs_def, abs_mul]; ring)
      (Filter.Eventually.of_forall fun δ ↦ by dsimp only; ring)
  have hE0 : linearAttnEnergy (γ 0) (γ 1) (γ 3) = 0 := by rw [linearAttnEnergy_def, hae, hw]; ring
  exact hasGradientAt_psi_zero_of_bigO hp hq hN hE0
    (by rw [linearAttnShiftAbs_def, hE0, hae, hb, optimalShift_zero hp hq]; simp)
    hE_bigO hS_bigO (by rw [hb, optimalShift_zero hp hq])

private lemma exists_phi_sign_near_e_zero {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q ≠ 1) {w0 a0 s : ℝ}
    (hs_cond : (s < 0 ∧ (p + q - 1) * (1 + 2 * w0 * |w0|) ≤ 0) ∨
      (0 < s ∧ 1 + 2 * w0 * |w0| = 0)) :
    ∀ r > 0, ∃ w' : ℝ, |w' - w0| < r ∧
      ∀ δ0 > 0, ∃ e' : ℝ, 0 < e' ∧ e' < δ0 ∧
        0 < s * (phi p q (linearAttnEnergy e' w' a0) - phi p q 0) := by
  intro r hr
  have ⟨w', hw'_dist, hw'_sign⟩ : ∃ w' : ℝ, |w' - w0| < r ∧
      0 < s * ((p + q - 1) * (1 + 2 * w' * |w'|)) := by
    rcases hs_cond with ⟨hs_neg, hle⟩ | ⟨hs_pos, hw0⟩
    · rcases lt_or_eq_of_le hle with hlt | heq
      · exact ⟨w0, by simpa, mul_pos_of_neg_of_neg hs_neg hlt⟩
      · have hw0 : 1 + 2 * w0 * |w0| = 0 :=
          (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr hpq)
        rcases lt_or_gt_of_ne (sub_ne_zero.mpr hpq) with hpq_lt | hpq_gt
        · refine ⟨w0 + r / 2, by rw [add_sub_cancel_left, abs_of_pos (half_pos hr)]; linarith, ?_⟩
          have h1w : 0 < 1 + 2 * (w0 + r / 2) * |w0 + r / 2| := by
            rw [← hw0]; exact strictMono_one_add_two_mul_abs (by linarith)
          exact mul_pos_of_neg_of_neg hs_neg (mul_neg_of_neg_of_pos hpq_lt h1w)
        · refine ⟨w0 - r / 2,
            by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr)]; linarith, ?_⟩
          have h1w : 1 + 2 * (w0 - r / 2) * |w0 - r / 2| < 0 := by
            rw [← hw0]; exact strictMono_one_add_two_mul_abs (by linarith)
          exact mul_pos_of_neg_of_neg hs_neg (mul_neg_of_pos_of_neg hpq_gt h1w)
    · rcases lt_or_gt_of_ne (sub_ne_zero.mpr hpq) with hpq_lt | hpq_gt
      · refine ⟨w0 - r / 2,
          by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr)]; linarith, ?_⟩
        have h1w : 1 + 2 * (w0 - r / 2) * |w0 - r / 2| < 0 := by
          rw [← hw0]; exact strictMono_one_add_two_mul_abs (by linarith)
        exact mul_pos hs_pos (mul_pos_of_neg_of_neg hpq_lt h1w)
      · refine ⟨w0 + r / 2, by rw [add_sub_cancel_left, abs_of_pos (half_pos hr)]; linarith, ?_⟩
        have h1w : 0 < 1 + 2 * (w0 + r / 2) * |w0 + r / 2| := by
          rw [← hw0]; exact strictMono_one_add_two_mul_abs (by linarith)
        exact mul_pos hs_pos (mul_pos hpq_gt h1w)
  refine ⟨w', hw'_dist, fun δ0 hδ0 ↦ ?_⟩
  set c := 1 + 2 * w' * |w'|
  have hpi : 0 < piZero p q * piOne p q := mul_pos (piZero_pos hp hq) (piOne_pos hp hq)
  have hphi0 : HasDerivAt (fun t : ℝ ↦ phi p q (t * c))
      (piZero p q * piOne p q * ((p + q - 1) * c)) 0 := by
    have hc := (hasDerivAt_phi hp hq (0 * c)).comp 0 ((hasDerivAt_id 0).mul_const c)
    rw [zero_mul, ← deriv_phi hp hq 0, deriv_phi_zero hp hq] at hc
    simpa [Function.comp_def, mul_assoc] using hc
  have hslope := hasDerivAt_iff_tendsto_slope.mp ((hphi0.sub_const (phi p q 0)).const_mul s)
  have hlim : 0 < s * (piZero p q * piOne p q * ((p + q - 1) * c)) := by
    rw [show s * (piZero p q * piOne p q * ((p + q - 1) * c)) =
      (piZero p q * piOne p q) * (s * ((p + q - 1) * c)) by ring]
    exact mul_pos hpi hw'_sign
  have hev_t : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < s * (phi p q (t * c) - phi p q 0) := by
    filter_upwards [nhdsWithin_mono (0 : ℝ) (fun _ ht ↦ ne_of_gt ht)
      (hslope.eventually (lt_mem_nhds hlim)), eventually_mem_nhdsWithin] with t ht htpos
    rw [slope_def_field, zero_mul, sub_self, mul_zero, sub_zero, sub_zero,
      lt_div_iff₀ htpos, zero_mul] at ht
    exact ht
  have hca : ContinuousAt (fun e : ℝ ↦ 1 + a0 * e ^ 2) 0 := by fun_prop
  have hte0 : Tendsto (fun e : ℝ ↦ e ^ 2 * (1 + a0 * e ^ 2)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun e : ℝ ↦ e ^ 2 * (1 + a0 * e ^ 2)) :=
      (continuous_pow 2).mul (continuous_const.add (continuous_const.mul (continuous_pow 2)))
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
  have hte : Tendsto (fun e : ℝ ↦ e ^ 2 * (1 + a0 * e ^ 2)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hte0.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [(hca.eventually (lt_mem_nhds
        (by norm_num : (0 : ℝ) < 1 + a0 * 0 ^ 2))).filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin] with e ha (he : 0 < e)
    exact mul_pos (pow_pos he 2) ha
  have he_lt : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), e < δ0 :=
    ((continuousAt_id : ContinuousAt id (0 : ℝ)).eventually
      (gt_mem_nhds hδ0)).filter_mono nhdsWithin_le_nhds
  obtain ⟨e', he'_pos, he'_lt, hphi⟩ :=
    (eventually_mem_nhdsWithin.and (he_lt.and (hte.eventually hev_t))).exists
  exact ⟨e', he'_pos, he'_lt, by simpa [linearAttnEnergy_def, c] using hphi⟩

/-- Every point of `attnGammaSaddleSet p q` is a strict saddle point of `linearAttnLoss4D`. -/
theorem saddle_of_mem_attnGammaSaddleSet {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q ≠ 1) {N : ℕ} (hN : 1 ≤ N)
    {γ : EuclideanSpace ℝ (Fin 4)} (hγ : γ ∈ attnGammaSaddleSet p q) :
    HasGradientAt (linearAttnLoss4D p q hp hq N) 0 γ ∧
      ¬ IsLocalMin (linearAttnLoss4D p q hp hq N) γ ∧
      ¬ IsLocalMax (linearAttnLoss4D p q hp hq N) γ ∧
      (∀ r > 0, ∃ γ₁ ∈ Metric.ball γ r,
        linearAttnLoss4D p q hp hq N γ₁ < linearAttnLoss4D p q hp hq N γ) ∧
      (∀ r > 0, ∃ γ₂ ∈ Metric.ball γ r,
        linearAttnLoss4D p q hp hq N γ < linearAttnLoss4D p q hp hq N γ₂) := by
  have hval := linearAttnLoss4D_eq_marginalEntropy_of_mem_attnGammaSaddleSet hp hq hN hγ
  rw [mem_attnGammaSaddleSet_iff] at hγ
  have hlt_ball : ∀ r > 0, ∃ γ₁ ∈ Metric.ball γ r,
      linearAttnLoss4D p q hp hq N γ₁ < linearAttnLoss4D p q hp hq N γ := fun r hr ↦ by
    obtain ⟨w', hw'_dist, he_ex⟩ := exists_phi_sign_near_e_zero hp hq hpq (s := -1)
      (Or.inl ⟨by norm_num, hγ.2.1⟩) (r / 3) (by positivity)
    have hcont_b : ContinuousAt (fun e : ℝ ↦ linearAttnOptimalBias p q e w' (γ 3)) 0 := by
      have hE_c : ContinuousAt (fun e : ℝ ↦ linearAttnEnergy e w' (γ 3)) 0 := by
        simpa [linearAttnEnergy_def] using (by fun_prop : ContinuousAt
          (fun e : ℝ ↦ e ^ 2 * (1 + γ 3 * e ^ 2) * (1 + 2 * w' * |w'|)) 0)
      have hS_c : ContinuousAt (fun e : ℝ ↦ linearAttnShiftAbs e w' (γ 3)) 0 := by
        simpa [linearAttnShiftAbs_def] using (by fun_prop : ContinuousAt
          (fun e : ℝ ↦ e ^ 2 * w' * |w' * (1 + γ 3 * e ^ 2)|) 0)
      exact (((analyticOnNhd_optimalShift hp hq _ (Set.mem_univ _)).continuousAt.comp hE_c).add
        (hE_c.div_const 2)).sub hS_c
    obtain ⟨δb, hδb_pos, hδb⟩ := Metric.continuousAt_iff.mp hcont_b (r / 3) (by positivity)
    obtain ⟨e', he'_pos, he'_lt, hphi_lt⟩ :=
      he_ex (min (r / 3) δb) (lt_min (by positivity) hδb_pos)
    let γ₁ : EuclideanSpace ℝ (Fin 4) := !₂[e', w', linearAttnOptimalBias p q e' w' (γ 3), γ 3]
    refine ⟨γ₁, Metric.mem_ball.mpr ?_, ?_⟩
    · rw [dist_eq_norm]
      have hle := norm_le_sum_abs (γ₁ - γ); rw [Fin.sum_univ_four] at hle
      have hb'_dist : |linearAttnOptimalBias p q e' w' (γ 3) - Real.log (p / q)| < r / 3 := by
        simpa [Real.dist_eq, linearAttnOptimalBias_zero_e hp hq] using hδb (by
          rw [Real.dist_eq, sub_zero, abs_of_pos he'_pos]
          exact he'_lt.trans_le (min_le_right (r / 3) δb))
      have hc : |(γ₁ - γ) 0| = e' ∧ |(γ₁ - γ) 1| = |w' - γ 1| ∧
          |(γ₁ - γ) 2| = |linearAttnOptimalBias p q e' w' (γ 3) - Real.log (p / q)| ∧
          |(γ₁ - γ) 3| = 0 := by simp [γ₁, hγ.1, hγ.2.2, abs_of_pos he'_pos]
      rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2] at hle
      have he'_r : e' < r / 3 := he'_lt.trans_le (min_le_left (r / 3) δb); linarith
    · rw [hval, ← phi_zero_eq_marginalEntropy hp hq]
      calc linearAttnLoss4D p q hp hq N γ₁
          = linearAttnLoss3D p q hp hq N !₂[e', w', γ 3] := by simp [linearAttnLoss3D_def, γ₁]
        _ = phi p q (linearAttnEnergy e' w' (γ 3)) := by
            simpa using linearAttnLoss3D_eq_phi hp hq hN !₂[e', w', γ 3]
        _ < phi p q 0 := by linarith
  have hgt_ball : ∀ r > 0, ∃ γ₂ ∈ Metric.ball γ r,
      linearAttnLoss4D p q hp hq N γ < linearAttnLoss4D p q hp hq N γ₂ := fun r hr ↦ by
    let γ₂ : EuclideanSpace ℝ (Fin 4) := γ + (r / 2) • EuclideanSpace.single 2 1
    refine ⟨γ₂, Metric.mem_ball.mpr (by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, PiLp.norm_single, norm_one, mul_one,
        Real.norm_of_nonneg (half_pos hr).le]; linarith), ?_⟩
    rw [hval, ← phi_zero_eq_marginalEntropy hp hq, phi_def, optimalShift_zero hp hq,
      linearAttnLoss4D_eq_psi hp hq hN]
    have hc : γ₂ 0 = 0 ∧ γ₂ 2 = Real.log (p / q) + r / 2 := by
      simp [γ₂, hγ.1, hγ.2.2, EuclideanSpace.single]
    rw [hc.1, hc.2, linearAttnEnergy_zero_e, linearAttnShiftAbs_zero_e, zero_div, add_zero,
      sub_zero]
    have hmin := isMinOn_psi_optimalShift hp hq 0 (Set.mem_univ (Real.log (p / q) + r / 2))
    rw [optimalShift_zero hp hq] at hmin
    refine lt_of_le_of_ne hmin (Ne.symm fun heq ↦ ?_)
    have heq' := (psi_eq_optimalShift_iff hp hq 0 (Real.log (p / q) + r / 2)).mp
      (by rw [optimalShift_zero hp hq]; exact heq)
    rw [optimalShift_zero hp hq] at heq'; linarith
  exact ⟨hasGradientAt_linearAttnLoss4D_of_e_zero hp hq hN hγ.1 hγ.2.2,
    not_isLocalMin_of_ball_lt hlt_ball, not_isLocalMax_linearAttnLoss4D hp hq hN γ, hlt_ball,
    hgt_ball⟩

private lemma hasGradientAt_linearAttnLoss4D_of_ne {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {γ : EuclideanSpace ℝ (Fin 4)}
    (hne : 1 + γ 3 * γ 0 ^ 2 ≠ 0) :
    let E := linearAttnEnergy (γ 0) (γ 1) (γ 3)
    let B := γ 2 + linearAttnShiftAbs (γ 0) (γ 1) (γ 3) - E / 2
    let dE := piOne p q * (Real.sigmoid (E + B) - (1 - q))
    let dB := piZero p q * Real.sigmoid B + piOne p q * Real.sigmoid (E + B) - piOne p q
    let s := if 0 < 1 + γ 3 * γ 0 ^ 2 then (1 : ℝ) else -1
    HasGradientAt (linearAttnLoss4D p q hp hq N)
      !₂[(dE * (2 * (1 + 2 * γ 3 * γ 0 ^ 2) * (1 + 2 * γ 1 * |γ 1|)) +
          dB * (2 * s * γ 1 * |γ 1| * (1 + 2 * γ 3 * γ 0 ^ 2) -
            (1 + 2 * γ 3 * γ 0 ^ 2) * (1 + 2 * γ 1 * |γ 1|))) * γ 0,
        (dE * (4 * (1 + γ 3 * γ 0 ^ 2) * |γ 1|) +
          dB * (2 * s * (1 + γ 3 * γ 0 ^ 2) * |γ 1| -
            2 * (1 + γ 3 * γ 0 ^ 2) * |γ 1|)) * γ 0 ^ 2,
        dB,
        (dE * (1 + 2 * γ 1 * |γ 1|) +
          dB * (s * γ 1 * |γ 1| - (1 + 2 * γ 1 * |γ 1|) / 2)) * γ 0 ^ 4] γ := by
  intro E B dE dB s
  have hc : ∀ i : Fin 4, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ x i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) γ := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt
  have hsq0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0 ^ 2)
      ((2 * γ 0) • EuclideanSpace.proj (𝕜 := ℝ) 0) γ :=
    ((hc 0).pow 2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [pow_one])
  have hwabs : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 1 * |x 1|)
      ((2 * |γ 1|) • EuclideanSpace.proj (𝕜 := ℝ) 1) γ := by
    simpa [Function.comp_def, smul_smul, mul_comm] using
      (hasDerivAt_mul_abs' (γ 1)).comp_hasFDerivAt γ (hc 1)
  have h1a : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ 1 + x 3 * x 0 ^ 2)
      ((2 * γ 0 * γ 3) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (γ 0 ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) 3) γ :=
    ((hasFDerivAt_const (1 : ℝ) γ).add ((hc 3).mul hsq0)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp; ring)
  have hE_d : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ linearAttnEnergy (x 0) (x 1) (x 3))
      ((2 * γ 0 * (1 + 2 * γ 3 * γ 0 ^ 2) * (1 + 2 * γ 1 * |γ 1|)) •
          EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (4 * γ 0 ^ 2 * (1 + γ 3 * γ 0 ^ 2) * |γ 1|) • EuclideanSpace.proj (𝕜 := ℝ) 1 +
        (γ 0 ^ 4 * (1 + 2 * γ 1 * |γ 1|)) • EuclideanSpace.proj (𝕜 := ℝ) 3) γ := by
    have h2w : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ 1 + 2 * (x 1 * |x 1|))
        ((4 * |γ 1|) • EuclideanSpace.proj (𝕜 := ℝ) 1) γ :=
      ((hasFDerivAt_const (1 : ℝ) γ).add (hwabs.const_mul 2)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp; ring)
    refine (((hsq0.mul h1a).mul h2w).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [Pi.mul_apply]; rw [linearAttnEnergy_def]; ring)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [add_apply, smul_apply, Pi.mul_apply, EuclideanSpace.coe_proj, smul_eq_mul]; ring
  have hS_d : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) ↦
      linearAttnShiftAbs (x 0) (x 1) (x 3))
      ((2 * s * γ 0 * γ 1 * |γ 1| * (1 + 2 * γ 3 * γ 0 ^ 2)) •
          EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (2 * s * γ 0 ^ 2 * |γ 1| * (1 + γ 3 * γ 0 ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) 1 +
        (s * γ 0 ^ 4 * γ 1 * |γ 1|) • EuclideanSpace.proj (𝕜 := ℝ) 3) γ := by
    have hev : (fun x : EuclideanSpace ℝ (Fin 4) ↦
        s * ((x 0 ^ 2 * (x 1 * |x 1|)) * (1 + x 3 * x 0 ^ 2))) =ᶠ[𝓝 γ]
        fun x ↦ linearAttnShiftAbs (x 0) (x 1) (x 3) := by
      rcases lt_or_gt_of_ne hne with hn | hp'
      · filter_upwards [h1a.continuousAt.eventually (gt_mem_nhds hn)] with x hx
        have hs : s = -1 := by dsimp [s]; simp [hn.not_gt]
        rw [hs, linearAttnShiftAbs_def, abs_mul, abs_of_neg hx]; ring
      · filter_upwards [h1a.continuousAt.eventually (lt_mem_nhds hp')] with x hx
        have hs : s = 1 := by dsimp [s]; simp [hp']
        rw [hs, linearAttnShiftAbs_def, abs_mul, abs_of_pos hx]; ring
    exact ((((hsq0.mul hwabs).mul h1a).const_mul s).congr_of_eventuallyEq
      (hev.mono fun x hx ↦ by dsimp only [Pi.mul_apply]; exact hx.symm)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by
        simp only [add_apply, smul_apply, Pi.mul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
        ring)
  have hB_d : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) ↦
      x 2 + linearAttnShiftAbs (x 0) (x 1) (x 3) - linearAttnEnergy (x 0) (x 1) (x 3) / 2) _ γ :=
    (((hc 2).add hS_d).sub (hE_d.const_mul (1 / 2 : ℝ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
  have hcomp := (hasFDerivAt_psi_prod p q E B).comp γ (hE_d.prodMk hB_d)
  have hd_psi : deriv (psi p q E) B = dB := by
    have hstat := piZero_mul_p_add_piOne_mul_one_sub_q (add_pos hp.1 hq.1).ne'
    rw [deriv_psi_shift]; dsimp only [dB]; linear_combination -hstat
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
    dsimp only [Function.comp_def]; rw [linearAttnLoss4D_eq_psi hp hq hN])).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Fin.sum_univ_four, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.prod_apply, sub_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', EuclideanSpace.coe_proj, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, hd_psi]
  dsimp only [dE, dB, E, B]; ring

/-- Complete 4D critical-point classification: when `1 ≤ N` and `p + q ≠ 1`, the set of
Fréchet critical points `{γ | HasGradientAt (linearAttnLoss4D p q hp hq N) 0 γ}` equals
`attnGammaGlobalSet p q ∪ attnGammaLocalMinSet p q ∪ attnGammaSaddleSet p q` union
`attnGammaStationSet p q`. -/
theorem setOf_hasGradientAt_linearAttnLoss4D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q ≠ 1) {N : ℕ} (hN : 1 ≤ N) :
    {γ : EuclideanSpace ℝ (Fin 4) | HasGradientAt (linearAttnLoss4D p q hp hq N) 0 γ} =
      attnGammaGlobalSet p q ∪ attnGammaLocalMinSet p q ∪ attnGammaSaddleSet p q ∪
        attnGammaStationSet p q := by
  ext γ; rw [Set.mem_ofPred_eq]; constructor
  · intro hgrad
    set E := linearAttnEnergy (γ 0) (γ 1) (γ 3); set S := linearAttnShiftAbs (γ 0) (γ 1) (γ 3)
    set B := γ 2 + S - E / 2
    have hdir : ∀ dir : EuclideanSpace ℝ (Fin 4),
        HasDerivAt (fun t : ℝ ↦ linearAttnLoss4D p q hp hq N (γ + t • dir)) 0 0 := fun dir ↦ by
      have hline : HasDerivAt (fun t : ℝ ↦ γ + t • dir) dir 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dir).const_add γ
      have hfg : HasFDerivAt (linearAttnLoss4D p q hp hq N)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 4)) 0) (γ + (0 : ℝ) • dir) := by
        simpa using hgrad.hasFDerivAt
      simpa only [Function.comp_def, map_zero, zero_apply] using hfg.comp_hasDerivAt (0 : ℝ) hline
    have hB_eq : B = optimalShift p q E := by
      let d2 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 2 (1 : ℝ)
      have hb_d := hdir d2
      have heq : (fun t : ℝ ↦ linearAttnLoss4D p q hp hq N (γ + t • d2)) =
          fun t : ℝ ↦ psi p q E (B + t) := by
        ext t; rw [linearAttnLoss4D_eq_psi hp hq hN]
        have hc : (γ + t • d2) 0 = γ 0 ∧ (γ + t • d2) 1 = γ 1 ∧
            (γ + t • d2) 2 = γ 2 + t ∧ (γ + t • d2) 3 = γ 3 := by simp [d2, EuclideanSpace.single]
        rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]; congr 1; dsimp [E, S, B]; ring
      rw [heq] at hb_d
      have h0 : deriv (psi p q E) B = 0 := by
        have hcomp : HasDerivAt (fun t : ℝ ↦ psi p q E (B + t)) (deriv (psi p q E) B) 0 := by
          have hlin : HasDerivAt (fun t : ℝ ↦ B + t) 1 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).const_add B
          have hpsi : HasDerivAt (psi p q E) (deriv (psi p q E) B) (B + 0) := by
            rw [add_zero, deriv_psi_shift]; exact hasDerivAt_psi_shift p q E B
          simpa [Function.comp_def] using hpsi.comp (0 : ℝ) hlin
        exact hcomp.unique hb_d
      have hsm : StrictMono (deriv (psi p q E)) := fun x y hxy ↦ by
        rw [deriv_psi_shift, deriv_psi_shift]
        exact add_lt_add
          (mul_lt_mul_of_pos_left (sub_lt_sub_right (Real.sigmoid_strictMono hxy) p)
            (piZero_pos hp hq))
          (mul_lt_mul_of_pos_left
            (sub_lt_sub_right (Real.sigmoid_strictMono (by linarith : E + x < E + y)) (1 - q))
            (piOne_pos hp hq))
      exact hsm.injective (by rw [h0, deriv_psi_shift_optimalShift_eq_zero hp hq E])
    by_cases h1a : 1 + γ 3 * (γ 0) ^ 2 = 0
    · have he_ne : γ 0 ≠ 0 := fun h ↦ by rw [h] at h1a; norm_num at h1a
      have hE0 : E = 0 := by dsimp [E]; rw [linearAttnEnergy_def, h1a]; ring
      have hS0 : S = 0 := by dsimp [S]; rw [linearAttnShiftAbs_def, h1a]; simp
      have hb_log : γ 2 = Real.log (p / q) := by
        rw [hE0, optimalShift_zero hp hq] at hB_eq; dsimp [B] at hB_eq
        rw [hE0, hS0] at hB_eq; linarith
      set c := (γ 0) ^ 4 * (1 + 2 * γ 1 * |γ 1|); set k := (γ 0) ^ 4 * γ 1 * |γ 1|
      let d3 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 3 (1 : ℝ)
      let u : ℝ → ℝ × ℝ := fun t ↦ (t * c, Real.log (p / q) + |t| * k - t * c / 2)
      have ha_d : HasDerivAt (fun t : ℝ ↦ psi p q (u t).1 (u t).2) 0 0 := by
        convert hdir d3 using 1; ext t; rw [linearAttnLoss4D_eq_psi hp hq hN]
        have hc : (γ + t • d3) 0 = γ 0 ∧ (γ + t • d3) 1 = γ 1 ∧ (γ + t • d3) 2 = γ 2 ∧
            (γ + t • d3) 3 = γ 3 + t := by simp [d3, EuclideanSpace.single]
        rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hb_log, linearAttnEnergy_def,
          linearAttnShiftAbs_def,
          show 1 + (γ 3 + t) * (γ 0) ^ 2 = t * (γ 0) ^ 2 by linear_combination h1a]
        congr 1
        · dsimp [u, c]; ring
        · dsimp [u, c, k]; rw [show γ 1 * (t * γ 0 ^ 2) = t * (γ 1 * γ 0 ^ 2) by ring, abs_mul,
            abs_mul, abs_of_nonneg (sq_nonneg (γ 0))]; ring
      have hE_O : (fun t : ℝ ↦ (u t).1) =O[𝓝 0] fun t ↦ ‖t‖ :=
        Asymptotics.isBigO_iff.mpr ⟨|c|, Filter.Eventually.of_forall fun t ↦ by
          simp [u, Real.norm_eq_abs, mul_comm]⟩
      have hB_O : (fun t : ℝ ↦ (u t).2 - optimalShift p q 0) =O[𝓝 0] fun t ↦ ‖t‖ :=
        Asymptotics.isBigO_iff.mpr ⟨|k| + |c| / 2, Filter.Eventually.of_forall fun t ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, optimalShift_zero hp hq]
          dsimp [u]; rw [show Real.log (p / q) + |t| * k - t * c / 2 - Real.log (p / q) =
            |t| * k - t * c / 2 by ring]
          calc |(|t| * k - t * c / 2)| ≤ |(|t| * k)| + |t * c / 2| := abs_sub _ _
            _ = (|k| + |c| / 2) * |t| := by
                simp only [abs_mul, abs_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                ring
            _ = (|k| + |c| / 2) * |(|t|)| := by rw [abs_abs]⟩
      have hu_O : (fun t : ℝ ↦ u t - (0, optimalShift p q 0)) =O[𝓝 0] fun t ↦ ‖t‖ := by
        simpa [Prod.fst_sub, Prod.snd_sub, sub_zero] using isBigO_prod_of hE_O hB_O
      have hu_tend : Tendsto u (𝓝 0) (𝓝 (0, optimalShift p q 0)) := by
        simpa using (hu_O.trans_tendsto tendsto_norm_zero).add_const (0, optimalShift p q 0)
      have hsum_d :
          HasDerivAt (fun t : ℝ ↦ psi p q (u t).1 (u t).2) (deriv (phi p q) 0 * c) 0 := by
        rw [hasDerivAt_iff_isLittleO_nhds_zero]
        have hrem := ((hasFDerivAt_psi_at_zero hp hq).isLittleO.comp_tendsto hu_tend).trans_isBigO
          hu_O
        exact Asymptotics.isLittleO_norm_right.mp (hrem.congr_left (fun t ↦ by
          simp [u, optimalShift_zero hp hq]; ring))
      have hd_ne : deriv (phi p q) 0 ≠ 0 := by
        rw [deriv_phi_zero hp hq]
        exact mul_ne_zero (mul_ne_zero (piZero_pos hp hq).ne' (piOne_pos hp hq).ne')
          (sub_ne_zero.mpr hpq)
      have hw0 : 1 + 2 * γ 1 * |γ 1| = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp (hsum_d.unique ha_d)).resolve_left hd_ne)).resolve_left
          (pow_ne_zero 4 he_ne)
      exact Or.inr ⟨he_ne, h1a, hw0, hb_log⟩
    · have hgu := (hasGradientAt_linearAttnLoss4D_of_ne hp hq hN h1a).unique hgrad
      have hdB0 :
          piZero p q * Real.sigmoid B + piOne p q * Real.sigmoid (E + B) - piOne p q = 0 := by
        have hopt := deriv_psi_shift_optimalShift_eq_zero hp hq E
        have hstat := piZero_mul_p_add_piOne_mul_one_sub_q (add_pos hp.1 hq.1).ne'
        rw [← hB_eq, deriv_psi_shift] at hopt; linear_combination hopt + hstat
      have hdE_eq : piOne p q * (Real.sigmoid (E + B) - (1 - q)) = deriv (phi p q) E := by
        have hopt := deriv_psi_shift_optimalShift_eq_zero hp hq E
        rw [← hB_eq, deriv_psi_shift] at hopt; rw [deriv_phi hp hq E, ← hB_eq]; linarith
      have hg3 : deriv (phi p q) E * (1 + 2 * γ 1 * |γ 1|) * γ 0 ^ 4 = 0 := by
        have h := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 3) hgu
        change (_ * (1 + 2 * γ 1 * |γ 1|) + _ * _) * γ 0 ^ 4 = 0 at h
        rw [show piZero p q * Real.sigmoid B + piOne p q * Real.sigmoid (E + B) - piOne p q = 0
            from hdB0,
          show piOne p q * (Real.sigmoid (E + B) - (1 - q)) = deriv (phi p q) E from hdE_eq,
          zero_mul, add_zero] at h
        exact h
      have hg1 : deriv (phi p q) E * (4 * (1 + γ 3 * γ 0 ^ 2) * |γ 1|) * γ 0 ^ 2 = 0 := by
        have h := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 1) hgu
        change (_ * (4 * (1 + γ 3 * γ 0 ^ 2) * |γ 1|) + _ * _) * γ 0 ^ 2 = 0 at h
        rw [show piZero p q * Real.sigmoid B + piOne p q * Real.sigmoid (E + B) - piOne p q = 0
            from hdB0,
          show piOne p q * (Real.sigmoid (E + B) - (1 - q)) = deriv (phi p q) E from hdE_eq,
          zero_mul, add_zero] at h
        exact h
      by_cases hdphi : deriv (phi p q) E = 0
      · exact Or.inl (Or.inl (Or.inl ((attnGammaGlobalSet_optimalShift_eq hp hq (γ 0) (γ 1) (γ 2)
          (γ 3)).mpr ⟨hB_eq, (deriv_phi_eq_zero_iff hp hq E).mp hdphi⟩)))
      · by_cases he0 : γ 0 = 0
        · have hE0 : E = 0 := by dsimp [E]; rw [he0, linearAttnEnergy_zero_e]
          have hS0 : S = 0 := by dsimp [S]; rw [he0, linearAttnShiftAbs_zero_e]
          have hb_log : γ 2 = Real.log (p / q) := by
            rw [hE0, optimalShift_zero hp hq] at hB_eq; dsimp [B] at hB_eq
            rw [hE0, hS0] at hB_eq; linarith
          rcases lt_or_ge 0 ((p + q - 1) * (1 + 2 * γ 1 * |γ 1|)) with hpos | hle
          · exact Or.inl (Or.inl (Or.inr ⟨he0, hpos, hb_log⟩))
          · exact Or.inl (Or.inr ⟨he0, hle, hb_log⟩)
        · have hw0 : 1 + 2 * γ 1 * |γ 1| = 0 :=
            (mul_eq_zero.mp ((mul_eq_zero.mp hg3).resolve_right (pow_ne_zero 4 he0))).resolve_left
              hdphi
          have hw_ne : γ 1 ≠ 0 := by
            rw [(one_add_two_mul_abs_eq_zero_iff (γ 1)).mp hw0]
            exact (div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))).ne
          have h1a' : 1 + γ 3 * γ 0 ^ 2 = 0 := by
            have h0 := (mul_eq_zero.mp ((mul_eq_zero.mp hg1).resolve_right
              (pow_ne_zero 2 he0))).resolve_left hdphi
            rw [show 4 * (1 + γ 3 * γ 0 ^ 2) * |γ 1| =
              (4 * |γ 1|) * (1 + γ 3 * γ 0 ^ 2) by ring] at h0
            exact (mul_eq_zero.mp h0).resolve_left
              (mul_ne_zero (by norm_num) (abs_ne_zero.mpr hw_ne))
          exact False.elim (h1a h1a')
  · rintro (((h | h) | h) | h)
    · have h1a : 1 + γ 3 * (γ 0) ^ 2 ≠ 0 := fun hz ↦ by
        rw [attnGammaGlobalSet, Set.mem_ofPred_eq] at h
        have hE0 : linearAttnEnergy (γ 0) (γ 1) (γ 3) = 0 := by
          rw [linearAttnEnergy_def, hz]; ring
        rw [h.2] at hE0; exact eStar_ne_zero hp hq hpq hE0
      have hd := (hasGradientAt_linearAttnLoss4D_of_ne hp hq hN h1a).differentiableAt
      have hmin := ((isMinOn_linearAttnLoss4D_iff hp hq hN γ).mpr h).isLocalMin Filter.univ_mem
      rw [hasGradientAt_iff_hasFDerivAt, map_zero, ← hmin.hasFDerivAt_eq_zero hd.hasFDerivAt]
      exact hd.hasFDerivAt
    · have h1a : 1 + γ 3 * (γ 0) ^ 2 ≠ 0 := by rw [h.1]; norm_num
      have hd := (hasGradientAt_linearAttnLoss4D_of_ne hp hq hN h1a).differentiableAt
      rw [hasGradientAt_iff_hasFDerivAt, map_zero,
        ← (isLocalMin_of_mem_attnGammaLocalMinSet hp hq hN h).hasFDerivAt_eq_zero hd.hasFDerivAt]
      exact hd.hasFDerivAt
    · exact (saddle_of_mem_attnGammaSaddleSet hp hq hpq hN h).1
    · exact hasGradientAt_of_mem_attnGammaStationSet hp hq hN h

/-- Strict loss-value ordering on the 4D critical sets when `1 ≤ N` and `p + q ≠ 1`. -/
theorem linearAttnLoss4D_strict_ordering {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q ≠ 1) {N : ℕ} (hN : 1 ≤ N)
    {γStar γMin γSad γStat : EuclideanSpace ℝ (Fin 4)}
    (hStar : γStar ∈ attnGammaGlobalSet p q) (hMin : γMin ∈ attnGammaLocalMinSet p q)
    (hSad : γSad ∈ attnGammaSaddleSet p q) (hStat : γStat ∈ attnGammaStationSet p q) :
    entropyRate p q = linearAttnLoss4D p q hp hq N γStar ∧
      linearAttnLoss4D p q hp hq N γStar < linearAttnLoss4D p q hp hq N γMin ∧
      linearAttnLoss4D p q hp hq N γMin = linearAttnLoss4D p q hp hq N γSad ∧
      linearAttnLoss4D p q hp hq N γSad = linearAttnLoss4D p q hp hq N γStat ∧
      linearAttnLoss4D p q hp hq N γStat = marginalEntropy p q := by
  rw [linearAttnLoss4D_eq_entropyRate_of_mem_attnGammaGlobalSet hp hq hN hStar,
    linearAttnLoss4D_eq_marginalEntropy_of_mem_attnGammaLocalMinSet hp hq hN hMin,
    linearAttnLoss4D_eq_marginalEntropy_of_mem_attnGammaSaddleSet hp hq hN hSad,
    linearAttnLoss4D_eq_marginalEntropy_of_mem_attnGammaStationSet hp hq hN hStat]
  exact ⟨rfl, entropyRate_lt_marginalEntropy hp hq hpq, rfl, rfl, rfl⟩

/-- The 4D linear-attention loss reordered into `(b, e, w, a)` coordinates
(`u ↦ linearAttnLoss4D !₂[u 1, u 2, u 0, u 3]`). -/
noncomputable def linearAttnLoss4DReordered (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) (u : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  linearAttnLoss4D p q hp hq N !₂[u 1, u 2, u 0, u 3]

/-- Unfolding identity for `linearAttnLoss4DReordered`. -/
theorem linearAttnLoss4DReordered_def (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) (u : EuclideanSpace ℝ (Fin 4)) :
    linearAttnLoss4DReordered p q hp hq N u =
      linearAttnLoss4D p q hp hq N !₂[u 1, u 2, u 0, u 3] := rfl

private lemma hasGradientAt_linearAttnLoss4DReordered_of_pos {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N)
    {u : EuclideanSpace ℝ (Fin 4)} (hpos : 0 < 1 + u 3 * u 1 ^ 2) :
    let E := linearAttnEnergy (u 1) (u 2) (u 3)
    let B := u 0 + linearAttnShiftAbs (u 1) (u 2) (u 3) - E / 2
    let dE := piOne p q * (Real.sigmoid (E + B) - (1 - q))
    let dB := piZero p q * Real.sigmoid B + piOne p q * Real.sigmoid (E + B) - piOne p q
    HasGradientAt (linearAttnLoss4DReordered p q hp hq N)
      !₂[dB,
        (dE * (2 * (1 + 2 * u 3 * u 1 ^ 2) * (1 + 2 * u 2 * |u 2|)) -
          dB * (1 + 2 * u 3 * u 1 ^ 2)) * u 1,
        (dE * (4 * (1 + u 3 * u 1 ^ 2) * |u 2|)) * u 1 ^ 2,
        (dE * (1 + 2 * u 2 * |u 2|) - dB / 2) * u 1 ^ 4] u := by
  intro E B dE dB
  let P : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (Matrix.toEuclideanLin
      !![0, 1, 0, 0; 0, 0, 1, 0; 1, 0, 0, 0; 0, 0, 0, 1]).toContinuousLinearMap
  have hP : ∀ v : EuclideanSpace ℝ (Fin 4), P v = !₂[v 1, v 2, v 0, v 3] := fun v ↦ by
    ext i; fin_cases i <;> simp [P, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_four]
  have hf : linearAttnLoss4DReordered p q hp hq N = (linearAttnLoss4D p q hp hq N) ∘ P := by
    ext v; rw [linearAttnLoss4DReordered_def, Function.comp_apply, hP]
  have hPu : P u = !₂[u 1, u 2, u 0, u 3] := hP u
  have h0 : (P u) 0 = u 1 := by rw [hPu]; rfl
  have h1 : (P u) 1 = u 2 := by rw [hPu]; rfl
  have h2 : (P u) 2 = u 0 := by rw [hPu]; rfl
  have h3 : (P u) 3 = u 3 := by rw [hPu]; rfl
  have hposP : 0 < 1 + (P u) 3 * (P u) 0 ^ 2 := by rw [h3, h0]; exact hpos
  have hgrad := hasGradientAt_linearAttnLoss4D_of_ne hp hq hN hposP.ne'
  have hcomp := hgrad.hasFDerivAt.comp u P.hasFDerivAt
  rw [← hf] at hcomp; rw [hasGradientAt_iff_hasFDerivAt]
  have hs : (if 0 < 1 + u 3 * u 1 ^ 2 then (1 : ℝ) else -1) = 1 :=
    ite_eq_left_iff.mpr fun h ↦ (h hpos).elim
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_four,
    h0, h1, h2, h3, hP v, hs, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  dsimp only [E, B, dE, dB]; ring

/-- Hessian at `e = 0, b = log(p / q)` in `(b, e, w, a)` coordinates: on the neighborhood
`{u | 1 + u 3 * u 1 ^ 2 > 0}` around `!₂[Real.log (p / q), 0, w, a]`, the gradient of
`linearAttnLoss4DReordered` is Fréchet differentiable at `!₂[Real.log (p / q), 0, w, a]` for
all `w, a : ℝ`, with diagonal derivative
`π₀ π₁ diag(1, 2 (p + q - 1)(1 + 2 w |w|), 0, 0)`. -/
theorem hasFDerivAt_gradient_linearAttnLoss4DReordered {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (w a : ℝ) :
    HasFDerivAt (gradient (linearAttnLoss4DReordered p q hp hq N))
      (Matrix.toEuclideanLin ((piZero p q * piOne p q) •
        Matrix.diagonal ![1, 2 * (p + q - 1) * (1 + 2 * w * |w|), 0, 0])).toContinuousLinearMap
      !₂[Real.log (p / q), 0, w, a] := by
  set u₀ : EuclideanSpace ℝ (Fin 4) := !₂[Real.log (p / q), 0, w, a]
  let Efn : EuclideanSpace ℝ (Fin 4) → ℝ := fun u ↦ linearAttnEnergy (u 1) (u 2) (u 3)
  let Sfn : EuclideanSpace ℝ (Fin 4) → ℝ := fun u ↦ linearAttnShiftAbs (u 1) (u 2) (u 3)
  let Bfn : EuclideanSpace ℝ (Fin 4) → ℝ := fun u ↦ u 0 + Sfn u - Efn u / 2
  let dEfn : EuclideanSpace ℝ (Fin 4) → ℝ := fun u ↦
    piOne p q * (Real.sigmoid (Efn u + Bfn u) - (1 - q))
  let dBfn : EuclideanSpace ℝ (Fin 4) → ℝ := fun u ↦
    piZero p q * Real.sigmoid (Bfn u) + piOne p q * Real.sigmoid (Efn u + Bfn u) - piOne p q
  let g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun u ↦ WithLp.toLp 2 ![dBfn u,
    (dEfn u * (2 * (1 + 2 * u 3 * u 1 ^ 2) * (1 + 2 * u 2 * |u 2|)) -
      dBfn u * (1 + 2 * u 3 * u 1 ^ 2)) * u 1,
    (dEfn u * (4 * (1 + u 3 * u 1 ^ 2) * |u 2|)) * u 1 ^ 2,
    (dEfn u * (1 + 2 * u 2 * |u 2|) - dBfn u / 2) * u 1 ^ 4]
  have hc : ∀ i : Fin 4, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ x i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) u₀ := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt
  have h1a_cont : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ 1 + x 3 * x 1 ^ 2) u₀ := by
    fun_prop
  have hev_grad : gradient (linearAttnLoss4DReordered p q hp hq N) =ᶠ[𝓝 u₀] g := by
    filter_upwards [h1a_cont.eventually (lt_mem_nhds (show (0 : ℝ) < 1 + u₀ 3 * u₀ 1 ^ 2 by
      simp [u₀]))] with u hu
    rw [(hasGradientAt_linearAttnLoss4DReordered_of_pos hp hq hN hu).gradient]
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hev_grad
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  simp only [hasFDerivWithinAt_univ]
  have hu0 : u₀ 0 = Real.log (p / q) := rfl
  have hu1 : u₀ 1 = 0 := rfl
  have hu2 : u₀ 2 = w := rfl
  have hpq : p + q ≠ 0 := (add_pos hp.1 hq.1).ne'
  have hpi : piZero p q + piOne p q = 1 := piZero_add_piOne hpq
  have hsig : Real.sigmoid (Real.log (p / q)) = piOne p q := by
    rw [sigmoid_log_div_pos' hp.1 hq.1, piOne_def]
  have hsig' : Real.sigmoid (Real.log (p / q)) * (1 - Real.sigmoid (Real.log (p / q))) =
      piZero p q * piOne p q := by rw [hsig, one_sub_piOne hpq, mul_comm]
  have hE_diff : HasFDerivAt Efn (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) u₀ :=
    (hasFDerivAt_E_sq_zero' (by fun_prop : ContinuousAt (fun u : EuclideanSpace ℝ (Fin 4) ↦
      (1 + u 3 * u 1 ^ 2) * (1 + 2 * u 2 * |u 2|)) u₀) (hc 1) hu1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by dsimp [Efn]; rw [linearAttnEnergy_def]; ring)
  have hS_diff : HasFDerivAt Sfn (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) u₀ :=
    (hasFDerivAt_E_sq_zero' (by fun_prop : ContinuousAt (fun u : EuclideanSpace ℝ (Fin 4) ↦
      u 2 * |u 2 * (1 + u 3 * u 1 ^ 2)|) u₀) (hc 1) hu1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by dsimp [Sfn]; rw [linearAttnShiftAbs_def]; ring)
  have hB_diff : HasFDerivAt Bfn (EuclideanSpace.proj (𝕜 := ℝ) 0) u₀ :=
    (((hc 0).add hS_diff).sub (hE_diff.const_mul (1 / 2 : ℝ) |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by ring))).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)
  have hE0 : Efn u₀ = 0 := by dsimp [Efn]; rw [hu1, linearAttnEnergy_zero_e]
  have hS0 : Sfn u₀ = 0 := by dsimp [Sfn]; rw [hu1, linearAttnShiftAbs_zero_e]
  have hB0 : Bfn u₀ = Real.log (p / q) := by dsimp [Bfn]; rw [hE0, hS0, hu0]; ring
  have hsigB : HasFDerivAt (fun u ↦ Real.sigmoid (Bfn u))
      ((piZero p q * piOne p q) • EuclideanSpace.proj (𝕜 := ℝ) 0) u₀ := by
    have hs := (Real.hasDerivAt_sigmoid _).comp_hasFDerivAt u₀ hB_diff
    rwa [hB0, hsig'] at hs
  have hsigEB : HasFDerivAt (fun u ↦ Real.sigmoid (Efn u + Bfn u))
      ((piZero p q * piOne p q) • EuclideanSpace.proj (𝕜 := ℝ) 0) u₀ := by
    have hs := (Real.hasDerivAt_sigmoid _).comp_hasFDerivAt u₀ (hE_diff.add hB_diff)
    dsimp only [Pi.add_apply] at hs; rw [hE0, zero_add, hB0, hsig'] at hs
    exact hs.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  have hdiag : ∀ (d : Fin 4 → ℝ) (v : EuclideanSpace ℝ (Fin 4)) (i : Fin 4),
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 ↦ ℝ) i)
        ((Matrix.toEuclideanLin
          ((piZero p q * piOne p q) • Matrix.diagonal d)).toContinuousLinearMap v) =
        (piZero p q * piOne p q) * (d i * v i) := fun d v i ↦ by
    change ((Matrix.toEuclideanLin ((piZero p q * piOne p q) • Matrix.diagonal d)) v) i = _
    rw [Matrix.toLpLin_apply]; simp [Matrix.smul_mulVec, Matrix.mulVec_diagonal]
  have hdE_cont : ContinuousAt dEfn u₀ := (hsigEB.continuousAt.sub continuousAt_const).const_mul _
  have hdB_cont : ContinuousAt dBfn u₀ :=
    ((hsigB.continuousAt.const_mul _).add
      (hsigEB.continuousAt.const_mul _)).sub continuousAt_const
  intro i; fin_cases i
  · refine (((hsigB.const_mul (piZero p q)).add (hsigEB.const_mul (piOne p q))).sub_const
        (piOne p q)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [ContinuousLinearMap.comp_apply, hdiag, show (⟨0, by omega⟩ : Fin 4) = 0 from rfl]
    simp only [Matrix.cons_val_zero, add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
    linear_combination (piZero p q * piOne p q * v 0) * hpi
  · set c1 : EuclideanSpace ℝ (Fin 4) → ℝ := fun u ↦
      dEfn u * (2 * (1 + 2 * u 3 * u 1 ^ 2) * (1 + 2 * u 2 * |u 2|)) -
        dBfn u * (1 + 2 * u 3 * u 1 ^ 2)
    have hc1_cont : ContinuousAt c1 u₀ :=
      (hdE_cont.mul (by fun_prop)).sub (hdB_cont.mul (by fun_prop))
    have hc1_0 : c1 u₀ = 2 * piZero p q * piOne p q * (p + q - 1) * (1 + 2 * w * |w|) := by
      dsimp only [c1, dEfn, dBfn]; rw [hE0, zero_add, hB0, hsig, hu1, hu2]
      have h1 : piOne p q - (1 - q) = piZero p q * (p + q - 1) := by
        rw [piOne_def, piZero_def]; field_simp [hpq]; ring
      have h2 : piZero p q * piOne p q + piOne p q * piOne p q - piOne p q = 0 := by
        linear_combination piOne p q * hpi
      rw [h1, h2]; ring
    have h1 := hasFDerivAt_cont_mul_zero' hc1_cont (hc 1) hu1; rw [hc1_0] at h1
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [ContinuousLinearMap.comp_apply, hdiag, show (⟨1, by omega⟩ : Fin 4) = 1 from rfl]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, smul_apply, EuclideanSpace.coe_proj,
      smul_eq_mul]; ring
  · have hc2 : ContinuousAt (fun u : EuclideanSpace ℝ (Fin 4) ↦
        dEfn u * (4 * (1 + u 3 * u 1 ^ 2) * |u 2|)) u₀ := hdE_cont.mul (by fun_prop)
    refine (hasFDerivAt_E_sq_zero' hc2 (hc 1) hu1).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [ContinuousLinearMap.comp_apply, hdiag, show (⟨2, by omega⟩ : Fin 4) = 2 from rfl]
    have hval : ![1, 2 * (p + q - 1) * (1 + 2 * w * |w|), 0, 0] 2 = 0 := rfl
    rw [hval]; simp only [zero_apply, zero_mul, mul_zero]
  · have hc3 : ContinuousAt (fun u : EuclideanSpace ℝ (Fin 4) ↦
        (dEfn u * (1 + 2 * u 2 * |u 2|) - dBfn u / 2) * u 1 ^ 2) u₀ :=
      ((hdE_cont.mul (by fun_prop)).sub (hdB_cont.div_const 2)).mul ((hc 1).continuousAt.pow 2)
    refine ((hasFDerivAt_E_sq_zero' hc3 (hc 1) hu1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by
        dsimp [g]; ring)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [ContinuousLinearMap.comp_apply, hdiag, show (⟨3, by omega⟩ : Fin 4) = 3 from rfl]
    have hval : ![1, 2 * (p + q - 1) * (1 + 2 * w * |w|), 0, 0] 3 = 0 := rfl
    rw [hval]; simp only [zero_apply, zero_mul, mul_zero]

/-- Matrix representation of the `(b, e, w, a)` 4×4 Hessian of `linearAttnLoss4DReordered` at
`!₂[Real.log (p / q), 0, w, a]` for all `w, a : ℝ`. -/
theorem hessianMatrix_linearAttnLoss4DReordered {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (w a : ℝ) :
    Matrix.toEuclideanLin.symm
        (fderiv ℝ (gradient (linearAttnLoss4DReordered p q hp hq N))
          !₂[Real.log (p / q), 0, w, a]).toLinearMap =
      (piZero p q * piOne p q) •
        Matrix.diagonal ![1, 2 * (p + q - 1) * (1 + 2 * w * |w|), 0, 0] := by
  rw [(hasFDerivAt_gradient_linearAttnLoss4DReordered hp hq hN w a).fderiv]
  exact Matrix.toEuclideanLin.symm_apply_apply _

end Papers.arxiv_2406_03072
