module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Changxiao Cai, "Provable
   Acceleration for Diffusion Models under Minimal Assumptions", arXiv:2410.23285 (v3),
   https://arxiv.org/abs/2410.23285. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Learning rate schedule, clipping, and forward diffusion laws

Formalizes the accelerated DDPM learning rate schedule (`eq:learning-rate`, `eq:overline-alpha`),
step-size estimates (`lemma:step-size`), thresholding operator (`def:clip`), and forward Markov
chain marginal laws (`eq:forward`, `eq:forward-dist`, `eq:def-Xtau`) from `arXiv:2410.23285v3`.

## Main declarations

* `Papers.«arxiv-2410.23285».alphaBar`, `alpha`, `sigmaSq`: learning rate schedule and variance.
* `Papers.«arxiv-2410.23285».tau`, `tauMid`, `tauPrev`: continuous noise-level endpoints.
* `Papers.«arxiv-2410.23285».one_sub_alpha_le`, `one_sub_alpha_div_one_sub_alphaBar_le`,
  `one_sub_alphaBar_div_prev_le`, `one_sub_alpha_one_le`: step-size bounds of `lemma:step-size`.
* `Papers.«arxiv-2410.23285».one_sub_alphaBar_ge_half_rpow`: polynomial lower bound on
  `1 - \bar{\alpha}_t` (under `1 ≤ C₀`).
* `Papers.«arxiv-2410.23285».clip`: norm-thresholding operator `\mathrm{clip}_t`.
* `Papers.«arxiv-2410.23285».forwardStepKernel`, `forwardLaw`, `tildeLaw`,
  `forwardLaw_eq_tildeLaw`: forward diffusion Markov chain and marginal equivalence.
-/

public section

namespace Papers.arxiv_2410_23285

noncomputable section

open scoped Papers.arxiv_2410_23285
open MeasureTheory ProbabilityTheory

section ScheduleDefs

private def alphaBarAux (T : ℕ) (C₀ C₁ : ℝ) : ℕ → ℝ
  | 0 => (T : ℝ) ^ (-C₀)
  | k + 1 => let x := alphaBarAux T C₀ C₁ k; x + C₁ * (Real.log T / T) * x * (1 - x)

/-- Reverse-recursive cumulative learning-rate product `\bar{\alpha}_t` anchored at
`\bar{\alpha}_T = T^{-C_0}`. -/
def alphaBar (T : ℕ) (C₀ C₁ : ℝ) (t : ℕ) : ℝ := alphaBarAux T C₀ C₁ (T - t)
/-- Terminal value `\bar{\alpha}_T = T^{-C_0}`. -/
theorem alphaBar_top (T : ℕ) (C₀ C₁ : ℝ) : alphaBar T C₀ C₁ T = (T : ℝ) ^ (-C₀) := by
  simp [alphaBar, alphaBarAux]
/-- Reverse step relation `\bar{\alpha}_{t-1} = \bar{\alpha}_t + C_1 (\log T / T)
\bar{\alpha}_t (1 - \bar{\alpha}_t)` for `1 ≤ t ≤ T`. -/
theorem alphaBar_step {T : ℕ} (C₀ C₁ : ℝ) {t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : t ≤ T) :
    alphaBar T C₀ C₁ (t - 1) = alphaBar T C₀ C₁ t +
      C₁ * (Real.log T / T) * alphaBar T C₀ C₁ t * (1 - alphaBar T C₀ C₁ t) := by
  simp [alphaBar, show T - (t - 1) = (T - t) + 1 by omega, alphaBarAux]

private theorem alphaBar_of_ge {T : ℕ} (C₀ C₁ : ℝ) {t : ℕ} (ht : T ≤ t) :
    alphaBar T C₀ C₁ t = (T : ℝ) ^ (-C₀) := by
  simp [alphaBar, show T - t = 0 by omega, alphaBarAux]

/-- Single-step learning rate `\alpha_t` defined by `\alpha_1 = \bar{\alpha}_1` and
`\alpha_t = \bar{\alpha}_t / \bar{\alpha}_{t-1}` for `t ≥ 2`. -/
def alpha (T : ℕ) (C₀ C₁ : ℝ) (t : ℕ) : ℝ :=
  if t ≤ 1 then alphaBar T C₀ C₁ 1 else alphaBar T C₀ C₁ t / alphaBar T C₀ C₁ (t - 1)
/-- Unfolding equation for `alpha`. -/
theorem alpha_def (T : ℕ) (C₀ C₁ : ℝ) (t : ℕ) : alpha T C₀ C₁ t =
    if t ≤ 1 then alphaBar T C₀ C₁ 1 else alphaBar T C₀ C₁ t / alphaBar T C₀ C₁ (t - 1) := by
  rw [alpha]
/-- Evaluation of `alpha` at `t = 1`. -/
@[simp] theorem alpha_one (T : ℕ) (C₀ C₁ : ℝ) : alpha T C₀ C₁ 1 = alphaBar T C₀ C₁ 1 := by
  simp [alpha]
private lemma alpha_of_le_one (T : ℕ) (C₀ C₁ : ℝ) {t : ℕ} (ht : t ≤ 1) :
    alpha T C₀ C₁ t = alphaBar T C₀ C₁ 1 := by simp [alpha_def, ht]
/-- Evaluation of `alpha` for `t ≥ 2`. -/
theorem alpha_of_two_le (T : ℕ) (C₀ C₁ : ℝ) {t : ℕ} (ht : 2 ≤ t) :
    alpha T C₀ C₁ t = alphaBar T C₀ C₁ t / alphaBar T C₀ C₁ (t - 1) := by
  simp [alpha, show ¬ t ≤ 1 by omega]

/-- Noise variance `\sigma_t^2 = \alpha_t - (3 - 2\alpha_t)^{-1}` of the accelerated sampler. -/
def sigmaSq (T : ℕ) (C₀ C₁ : ℝ) (t : ℕ) : ℝ := alpha T C₀ C₁ t - (3 - 2 * alpha T C₀ C₁ t)⁻¹
/-- Unfolding equation for `sigmaSq`. -/
theorem sigmaSq_def (T : ℕ) (C₀ C₁ : ℝ) (t : ℕ) :
    sigmaSq T C₀ C₁ t = alpha T C₀ C₁ t - (3 - 2 * alpha T C₀ C₁ t)⁻¹ := by rw [sigmaSq]

/-- Continuous noise-level parameter `\tau_t = 1 - \bar{\alpha}_t`. -/
def tau (T : ℕ) (C₀ C₁ : ℝ) (t : ℕ) : ℝ := 1 - alphaBar T C₀ C₁ t
/-- Unfolding equation for `tau`. -/
theorem tau_def (T : ℕ) (C₀ C₁ : ℝ) (t : ℕ) :
    tau T C₀ C₁ t = 1 - alphaBar T C₀ C₁ t := by rw [tau]

/-- Intermediate noise-level parameter `\tau_t^{\mathrm{mid}} = 1 - \bar{\alpha}_{t-1}`. -/
def tauMid (T : ℕ) (C₀ C₁ : ℝ) (t : ℕ) : ℝ := 1 - alphaBar T C₀ C₁ (t - 1)
/-- Unfolding equation for `tauMid`. -/
theorem tauMid_def (T : ℕ) (C₀ C₁ : ℝ) (t : ℕ) :
    tauMid T C₀ C₁ t = 1 - alphaBar T C₀ C₁ (t - 1) := by rw [tauMid]

/-- Preceding noise-level parameter `\tau_{t-1} = 1 - \bar{\alpha}_t (3 - 2 \alpha_t)`. -/
def tauPrev (T : ℕ) (C₀ C₁ : ℝ) (t : ℕ) : ℝ :=
  1 - alphaBar T C₀ C₁ t * (3 - 2 * alpha T C₀ C₁ t)
/-- Unfolding equation for `tauPrev`. -/
theorem tauPrev_def (T : ℕ) (C₀ C₁ : ℝ) (t : ℕ) :
    tauPrev T C₀ C₁ t = 1 - alphaBar T C₀ C₁ t * (3 - 2 * alpha T C₀ C₁ t) := by rw [tauPrev]

end ScheduleDefs

section ScheduleBounds

private lemma step_const_pos {T : ℕ} {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀)
    (hC₁ : 8 * C₀ + 8 ≤ C₁) : 0 < C₁ * Real.log T / T :=
  div_pos (mul_pos (by linarith) (Real.log_pos (by exact_mod_cast (by omega : 1 < T))))
    (by positivity)

private lemma rpow_neg_le_two_pow {T : ℕ} {a b : ℝ} (hT : 2 ≤ T) (ha : a ≤ -b) (hb : 0 ≤ b) :
    (T : ℝ) ^ a ≤ (2 : ℝ) ^ (-b) :=
  (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ T)) ha).trans
    (Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hT) (by linarith))

private lemma alphaBarAux_succ_eq (T : ℕ) (C₀ C₁ : ℝ) (k : ℕ) : alphaBarAux T C₀ C₁ (k + 1) =
    alphaBarAux T C₀ C₁ k * (1 + (C₁ * Real.log T / T) * (1 - alphaBarAux T C₀ C₁ k)) := by
  simp only [alphaBarAux]; rw [← mul_div_assoc]; ring

private lemma one_sub_alphaBarAux_succ (T : ℕ) (C₀ C₁ : ℝ) (k : ℕ) :
    1 - alphaBarAux T C₀ C₁ (k + 1) = (1 - alphaBarAux T C₀ C₁ k) *
      (1 - (C₁ * Real.log T / T) * alphaBarAux T C₀ C₁ k) := by
  simp only [alphaBarAux]; rw [← mul_div_assoc]; ring

private lemma alphaBar_step_mul {T : ℕ} (C₀ C₁ : ℝ) {t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : t ≤ T) :
    alphaBar T C₀ C₁ (t - 1) = alphaBar T C₀ C₁ t *
      (1 + C₁ * Real.log T / T * (1 - alphaBar T C₀ C₁ t)) := by
  have h := alphaBar_step C₀ C₁ ht₁ ht₂; rw [← mul_div_assoc] at h; rw [h]; ring

section
variable {T : ℕ} {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
  (hStep : C₁ * Real.log T / T ≤ 1 / 2)
include hT hC₀ hC₁ hStep

private lemma alphaBarAux_mem_Ioo (k : ℕ) :
    0 < alphaBarAux T C₀ C₁ k ∧ alphaBarAux T C₀ C₁ k < 1 := by
  have hc := step_const_pos hT hC₀ hC₁
  induction k with
  | zero => exact ⟨Real.rpow_pos_of_pos (by positivity) _,
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < T)) (by linarith)⟩
  | succ k ih =>
    rcases ih with ⟨hx0, hx1⟩
    have hpos : 0 < 1 - alphaBarAux T C₀ C₁ (k + 1) := by
      rw [one_sub_alphaBarAux_succ]; exact mul_pos (sub_pos.mpr hx1) (by nlinarith)
    rw [alphaBarAux_succ_eq]
    exact ⟨mul_pos hx0 (by nlinarith), by rw [← alphaBarAux_succ_eq]; linarith⟩

private lemma alphaBarAux_strictMono : StrictMono (alphaBarAux T C₀ C₁) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hc := step_const_pos hT hC₀ hC₁
  rcases alphaBarAux_mem_Ioo hT hC₀ hC₁ hStep k with ⟨hx0, hx1⟩
  rw [alphaBarAux_succ_eq]; exact lt_mul_of_one_lt_right hx0 (by nlinarith)

/-- Positivity of `\bar{\alpha}_t` for all `t`. -/
theorem alphaBar_pos (t : ℕ) : 0 < alphaBar T C₀ C₁ t :=
  (alphaBarAux_mem_Ioo hT hC₀ hC₁ hStep (T - t)).1
/-- Strict upper bound `\bar{\alpha}_t < 1` for all `t`. -/
theorem alphaBar_lt_one (t : ℕ) : alphaBar T C₀ C₁ t < 1 :=
  (alphaBarAux_mem_Ioo hT hC₀ hC₁ hStep (T - t)).2
/-- Antitonicity of `\bar{\alpha}_t` in `t`. -/
theorem alphaBar_antitone : Antitone (alphaBar T C₀ C₁) := fun _ _ hab ↦
  (alphaBarAux_strictMono hT hC₀ hC₁ hStep).monotone (Nat.sub_le_sub_left hab T)
/-- Strict backward monotonicity `\bar{\alpha}_t < \bar{\alpha}_{t-1}` for `2 ≤ t ≤ T`. -/
theorem alphaBar_strictAnti {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T) :
    alphaBar T C₀ C₁ t < alphaBar T C₀ C₁ (t - 1) :=
  alphaBarAux_strictMono hT hC₀ hC₁ hStep (by omega)

/-- Cumulative product identity `\prod_{k=1}^t \alpha_k = \bar{\alpha}_t` for `1 ≤ t ≤ T`. -/
theorem prod_alpha_eq_alphaBar {t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : t ≤ T) :
    ∏ k ∈ Finset.Icc 1 t, alpha T C₀ C₁ k = alphaBar T C₀ C₁ t := by
  induction t with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le ht₁ with h0 | hn
    · obtain rfl : n = 0 := by omega
      simp
    · rw [Finset.prod_Icc_succ_top (by omega), ih (by omega) (by omega),
        alpha_of_two_le T C₀ C₁ (by omega : 2 ≤ n + 1), Nat.add_sub_cancel]
      exact mul_div_cancel₀ _ (alphaBar_pos hT hC₀ hC₁ hStep n).ne'

/-- Lower bound `\bar{\alpha}_{\lfloor T/2 \rfloor} ≥ 1/2`. -/
theorem alphaBar_half_ge_half : 1 / 2 ≤ alphaBar T C₀ C₁ (T / 2) := by
  by_contra hlt; push Not at hlt
  have hc_pos := step_const_pos hT hC₀ hC₁; set c := C₁ * Real.log T / T
  have hstep_pow : ∀ j ≤ T - T / 2,
      (T : ℝ) ^ (-C₀) * (1 + c / 2) ^ j ≤ alphaBarAux T C₀ C₁ j := by
    intro j hj; induction j with
    | zero => simp [alphaBarAux]
    | succ m ihm =>
      have hm_lt := lt_of_le_of_lt ((alphaBarAux_strictMono hT hC₀ hC₁ hStep).monotone
        (by omega : m ≤ T - T / 2)) hlt
      have hx_pos := (alphaBarAux_mem_Ioo hT hC₀ hC₁ hStep m).1
      rw [alphaBarAux_succ_eq, pow_succ, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (ihm (by omega)) (by dsimp [c]; linarith)).trans
        (mul_le_mul_of_nonneg_left (by dsimp [c]; nlinarith) hx_pos.le)
  have hc12 : 0 < 1 + c / 2 := by dsimp [c]; linarith
  have h2 : (1 + c / 2)⁻¹ ≤ 1 - (2 / 5 : ℝ) * c := by
    rw [inv_le_iff_one_le_mul₀ hc12]; dsimp [c]; nlinarith
  have hlog : (2 / 5 : ℝ) * c ≤ Real.log (1 + c / 2) := by
    linarith [Real.one_sub_inv_le_log_of_pos hc12]
  have hT_half : (T : ℝ) / 2 ≤ ((T - T / 2 : ℕ) : ℝ) := by
    have : (T : ℝ) ≤ 2 * ((T - T / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : T ≤ 2 * (T - T / 2))
    linarith
  have hrpow_le : (T : ℝ) ^ (C₁ / 5) ≤ (1 + c / 2) ^ (T - T / 2) := by
    rw [Real.rpow_def_of_pos (by positivity), mul_comm (Real.log T),
      show (C₁ / 5) * Real.log T = ((T : ℝ) / 2) * ((2 / 5 : ℝ) * c) by dsimp [c]; field_simp]
    exact (Real.exp_le_exp.mpr (mul_le_mul hT_half hlog (by dsimp [c]; positivity)
      (by positivity))).trans_eq (by rw [Real.exp_nat_mul, Real.exp_log hc12])
  have hT_ge : (2 : ℝ) ≤ (T : ℝ) ^ (C₁ / 5 - C₀) := (by exact_mod_cast hT : (2 : ℝ) ≤ T).trans
    ((Real.rpow_one _).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ T)) (by linarith)))
  have hle : (T : ℝ) ^ (C₁ / 5 - C₀) ≤ alphaBar T C₀ C₁ (T / 2) := by
    rw [show C₁ / 5 - C₀ = -C₀ + C₁ / 5 by ring, Real.rpow_add (by positivity), alphaBar]
    exact (mul_le_mul_of_nonneg_left hrpow_le (by positivity)).trans (hstep_pow _ le_rfl)
  linarith

/-- Fourth item (`eq:alpha-1-lb`) of `lemma:step-size`: `1 - \alpha_1 ≤ T^{-C_1 / 4}`. -/
theorem one_sub_alpha_one_le : 1 - alpha T C₀ C₁ 1 ≤ (T : ℝ) ^ (-C₁ / 4) := by
  rw [alpha_one]; have hc_pos := step_const_pos hT hC₀ hC₁
  set c := C₁ * Real.log T / T; set k₀ := T - T / 2
  have h_half : 1 / 2 ≤ alphaBarAux T C₀ C₁ k₀ := alphaBar_half_ge_half hT hC₀ hC₁ hStep
  have h_pow : ∀ j, 1 - alphaBarAux T C₀ C₁ (k₀ + j) ≤
      (1 - alphaBarAux T C₀ C₁ k₀) * (1 - c / 2) ^ j := by
    intro j; induction j with
    | zero => simp
    | succ m ihm =>
      have hm_ge := h_half.trans
        ((alphaBarAux_strictMono hT hC₀ hC₁ hStep).monotone (Nat.le_add_right k₀ m))
      have h1_lt := (alphaBarAux_mem_Ioo hT hC₀ hC₁ hStep (k₀ + m)).2
      rw [show k₀ + (m + 1) = (k₀ + m) + 1 by omega, one_sub_alphaBarAux_succ,
        pow_succ, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_left (by dsimp [c]; nlinarith) (by linarith)).trans
        (mul_le_mul_of_nonneg_right ihm (by dsimp [c]; linarith))
  have hc2_nn : 0 ≤ 1 - c / 2 := by dsimp [c]; linarith
  have hc2_exp : 1 - c / 2 ≤ Real.exp (-c / 2) := by linarith [Real.add_one_le_exp (-c / 2)]
  have h1 : 1 - alphaBar T C₀ C₁ 1 ≤ (1 / 2) * (1 - c / 2) ^ (T / 2 - 1) := by
    have h := h_pow (T / 2 - 1); rw [show k₀ + (T / 2 - 1) = T - 1 by omega] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hc2_nn _))
  have hexp : (1 - c / 2) ^ (T / 2 - 1) ≤ Real.exp (-((T / 2 - 1 : ℕ) : ℝ) * (c / 2)) := by
    have h := pow_le_pow_left₀ hc2_nn hc2_exp (T / 2 - 1)
    rwa [← Real.exp_nat_mul, show ((T / 2 - 1 : ℕ) : ℝ) * (-c / 2) =
      -((T / 2 - 1 : ℕ) : ℝ) * (c / 2) by ring] at h
  have hn_lb : (T : ℝ) / 2 - 3 / 2 ≤ ((T / 2 - 1 : ℕ) : ℝ) := by
    have : (T : ℝ) ≤ 2 * ((T / 2 - 1 : ℕ) : ℝ) + 3 := by
      exact_mod_cast (by omega : T ≤ 2 * (T / 2 - 1) + 3)
    linarith
  have hmul_c := mul_le_mul_of_nonneg_right hn_lb (show 0 ≤ c / 2 by dsimp [c]; linarith)
  have hsplit : ((T : ℝ) / 2 - 3 / 2) * (c / 2) = C₁ * Real.log T / 4 - (3 / 4) * c := by
    dsimp [c]; field_simp; ring
  have harg : -(Real.log 2 + ((T / 2 - 1 : ℕ) : ℝ) * (c / 2)) ≤ (-C₁ / 4) * Real.log T := by
    have hlog2 := Real.log_two_gt_d9; dsimp [c] at hmul_c hsplit ⊢; linarith
  have hhalf_exp : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hmul := h1.trans (mul_le_mul_of_nonneg_left hexp (by norm_num))
  rw [hhalf_exp, ← Real.exp_add, show -Real.log 2 + -((T / 2 - 1 : ℕ) : ℝ) * (c / 2) =
    -(Real.log 2 + ((T / 2 - 1 : ℕ) : ℝ) * (c / 2)) by ring] at hmul
  exact hmul.trans ((Real.exp_le_exp.mpr harg).trans_eq
    (by rw [Real.rpow_def_of_pos (by positivity), mul_comm]))

/-- Second item (`eq:1-alpha-1-olalpha`) of `lemma:step-size`:
`(1 - \alpha_t) / (1 - \bar{\alpha}_t) ≤ C_1 \log T / T` for `t ≥ 2`. -/
theorem one_sub_alpha_div_one_sub_alphaBar_le {t : ℕ} (ht : 2 ≤ t) :
    (1 - alpha T C₀ C₁ t) / (1 - alphaBar T C₀ C₁ t) ≤ C₁ * Real.log T / T := by
  have hc_pos := step_const_pos hT hC₀ hC₁; rw [alpha_of_two_le T C₀ C₁ ht]
  by_cases htT : t ≤ T
  · have hbar_pos := alphaBar_pos hT hC₀ hC₁ hStep t
    have hbar_lt := alphaBar_lt_one hT hC₀ hC₁ hStep t
    have hden_pos : 0 < 1 + C₁ * Real.log T / T * (1 - alphaBar T C₀ C₁ t) := by
      nlinarith [mul_pos hc_pos (sub_pos.mpr hbar_lt)]
    have hdiv : (1 - alphaBar T C₀ C₁ t / alphaBar T C₀ C₁ (t - 1)) / (1 - alphaBar T C₀ C₁ t) =
        (C₁ * Real.log T / T) / (1 + C₁ * Real.log T / T * (1 - alphaBar T C₀ C₁ t)) := by
      rw [alphaBar_step_mul C₀ C₁ (by omega : 1 ≤ t) htT, div_mul_eq_div_div,
        div_self hbar_pos.ne', one_div, div_eq_div_iff (sub_pos.mpr hbar_lt).ne' hden_pos.ne',
        sub_mul, one_mul, inv_mul_cancel₀ hden_pos.ne']; ring
    rw [hdiv]; exact div_le_self hc_pos.le (by linarith [mul_pos hc_pos (sub_pos.mpr hbar_lt)])
  · rw [alphaBar_of_ge C₀ C₁ (by omega), alphaBar_of_ge C₀ C₁ (by omega),
      div_self (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < T) _).ne', sub_self, zero_div]
    exact hc_pos.le

/-- First item (`eq:alpha-t-lb`) of `lemma:step-size`: `1 - \alpha_t ≤ C_1 \log T / T`. -/
theorem one_sub_alpha_le (t : ℕ) : 1 - alpha T C₀ C₁ t ≤ C₁ * Real.log T / T := by
  by_cases ht : t ≤ 1
  · rw [alpha_of_le_one T C₀ C₁ ht, ← alpha_one T C₀ C₁]
    have hT_pos : (0 : ℝ) < T := by positivity
    have h2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
    have hlog_ge : (1 / 2 : ℝ) ≤ Real.log T := by
      linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) h2]
    have hmul : (1 : ℝ) ≤ C₁ * Real.log T * T := by
      have h8 : (8 : ℝ) ≤ C₁ := by linarith
      exact le_trans (by norm_num) (mul_le_mul (mul_le_mul h8 hlog_ge (by norm_num) (by positivity))
        h2 (by norm_num) (by positivity))
    have hinv : (T : ℝ) ^ (-2 : ℝ) ≤ C₁ * Real.log T / T := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hT_pos.le, Real.rpow_natCast,
        ← one_div, div_le_div_iff₀ (pow_pos hT_pos 2) hT_pos]; nlinarith
    exact (one_sub_alpha_one_le hT hC₀ hC₁ hStep).trans
      ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ T))
        (by linarith)).trans hinv)
  · have hq := one_sub_alpha_div_one_sub_alphaBar_le hT hC₀ hC₁ hStep (by omega : 2 ≤ t)
    have hsub_pos : 0 < 1 - alphaBar T C₀ C₁ t := sub_pos.mpr (alphaBar_lt_one hT hC₀ hC₁ hStep t)
    have hbar_pos := alphaBar_pos hT hC₀ hC₁ hStep t
    have hc_pos := step_const_pos hT hC₀ hC₁
    rw [div_le_iff₀ hsub_pos] at hq; nlinarith

/-- Third item (`eq:1-olalpha-O1`) of `lemma:step-size`:
`(1 - \bar{\alpha}_t) / (1 - \bar{\alpha}_{t-1}) ≤ 1 + 2 C_1 \log T / T`. -/
theorem one_sub_alphaBar_div_prev_le (t : ℕ) :
    (1 - alphaBar T C₀ C₁ t) / (1 - alphaBar T C₀ C₁ (t - 1)) ≤ 1 + 2 * C₁ * Real.log T / T := by
  have hc_pos := step_const_pos hT hC₀ hC₁
  have hrhs : 1 ≤ 1 + 2 * C₁ * Real.log T / T := by
    have : 0 ≤ 2 * (C₁ * Real.log T / T) := by linarith
    linarith [show 2 * C₁ * Real.log T / T = 2 * (C₁ * Real.log T / T) by ring]
  by_cases ht0 : t = 0
  · subst ht0
    rw [Nat.zero_sub, div_self (sub_pos.mpr (alphaBar_lt_one hT hC₀ hC₁ hStep 0)).ne']; exact hrhs
  · by_cases htT : t ≤ T
    · have hstep := alphaBar_step C₀ C₁ (by omega : 1 ≤ t) htT; rw [← mul_div_assoc] at hstep
      have hbar_pos := alphaBar_pos hT hC₀ hC₁ hStep t
      have hbar_lt := alphaBar_lt_one hT hC₀ hC₁ hStep t
      have h1 : 1 - alphaBar T C₀ C₁ (t - 1) =
          (1 - alphaBar T C₀ C₁ t) * (1 - C₁ * Real.log T / T * alphaBar T C₀ C₁ t) := by
        rw [hstep]; ring
      have hcx_nonneg := mul_nonneg hc_pos.le hbar_pos.le
      have hcx_le : C₁ * Real.log T / T * alphaBar T C₀ C₁ t ≤ 1 / 2 := by nlinarith
      rw [h1, div_mul_cancel_left₀ (sub_pos.mpr hbar_lt).ne']
      have hinv : (1 - C₁ * Real.log T / T * alphaBar T C₀ C₁ t)⁻¹ ≤
          1 + 2 * (C₁ * Real.log T / T * alphaBar T C₀ C₁ t) := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
      have hbd : 2 * (C₁ * Real.log T / T * alphaBar T C₀ C₁ t) ≤ 2 * C₁ * Real.log T / T := by
        rw [show 2 * C₁ * Real.log T / T = 2 * (C₁ * Real.log T / T) by ring]; nlinarith
      linarith
    · rw [alphaBar_of_ge C₀ C₁ (by omega), alphaBar_of_ge C₀ C₁ (by omega), div_self]
      · exact hrhs
      · rw [← alphaBar_top T C₀ C₁]; exact (sub_pos.mpr (alphaBar_lt_one hT hC₀ hC₁ hStep T)).ne'

/-- Sharp lower bound `2 / 3 ≤ \alpha_t` for all `t`. -/
theorem alpha_two_thirds_le (t : ℕ) : 2 / 3 ≤ alpha T C₀ C₁ t := by
  by_cases ht1 : t ≤ 1
  · rw [alpha_of_le_one T C₀ C₁ ht1, ← alpha_one T C₀ C₁]
    have h1 := one_sub_alpha_one_le hT hC₀ hC₁ hStep
    have hpow := rpow_neg_le_two_pow hT (show -C₁ / 4 ≤ -(2 : ℝ) by linarith) (by norm_num)
    norm_num at hpow; linarith
  · by_cases htT : t ≤ T
    · have hc_pos := step_const_pos hT hC₀ hC₁
      have hbar_pos := alphaBar_pos hT hC₀ hC₁ hStep t
      have hbar_lt := alphaBar_lt_one hT hC₀ hC₁ hStep t
      rw [alpha_of_two_le T C₀ C₁ (by omega : 2 ≤ t),
        alphaBar_step_mul C₀ C₁ (by omega : 1 ≤ t) htT, div_mul_eq_div_div,
        div_self hbar_pos.ne', one_div, le_inv_comm₀ (by norm_num) (by nlinarith)]
      nlinarith
    · rw [alpha_of_two_le T C₀ C₁ (by omega : 2 ≤ t), alphaBar_of_ge C₀ C₁ (by omega),
        alphaBar_of_ge C₀ C₁ (by omega),
        div_self (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < T) _).ne']; norm_num

/-- Strict lower bound `1 / 2 < \alpha_t` for all `t`. -/
theorem alpha_gt_half (t : ℕ) : 1 / 2 < alpha T C₀ C₁ t := by
  linarith [alpha_two_thirds_le hT hC₀ hC₁ hStep t]

/-- Upper bound `\alpha_t ≤ 1` for all `t`. -/
theorem alpha_le_one (t : ℕ) : alpha T C₀ C₁ t ≤ 1 := by
  by_cases ht : t ≤ 1
  · rw [alpha_of_le_one T C₀ C₁ ht]; exact (alphaBar_lt_one hT hC₀ hC₁ hStep 1).le
  · rw [alpha_of_two_le T C₀ C₁ (by omega : 2 ≤ t)]
    exact div_le_one_of_le₀ (alphaBar_antitone hT hC₀ hC₁ hStep (Nat.sub_le t 1))
      (alphaBar_pos hT hC₀ hC₁ hStep (t - 1)).le

/-- Strict upper bound `\alpha_t < 1` for `t ≤ T`. -/
theorem alpha_lt_one {t : ℕ} (ht : t ≤ T) : alpha T C₀ C₁ t < 1 := by
  by_cases ht1 : t ≤ 1
  · rw [alpha_of_le_one T C₀ C₁ ht1]; exact alphaBar_lt_one hT hC₀ hC₁ hStep 1
  · rw [alpha_of_two_le T C₀ C₁ (by omega : 2 ≤ t)]
    exact (div_lt_one (alphaBar_pos hT hC₀ hC₁ hStep (t - 1))).mpr
      (alphaBar_strictAnti hT hC₀ hC₁ hStep (by omega : 2 ≤ t) ht)

/-- Factored identity for `sigmaSq` under schedule assumptions. -/
theorem sigmaSq_eq (t : ℕ) : sigmaSq T C₀ C₁ t =
    (1 - alpha T C₀ C₁ t) * (2 * alpha T C₀ C₁ t - 1) / (3 - 2 * alpha T C₀ C₁ t) := by
  have hne : 3 - 2 * alpha T C₀ C₁ t ≠ 0 := by linarith [alpha_le_one hT hC₀ hC₁ hStep t]
  rw [sigmaSq_def, eq_div_iff hne, sub_mul, inv_mul_cancel₀ hne]; ring

/-- Strict positivity `0 < \sigma_t^2` for `t ≤ T`. -/
theorem sigmaSq_pos {t : ℕ} (ht : t ≤ T) : 0 < sigmaSq T C₀ C₁ t := by
  rw [sigmaSq_eq hT hC₀ hC₁ hStep t]
  have h1 := alpha_gt_half hT hC₀ hC₁ hStep t; have h2 := alpha_lt_one hT hC₀ hC₁ hStep ht
  exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)

/-- Lower bound `(1 / 5) * (1 - \alpha_t) ≤ \sigma_t^2`. -/
theorem sigmaSq_ge_fifth_one_sub_alpha (t : ℕ) :
    (1 / 5) * (1 - alpha T C₀ C₁ t) ≤ sigmaSq T C₀ C₁ t := by
  rw [sigmaSq_eq hT hC₀ hC₁ hStep t, mul_div_assoc, mul_comm (1 / 5 : ℝ)]
  have h23 := alpha_two_thirds_le hT hC₀ hC₁ hStep t
  have hle := alpha_le_one hT hC₀ hC₁ hStep t
  exact mul_le_mul_of_nonneg_left (by rw [le_div_iff₀ (by linarith)]; linarith) (by linarith)

/-- Strict upper bound `\sigma_t^2 < 1 - \alpha_t` for `t ≤ T`. -/
theorem sigmaSq_lt_one_sub_alpha {t : ℕ} (ht : t ≤ T) :
    sigmaSq T C₀ C₁ t < 1 - alpha T C₀ C₁ t := by
  rw [sigmaSq_eq hT hC₀ hC₁ hStep t, mul_div_assoc]
  have hlt := alpha_lt_one hT hC₀ hC₁ hStep ht
  exact mul_lt_of_lt_one_right (by linarith) (by rw [div_lt_one (by linarith)]; linarith)

/-- Bound `(1 - \alpha_t)^2 / (2 \sigma_t^2) ≤ (5 / 2) (1 - \alpha_t)`. -/
theorem one_sub_alpha_sq_div_two_sigmaSq_le (t : ℕ) :
    (1 - alpha T C₀ C₁ t) ^ 2 / (2 * sigmaSq T C₀ C₁ t) ≤ (5 / 2) * (1 - alpha T C₀ C₁ t) := by
  by_cases ht : t ≤ T
  · have hs_pos := sigmaSq_pos hT hC₀ hC₁ hStep ht
    have hlow := sigmaSq_ge_fifth_one_sub_alpha hT hC₀ hC₁ hStep t
    have hsub_pos : 0 < 1 - alpha T C₀ C₁ t := sub_pos.mpr (alpha_lt_one hT hC₀ hC₁ hStep ht)
    rw [div_le_iff₀ (by positivity)]; nlinarith
  · rw [alpha_of_two_le T C₀ C₁ (by omega : 2 ≤ t),
      alphaBar_of_ge C₀ C₁ (by omega), alphaBar_of_ge C₀ C₁ (by omega)]
    simp [div_self (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < T) _).ne']

/-- Polynomial lower bound `(1 - T^{-C_0}) T^{-2 C_1} ≤ 1 - \bar{\alpha}_t`. -/
theorem one_sub_alphaBar_ge_mul_rpow (t : ℕ) :
    (1 - (T : ℝ) ^ (-C₀)) * (T : ℝ) ^ (-2 * C₁) ≤ 1 - alphaBar T C₀ C₁ t := by
  have hc_pos := step_const_pos hT hC₀ hC₁; set c := C₁ * Real.log T / T
  have h_pow : ∀ k, (1 - (T : ℝ) ^ (-C₀)) * (1 - c) ^ k ≤ 1 - alphaBarAux T C₀ C₁ k := by
    intro k; induction k with
    | zero => simp [alphaBarAux]
    | succ m ihm =>
      have hm_lt := (alphaBarAux_mem_Ioo hT hC₀ hC₁ hStep m).2
      rw [one_sub_alphaBarAux_succ, pow_succ, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right ihm (by dsimp [c]; linarith)).trans
        (mul_le_mul_of_nonneg_left (by dsimp [c]; nlinarith) (by linarith))
  have hc1 : 0 < 1 - c := by dsimp [c]; linarith
  have hc1_le : 1 - c ≤ 1 := by dsimp [c]; linarith
  have hlog : -2 * c ≤ Real.log (1 - c) := by
    have h2 : (1 - c)⁻¹ ≤ 1 + 2 * c := by rw [inv_le_iff_one_le_mul₀ hc1]; dsimp [c]; nlinarith
    linarith [Real.one_sub_inv_le_log_of_pos hc1]
  have hrpow : (T : ℝ) ^ (-2 * C₁) ≤ (1 - c) ^ T := by
    rw [Real.rpow_def_of_pos (by positivity), mul_comm (Real.log T),
      show (-2 * C₁) * Real.log T = (T : ℝ) * (-2 * c) by dsimp [c]; field_simp, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_nonneg _)
      ((Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hc1)) T
  have hpow_mono := pow_le_pow_of_le_one hc1.le hc1_le (Nat.sub_le T t)
  have htop_nonneg : 0 ≤ 1 - (T : ℝ) ^ (-C₀) := by
    rw [← alphaBar_top T C₀ C₁]; exact (sub_pos.mpr (alphaBar_lt_one hT hC₀ hC₁ hStep T)).le
  exact (mul_le_mul_of_nonneg_left (hrpow.trans hpow_mono) htop_nonneg).trans (h_pow (T - t))

end

/-- Polynomial lower bound `(1 / 2) T^{-2 C_1} ≤ 1 - \bar{\alpha}_t` when `1 ≤ C_0`. -/
theorem one_sub_alphaBar_ge_half_rpow {T : ℕ} {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 1 ≤ C₀)
    (hC₁ : 8 * C₀ + 8 ≤ C₁) (hStep : C₁ * Real.log T / T ≤ 1 / 2) (t : ℕ) :
    (1 / 2) * (T : ℝ) ^ (-2 * C₁) ≤ 1 - alphaBar T C₀ C₁ t := by
  have hmul := one_sub_alphaBar_ge_mul_rpow hT (by linarith) hC₁ hStep t
  have hpow := rpow_neg_le_two_pow hT (show -C₀ ≤ -(1 : ℝ) by linarith) (by norm_num)
  norm_num at hpow
  exact (mul_le_mul_of_nonneg_right (by linarith)
    (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < T) _).le).trans hmul

end ScheduleBounds

section TauBounds

/-- Difference `\tau_t - \tau_{t-1} = 2 \bar{\alpha}_t (1 - \alpha_t)`. -/
theorem tau_sub_tauPrev_eq (T : ℕ) (C₀ C₁ : ℝ) (t : ℕ) :
    tau T C₀ C₁ t - tauPrev T C₀ C₁ t = 2 * alphaBar T C₀ C₁ t * (1 - alpha T C₀ C₁ t) := by
  rw [tau_def, tauPrev_def]; ring

section
variable {T : ℕ} {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
  (hStep : C₁ * Real.log T / T ≤ 1 / 2)
include hT hC₀ hC₁ hStep

/-- Strict positivity `0 < \tau_t` for all `t`. -/
theorem tau_pos (t : ℕ) : 0 < tau T C₀ C₁ t := sub_pos.mpr (alphaBar_lt_one hT hC₀ hC₁ hStep t)
/-- Strict upper bound `\tau_t < 1` for all `t`. -/
theorem tau_lt_one (t : ℕ) : tau T C₀ C₁ t < 1 := by
  rw [tau_def]; linarith [alphaBar_pos hT hC₀ hC₁ hStep t]

/-- Difference `\tau_t - \tau_t^{\mathrm{mid}} = \bar{\alpha}_{t-1} (1 - \alpha_t)` for `t ≥ 2`. -/
theorem tau_sub_tauMid_eq {t : ℕ} (ht : 2 ≤ t) :
    tau T C₀ C₁ t - tauMid T C₀ C₁ t = alphaBar T C₀ C₁ (t - 1) * (1 - alpha T C₀ C₁ t) := by
  rw [tau_def, tauMid_def, alpha_of_two_le T C₀ C₁ ht]
  field_simp [(alphaBar_pos hT hC₀ hC₁ hStep (t - 1)).ne']; ring

/-- Strict positivity `0 < \tau_{t-1}` for `t ≥ 2`. -/
theorem tauPrev_pos {t : ℕ} (ht : 2 ≤ t) : 0 < tauPrev T C₀ C₁ t := by
  have hbar_pos := alphaBar_pos hT hC₀ hC₁ hStep t
  have htau_pos : 0 < 1 - alphaBar T C₀ C₁ t := sub_pos.mpr (alphaBar_lt_one hT hC₀ hC₁ hStep t)
  have hdiv := (div_le_iff₀ htau_pos).mp (one_sub_alpha_div_one_sub_alphaBar_le hT hC₀ hC₁ hStep ht)
  have h1a : 1 - alpha T C₀ C₁ t ≤ (1 / 2) * (1 - alphaBar T C₀ C₁ t) := by nlinarith
  have hnonneg : 0 ≤ 1 - alpha T C₀ C₁ t := by linarith [alpha_le_one hT hC₀ hC₁ hStep t]
  have hsub := tau_sub_tauPrev_eq T C₀ C₁ t; rw [tau_def] at hsub
  nlinarith [hnonneg]

/-- Ordering `\tau_{t-1} < \tau_t^{\mathrm{mid}}` for `2 ≤ t ≤ T`. -/
theorem tauPrev_lt_tauMid {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T) :
    tauPrev T C₀ C₁ t < tauMid T C₀ C₁ t := by
  have hc_pos := step_const_pos hT hC₀ hC₁
  have h1 := tau_sub_tauMid_eq hT hC₀ hC₁ hStep ht₁; have h2 := tau_sub_tauPrev_eq T C₀ C₁ t
  have hbar_pos := alphaBar_pos hT hC₀ hC₁ hStep t
  have hbar_lt := alphaBar_lt_one hT hC₀ hC₁ hStep t
  have hc_prod : C₁ * Real.log T / T * (1 - alphaBar T C₀ C₁ t) < 1 := by nlinarith
  have hcoef : alphaBar T C₀ C₁ (t - 1) < 2 * alphaBar T C₀ C₁ t := by
    rw [alphaBar_step_mul C₀ C₁ (by omega : 1 ≤ t) ht₂]; nlinarith
  have h1a : 0 < 1 - alpha T C₀ C₁ t := sub_pos.mpr (alpha_lt_one hT hC₀ hC₁ hStep ht₂)
  nlinarith

/-- Ordering `\tau_t^{\mathrm{mid}} < \tau_t` for `2 ≤ t ≤ T`. -/
theorem tauMid_lt_tau {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T) :
    tauMid T C₀ C₁ t < tau T C₀ C₁ t := by
  rw [tauMid_def, tau_def]; linarith [alphaBar_strictAnti hT hC₀ hC₁ hStep ht₁ ht₂]

/-- Identity `2 (1 - \tau_t) / (\tau_t - \tau_{t-1}) = (1 - \alpha_t)^{-1}`. -/
theorem two_div_tau_sub_tauPrev (t : ℕ) :
    2 * (1 - tau T C₀ C₁ t) / (tau T C₀ C₁ t - tauPrev T C₀ C₁ t) = (1 - alpha T C₀ C₁ t)⁻¹ := by
  rw [tau_sub_tauPrev_eq, tau_def]
  have hne := (alphaBar_pos hT hC₀ hC₁ hStep t).ne'
  by_cases ha : 1 - alpha T C₀ C₁ t = 0 <;> [simp [ha]; (field_simp [hne, ha]; ring)]

/-- Variance matching identity `(1 - \tau_t) \tau_{t-1} / (1 - \tau_{t-1}) + \sigma_t^2 =
\alpha_t (1 - \bar{\alpha}_{t-1})` for `t ≥ 2`. -/
theorem tau_variance_identity {t : ℕ} (ht : 2 ≤ t) :
    (1 - tau T C₀ C₁ t) * tauPrev T C₀ C₁ t / (1 - tauPrev T C₀ C₁ t) + sigmaSq T C₀ C₁ t =
      alpha T C₀ C₁ t * (1 - alphaBar T C₀ C₁ (t - 1)) := by
  rw [tau_def, tauPrev_def, sigmaSq_def]
  have hbar_ne := (alphaBar_pos hT hC₀ hC₁ hStep t).ne'
  have hprev_ne := (alphaBar_pos hT hC₀ hC₁ hStep (t - 1)).ne'
  have h3_ne : 3 - 2 * alpha T C₀ C₁ t ≠ 0 := by linarith [alpha_le_one hT hC₀ hC₁ hStep t]
  have hprod : alphaBar T C₀ C₁ t = alpha T C₀ C₁ t * alphaBar T C₀ C₁ (t - 1) := by
    rw [alpha_of_two_le T C₀ C₁ ht, div_mul_cancel₀ _ hprev_ne]
  have hlhs : (1 - (1 - alphaBar T C₀ C₁ t)) * (1 - alphaBar T C₀ C₁ t *
        (3 - 2 * alpha T C₀ C₁ t)) / (1 - (1 - alphaBar T C₀ C₁ t *
        (3 - 2 * alpha T C₀ C₁ t))) + (alpha T C₀ C₁ t - (3 - 2 * alpha T C₀ C₁ t)⁻¹) =
      alpha T C₀ C₁ t - alphaBar T C₀ C₁ t := by field_simp [hbar_ne, h3_ne]; ring
  rw [hlhs, hprod]; ring

end

section
variable {T : ℕ} {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
  (hStep4 : C₁ * Real.log T / T ≤ 1 / 4)
include hT hC₀ hC₁ hStep4

/-- Under `C_1 \log T / T ≤ 1 / 4`, `\tau_{t-1} ≥ (1 / 2) \tau_t` for `t ≥ 2`. -/
theorem half_tau_le_tauPrev {t : ℕ} (ht : 2 ≤ t) :
    (1 / 2) * tau T C₀ C₁ t ≤ tauPrev T C₀ C₁ t := by
  have hStep : C₁ * Real.log T / T ≤ 1 / 2 := by linarith
  have htau_pos := tau_pos hT hC₀ hC₁ hStep t
  have hdiv := one_sub_alpha_div_one_sub_alphaBar_le hT hC₀ hC₁ hStep ht
  rw [← tau_def, div_le_iff₀ htau_pos] at hdiv
  have h1a : 1 - alpha T C₀ C₁ t ≤ (1 / 4) * tau T C₀ C₁ t := by nlinarith
  have hsub := tau_sub_tauPrev_eq T C₀ C₁ t
  have hbar_lt := alphaBar_lt_one hT hC₀ hC₁ hStep t
  have hnonneg : 0 ≤ 1 - alpha T C₀ C₁ t := by linarith [alpha_le_one hT hC₀ hC₁ hStep t]
  nlinarith

/-- Lower comparison `(1 / 2) \tau_t (1 - \tau_t) ≤ r (1 - r)` on `[\tau_{t-1}, \tau_t]`. -/
theorem tau_mul_one_sub_le_of_mem_Icc {t : ℕ} (ht : 2 ≤ t)
    {r : ℝ} (hr : r ∈ Set.Icc (tauPrev T C₀ C₁ t) (tau T C₀ C₁ t)) :
    (1 / 2) * (tau T C₀ C₁ t * (1 - tau T C₀ C₁ t)) ≤ r * (1 - r) := by
  have hStep : C₁ * Real.log T / T ≤ 1 / 2 := by linarith
  have hhalf := half_tau_le_tauPrev hT hC₀ hC₁ hStep4 ht
  have hprev_pos := tauPrev_pos hT hC₀ hC₁ hStep ht
  have htau_lt := tau_lt_one hT hC₀ hC₁ hStep t
  rw [← mul_assoc]
  exact mul_le_mul (hhalf.trans hr.1) (by linarith [hr.2]) (by linarith) (by linarith [hr.1])

/-- Upper comparison `r (1 - r) ≤ 2 \tau_t (1 - \tau_t)` on `[\tau_{t-1}, \tau_t]`. -/
theorem mul_one_sub_le_two_tau_of_mem_Icc {t : ℕ} (ht : 2 ≤ t)
    {r : ℝ} (hr : r ∈ Set.Icc (tauPrev T C₀ C₁ t) (tau T C₀ C₁ t)) :
    r * (1 - r) ≤ 2 * (tau T C₀ C₁ t * (1 - tau T C₀ C₁ t)) := by
  have hStep : C₁ * Real.log T / T ≤ 1 / 2 := by linarith
  have hprev_pos := tauPrev_pos hT hC₀ hC₁ hStep ht
  have htau_pos := tau_pos hT hC₀ hC₁ hStep t
  have h32 : 3 - 2 * alpha T C₀ C₁ t ≤ 2 := by linarith [one_sub_alpha_le hT hC₀ hC₁ hStep t]
  have h1r : 1 - r ≤ 2 * (1 - tau T C₀ C₁ t) := by
    have hle := mul_le_mul_of_nonneg_left h32 (alphaBar_pos hT hC₀ hC₁ hStep t).le
    rw [tauPrev_def] at hr; rw [tau_def]; linarith [hr.1]
  have hmul := mul_le_mul hr.2 h1r (by linarith [tau_lt_one hT hC₀ hC₁ hStep t, hr.2])
    (by linarith [hr.1])
  linarith

end

end TauBounds

section Clip

/-- Thresholding function `\mathrm{clip}_t` truncating vectors whose norm exceeds
`C_clip (1 - \alpha_t) (d \log T / (1 - \bar{\alpha}_t))^{3/2}` to `0`. -/
def clip {d : ℕ} (T : ℕ) (C₀ C₁ C_clip : ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if ‖x‖ ≤ C_clip * (1 - alpha T C₀ C₁ t) *
      ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ ((3 : ℝ) / 2)
  then x else 0
/-- Unfolding equation for `clip`. -/
theorem clip_def {d : ℕ} (T : ℕ) (C₀ C₁ C_clip : ℝ) (t : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    clip T C₀ C₁ C_clip t x = if ‖x‖ ≤ C_clip * (1 - alpha T C₀ C₁ t) *
      ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ ((3 : ℝ) / 2) then x else 0 := by
  rw [clip]

/-- Norm bound on `clip` under nonnegativity of `C_clip` and schedule assumptions. -/
theorem norm_clip_le {d : ℕ} {T : ℕ} {C₀ C₁ C_clip : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀)
    (hC₁ : 8 * C₀ + 8 ≤ C₁) (hStep : C₁ * Real.log T / T ≤ 1 / 2) (hC_clip : 0 ≤ C_clip)
    (t : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖clip T C₀ C₁ C_clip t x‖ ≤ C_clip * (1 - alpha T C₀ C₁ t) *
      ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ ((3 : ℝ) / 2) := by
  rw [clip_def]; split_ifs with h
  · exact h
  · rw [norm_zero]
    have hlog : 0 ≤ Real.log T := (Real.log_pos (by exact_mod_cast (by omega : 1 < T))).le
    exact mul_nonneg (mul_nonneg hC_clip (sub_nonneg.mpr (alpha_le_one hT hC₀ hC₁ hStep t)))
      (Real.rpow_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg d) hlog)
        (tau_pos hT hC₀ hC₁ hStep t).le) _)

/-- `clip` acts as the identity inside its threshold ball. -/
theorem clip_eq_self_of_norm_le {d : ℕ} (T : ℕ) (C₀ C₁ C_clip : ℝ) (t : ℕ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ C_clip * (1 - alpha T C₀ C₁ t) *
      ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ ((3 : ℝ) / 2)) :
    clip T C₀ C₁ C_clip t x = x := by simp [clip_def, hx]

/-- Measurability of `clip T C₀ C₁ C_clip t`. -/
theorem measurable_clip {d : ℕ} (T : ℕ) (C₀ C₁ C_clip : ℝ) (t : ℕ) :
    Measurable (clip (d := d) T C₀ C₁ C_clip t) := by
  rw [show clip (d := d) T C₀ C₁ C_clip t = fun x ↦ if ‖x‖ ≤ C_clip * (1 - alpha T C₀ C₁ t) *
      ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ ((3 : ℝ) / 2) then x else 0 from
    funext (clip_def T C₀ C₁ C_clip t)]
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id
    measurable_const

end Clip

section ForwardLaws

/-- One-step forward diffusion Gaussian kernel `x ↦ N(√α_t x, (1 - α_t) I_d)`. -/
def forwardStepKernel {d : ℕ} (αt : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) where
  toFun x := multivariateGaussian (√αt • x) ((1 - αt) • (1 : Matrix (Fin d) (Fin d) ℝ))
  measurable' := by fun_prop
/-- Evaluation of `forwardStepKernel` at a point `x`. -/
@[simp] theorem forwardStepKernel_apply {d : ℕ} (αt : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    forwardStepKernel αt x =
      multivariateGaussian (√αt • x) ((1 - αt) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [forwardStepKernel]; rfl
/-- `forwardStepKernel` is a Markov kernel. -/
scoped instance instIsMarkovKernelForwardStepKernel {d : ℕ} (αt : ℝ) :
    IsMarkovKernel (forwardStepKernel (d := d) αt) :=
  ⟨fun x ↦ by rw [forwardStepKernel_apply]; infer_instance⟩

/-- Marginal law `p_{X_t}` of the forward diffusion Markov chain starting from `P₀`. -/
def forwardLaw {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (α : ℕ → ℝ) :
    ℕ → Measure (EuclideanSpace ℝ (Fin d))
  | 0 => P₀
  | t + 1 => ((forwardLaw P₀ α t).map (fun x ↦ √(α (t + 1)) • x)) ∗
      multivariateGaussian 0 ((1 - α (t + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ))
/-- Base law of `forwardLaw` at `t = 0`. -/
@[simp] theorem forwardLaw_zero {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (α : ℕ → ℝ) :
    forwardLaw P₀ α 0 = P₀ := by rw [forwardLaw]
/-- Inductive step formula for `forwardLaw`. -/
theorem forwardLaw_succ {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (α : ℕ → ℝ) (t : ℕ) :
    forwardLaw P₀ α (t + 1) = ((forwardLaw P₀ α t).map (fun x ↦ √(α (t + 1)) • x)) ∗
      multivariateGaussian 0 ((1 - α (t + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [forwardLaw]

private lemma multivariateGaussian_map_const_add {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) :
    (multivariateGaussian 0 S).map (fun z ↦ m + z) = multivariateGaussian m S := by
  by_cases hS : S.PosSemidef
  · simpa using TauCeti.Probability.map_add_smul_multivariateGaussian 0 hS m 1
  · rw [multivariateGaussian_of_not_posSemidef _ hS, multivariateGaussian_of_not_posSemidef _ hS,
      Measure.map_dirac' (by fun_prop), add_zero]

/-- Equivalence between the convolution and kernel-bind forms of `forwardLaw`. -/
theorem forwardLaw_succ_eq_bind {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (α : ℕ → ℝ) (t : ℕ) :
    forwardLaw P₀ α (t + 1) = (forwardLaw P₀ α t).bind (forwardStepKernel (α (t + 1))) := by
  apply Measure.ext_of_lintegral; intro f hf
  have hm : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ ∫⁻ y, f (x + y)
      ∂multivariateGaussian 0 ((1 - α (t + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
    (hf.comp (measurable_fst.add measurable_snd)).lintegral_prod_right'
  rw [forwardLaw_succ, Measure.lintegral_conv hf,
    MeasureTheory.lintegral_map hm (by fun_prop),
    Measure.lintegral_bind (forwardStepKernel _).aemeasurable hf.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [forwardStepKernel_apply]
  conv_rhs =>
    rw [← multivariateGaussian_map_const_add, MeasureTheory.lintegral_map hf (by fun_prop)]

/-- Interpolating Gaussian-smoothed law `\tilde{X}_\tau \overset{d}{=} \sqrt{1 - \tau} X_0 +
\sqrt{\tau} Z`. -/
def tildeLaw {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (τ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (P₀.map (fun x ↦ √(1 - τ) • x)) ∗ multivariateGaussian 0 (τ • (1 : Matrix (Fin d) (Fin d) ℝ))
/-- Unfolding equation for `tildeLaw`. -/
theorem tildeLaw_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (τ : ℝ) :
    tildeLaw P₀ τ = (P₀.map (fun x ↦ √(1 - τ) • x)) ∗
      multivariateGaussian 0 (τ • (1 : Matrix (Fin d) (Fin d) ℝ)) := by rw [tildeLaw]

/-- `forwardLaw P₀ α t` is a probability measure whenever `P₀` is. -/
scoped instance instIsProbabilityMeasureForwardLaw {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀] (α : ℕ → ℝ) (t : ℕ) :
    IsProbabilityMeasure (forwardLaw P₀ α t) := by
  induction t with
  | zero => rw [forwardLaw_zero]; infer_instance
  | succ n _ =>
    rw [forwardLaw_succ]
    have : IsProbabilityMeasure ((forwardLaw P₀ α n).map (fun x ↦ √(α (n + 1)) • x)) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    infer_instance

/-- `tildeLaw P₀ τ` is a probability measure whenever `P₀` is. -/
scoped instance instIsProbabilityMeasureTildeLaw {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀] (τ : ℝ) :
    IsProbabilityMeasure (tildeLaw P₀ τ) := by
  rw [tildeLaw_def]
  have : IsProbabilityMeasure (P₀.map (fun x ↦ √(1 - τ) • x)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  infer_instance

/-- Marginal law equivalence `p_{X_t} = p_{\tilde{X}_{\tau_t}}` for `1 ≤ t ≤ T`. -/
theorem forwardLaw_eq_tildeLaw {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    {T : ℕ} {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : t ≤ T) :
    forwardLaw P₀ (alpha T C₀ C₁) t = tildeLaw P₀ (tau T C₀ C₁ t) := by
  induction t with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le ht₁ with h0 | hn
    · obtain rfl : n = 0 := by omega
      rw [forwardLaw_succ, forwardLaw_zero, tildeLaw_def, alpha_one, tau_def]; simp
    · rw [forwardLaw_succ, ih (by omega) (by omega), tildeLaw_def, tildeLaw_def]
      set a := alpha T C₀ C₁ (n + 1)
      let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
        √a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
      have hL_coe : (L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
          fun x ↦ √a • x := by ext x i; simp [L]
      rw [← hL_coe, Measure.map_conv_continuousLinearMap L, Measure.conv_assoc]
      have ha_pos : 0 < a := by linarith [alpha_gt_half hT hC₀ hC₁ hStep (n + 1)]
      have ha_lt : a < 1 := by simpa [a] using alpha_lt_one hT hC₀ hC₁ hStep ht₂
      have htau_pos := tau_pos hT hC₀ hC₁ hStep n
      have hbar_pos := alphaBar_pos hT hC₀ hC₁ hStep n
      have ha_eq : a = alphaBar T C₀ C₁ (n + 1) / alphaBar T C₀ C₁ n := by
        simpa [a, Nat.add_sub_cancel] using alpha_of_two_le T C₀ C₁ (by omega : 2 ≤ n + 1)
      have hmap1 : (P₀.map (fun x ↦ √(1 - tau T C₀ C₁ n) • x)).map L =
          P₀.map (fun x ↦ √(1 - tau T C₀ C₁ (n + 1)) • x) := by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]; congr 1; funext x
        simp only [Function.comp_apply, hL_coe, smul_smul]
        rw [← Real.sqrt_mul ha_pos.le, tau_def, tau_def, sub_sub_cancel, sub_sub_cancel, ha_eq,
          div_mul_cancel₀ _ hbar_pos.ne']
      have hmap2 : (multivariateGaussian 0 (tau T C₀ C₁ n • (1 : Matrix (Fin d) (Fin d) ℝ))).map L =
          multivariateGaussian 0 ((a * tau T C₀ C₁ n) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
        have h := TauCeti.Probability.map_add_smul_multivariateGaussian
          (0 : EuclideanSpace ℝ (Fin d)) (Matrix.PosSemidef.one.smul htau_pos.le) 0 (√a)
        simp only [smul_zero, add_zero, Real.sq_sqrt ha_pos.le, smul_smul] at h
        simpa [hL_coe] using h
      have hconv : (multivariateGaussian 0 ((a * tau T C₀ C₁ n) • (1 : Matrix (Fin d) (Fin d) ℝ))) ∗
            multivariateGaussian 0 ((1 - a) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
          multivariateGaussian 0 (tau T C₀ C₁ (n + 1) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
        rw [TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0
          (Matrix.PosSemidef.one.smul (mul_nonneg ha_pos.le htau_pos.le))
          (Matrix.PosSemidef.one.smul (sub_pos.mpr ha_lt).le), add_zero, ← add_smul,
          tau_def, tau_def]
        congr 2; rw [ha_eq]; field_simp [hbar_pos.ne']; ring
      rw [hmap1, hmap2, hconv]

end ForwardLaws

end

end Papers.arxiv_2410_23285
