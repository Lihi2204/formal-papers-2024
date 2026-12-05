module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Barreto, Olivier Marchal, Julyan
   Arbel, "Optimal sub-Gaussian variance proxy for truncated Gaussian and exponential random
   variables", arXiv:2403.08628, https://arxiv.org/abs/2403.08628. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2403_08628.TruncatedExponential.OptimalVP

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Truncated Exponential Distribution: Characterization Lemma and Erratum Analysis

Completes Section 3 of `arXiv:2403.08628` (`lem:char1`) under standard Lean axioms, and
re-exports `TruncatedExponential.OptimalVP`: the valid `Δ ≤ 0` case, the counterexample at
`(α, β, s) = (0, 1, 2)` refuting the second sentence of `lem:char1` in the source preprint, and
the repaired `Δ > 0` dichotomy.

## Main declarations

- `Papers.arxiv_2403_08628.expo_h_deriv_zero`: first derivative of `expo_h α β s` at `0`.
- `Papers.arxiv_2403_08628.expo_G_le_zero_of_expoDelta_nonpos`: valid `Δ ≤ 0` case of
  `lem:char1`.
- `Papers.arxiv_2403_08628.counterexample_char1_alpha_beta_s`,
  `counterexample_char1_h_pos_neg`, `counterexample_char1_h_neg_pos`,
  `counterexample_char1_unique_localMax`: counterexample at `(0, 1, 2)` where `G_{0,1,2}` has a
  unique local maximum at `0`.
- `Papers.arxiv_2403_08628.expo_G_char_of_expoDelta_pos`: repaired `Δ > 0` dichotomy for
  `lem:char1`.

## Source correspondence

- `\label{lem:char1}`: `expo_G_le_zero_of_expoDelta_nonpos`,
  `counterexample_char1_unique_localMax`, `expo_G_char_of_expoDelta_pos`.

## Formalization Notes

- **Second sentence of `\label{lem:char1}` (`content_main.tex`, Section 3)**: States that for
  `s ≥ s_inf(α, β)` and `Δ_{α,β,s} > 0`, `G_{α,β,s}` has *exactly two* local maxima (`0` and a
  nonzero `θ_c`). At `(α, β, s) = (0, 1, 2)` (`0 ≤ α < β`, `s_inf(0, 1) < 2`, `Δ_{0,1,2} > 0`),
  `h_{0,1,2}` changes sign only at `0`, so `G_{0,1,2}` has a unique local maximum at `0`
  (`counterexample_char1_*`); `expo_G_char_of_expoDelta_pos` proves the repaired dichotomy.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2403_08628

/-! ### Characterization Lemma (`lem:char1`): Valid Case, Erratum Counterexample, and Repair -/

section Char1AndErratum

/-- First derivative of `expo_h α β s` at `θ = 0` for `α < β`. -/
theorem expo_h_deriv_zero {α β : ℝ} (hαβ : α < β) (s : ℝ) :
    deriv (expo_h α β s) 0 = (exp β - exp α) / exp β * (expoVar α β - s ^ 2) := by
  rw [(hasDerivAt_expo_h α β s 0).deriv, expoVar_def, expoMean_eq_pos hαβ.ne]
  have hE1 : exp (β - α) - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_exp_iff.mpr (sub_pos.mpr hαβ)).ne'
  have hE : exp (β - α) ≠ 0 := exp_ne_zero _; have hA : exp α ≠ 0 := exp_ne_zero _
  rcases expo_exp_sub_ratio α β with ⟨hb, hBA, hAB⟩
  rw [show exp ((0 - 1) * (β - α)) = (exp (β - α))⁻¹ by rw [← exp_neg]; congr 1; ring,
    exp_add, hBA, hAB, hb]
  generalize exp α = A at hA ⊢; generalize exp (β - α) = E at hE1 hE ⊢; field_simp [hE1, hE, hA]
  ring

private lemma expo_h_deriv_two_zero_sInf {α β : ℝ} (hαβ : α < β) :
    deriv^[2] (expo_h α β (expoSInf α β)) 0 =
      expoEpsilonPoly (β - α) / (exp (β - α) * (exp (β - α) - 1) ^ 2) := by
  change deriv (deriv (expo_h α β (expoSInf α β))) 0 = _
  rw [(hasDerivAt_deriv_expo_h α β (expoSInf α β) 0).deriv, expoSInf_sq hαβ,
    expoVar_def, expoMean_eq_pos hαβ.ne, expoEpsilonPoly_def]
  have hE1 : exp (β - α) - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_exp_iff.mpr (sub_pos.mpr hαβ)).ne'
  have hE : exp (β - α) ≠ 0 := exp_ne_zero _; have hA : exp α ≠ 0 := exp_ne_zero _
  rcases expo_exp_sub_ratio α β with ⟨hb, hBA, hAB⟩
  rw [show exp ((0 - 1) * (β - α)) = (exp (β - α))⁻¹ by rw [← exp_neg]; congr 1; ring,
    show exp (3 * (β - α)) = (exp (β - α)) ^ 3 by rw [← exp_nat_mul]; simp,
    show exp (2 * (β - α)) = (exp (β - α)) ^ 2 by rw [← exp_nat_mul]; simp,
    exp_add, hBA, hAB, hb]
  generalize exp α = A at hA ⊢; generalize exp (β - α) = E at hE1 hE ⊢; field_simp [hE1, hE, hA]
  ring

private lemma tendsto_quad_mul_exp_neg_atTop (a b c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun θ : ℝ ↦ (a * θ ^ 2 + b * θ + c) * exp (-(θ - 1) * ε)) atTop (𝓝 0) := by
  have hterm : ∀ k : ℕ, ∀ coeff : ℝ,
      Tendsto (fun θ : ℝ ↦ coeff * (θ ^ k * exp (-(θ - 1) * ε))) atTop (𝓝 0) := fun k coeff ↦ by
    have hpow := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (tendsto_id.atTop_mul_const hε)).const_mul (coeff * exp ε / ε ^ k)
    have h0 : coeff * exp ε / ε ^ k * 0 = 0 := mul_zero _
    exact h0 ▸ hpow.congr fun θ ↦ by
      have hexp : exp (-(θ - 1) * ε) = exp ε * exp (-(θ * ε)) := by rw [← exp_add]; congr 1; ring
      change coeff * exp ε / ε ^ k * ((θ * ε) ^ k * exp (-(θ * ε))) = _
      rw [hexp, mul_pow]; field_simp [hε.ne']
  simpa only [add_zero, pow_one, pow_zero, mul_one] using
    (((hterm 2 a).add (hterm 1 b)).add (hterm 0 c)).congr fun θ ↦ by ring

private lemma tendsto_quad_mul_exp_atBot (a b c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun θ : ℝ ↦ (a * θ ^ 2 + b * θ + c) * exp ((θ - 1) * ε)) atBot (𝓝 0) := by
  have hcomp := ((tendsto_quad_mul_exp_neg_atTop a (-b) c hε).comp
    tendsto_neg_atBot_atTop).const_mul (exp (-2 * ε))
  exact (mul_zero (exp (-2 * ε))) ▸ hcomp.congr fun θ ↦ by
    have : exp ((θ - 1) * ε) = exp (-2 * ε) * exp (-((-θ) - 1) * ε) := by
      rw [← exp_add]; congr 1; ring
    simp only [Function.comp_apply]; rw [this]; ring

private lemma tendsto_quad_mul_exp_add_quad_atTop {a ε : ℝ} (b c d e f : ℝ)
    (ha : a < 0) (hε : 0 < ε) :
    Tendsto (fun θ : ℝ ↦ (a * θ ^ 2 + b * θ + c) * exp ((θ - 1) * ε) +
      (d * θ ^ 2 + e * θ + f)) atTop atBot := by
  have hpoly : Tendsto (fun θ : ℝ ↦ a * θ ^ 2 + b * θ + c) atTop atBot := by
    rw [show (fun θ : ℝ ↦ a * θ ^ 2 + b * θ + c) = fun θ ↦ θ * (a * θ + b) + c by ext θ; ring]
    exact (tendsto_id.atTop_mul_atBot₀
      ((tendsto_id.const_mul_atTop_of_neg ha).atBot_add tendsto_const_nhds)).atBot_add
      tendsto_const_nhds
  have hexp : Tendsto (fun θ : ℝ ↦ exp ((θ - 1) * ε)) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_id.atTop_add tendsto_const_nhds).atTop_mul_const hε)
  refine (hexp.atTop_mul_atBot₀ (hpoly.atBot_add (tendsto_quad_mul_exp_neg_atTop d e f hε))).congr
    fun θ ↦ ?_
  have hinv : exp ((θ - 1) * ε) * exp (-(θ - 1) * ε) = 1 := by
    rw [← exp_add, show (θ - 1) * ε + -(θ - 1) * ε = 0 by ring, exp_zero]
  calc exp ((θ - 1) * ε) *
        (a * θ ^ 2 + b * θ + c + (d * θ ^ 2 + e * θ + f) * exp (-(θ - 1) * ε))
      = (a * θ ^ 2 + b * θ + c) * exp ((θ - 1) * ε) +
          (d * θ ^ 2 + e * θ + f) * (exp ((θ - 1) * ε) * exp (-(θ - 1) * ε)) := by ring
    _ = (a * θ ^ 2 + b * θ + c) * exp ((θ - 1) * ε) + (d * θ ^ 2 + e * θ + f) := by
        rw [hinv, mul_one]

private lemma tendsto_quad_mul_exp_add_quad_atBot {d ε : ℝ} (a b c e f : ℝ)
    (hd : 0 < d) (hε : 0 < ε) :
    Tendsto (fun θ : ℝ ↦ (a * θ ^ 2 + b * θ + c) * exp ((θ - 1) * ε) +
      (d * θ ^ 2 + e * θ + f)) atBot atTop := by
  let p := e / (2 * d)
  have hsq : Tendsto (fun θ : ℝ ↦ d * θ ^ 2 + e * θ + f) atBot atTop := by
    rw [show (fun θ : ℝ ↦ d * θ ^ 2 + e * θ + f) = fun θ ↦ d * (-(θ + p)) ^ 2 + (f - d * p ^ 2) by
      ext θ; dsimp only [p]; field_simp [hd.ne']; ring]
    exact (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_neg_atBot_atTop.comp (tendsto_id.atBot_add tendsto_const_nhds))).const_mul_atTop
      hd).atTop_add tendsto_const_nhds
  exact (hsq.atTop_add (tendsto_quad_mul_exp_atBot a b c hε)).congr fun θ ↦ add_comm _ _

private lemma tendsto_expo_h_atBot {α β : ℝ} (hαβ : α < β) {s : ℝ} (hs : 0 < s) :
    Tendsto (expo_h α β s) atBot atTop := by
  rw [show expo_h α β s = fun θ ↦
      (-s ^ 2 * θ ^ 2 + (s ^ 2 + β - expoMean α β) * θ + (expoMean α β - β - 1)) *
        exp ((θ - 1) * (β - α)) +
      (s ^ 2 * θ ^ 2 + (-(s ^ 2 + α - expoMean α β)) * θ + (-expoMean α β + α + 1)) by
    ext θ; simp [expo_h_def]; ring]
  exact tendsto_quad_mul_exp_add_quad_atBot _ _ _ _ _ (sq_pos_of_pos hs) (sub_pos.mpr hαβ)

private lemma tendsto_expo_h_atTop {α β : ℝ} (hαβ : α < β) {s : ℝ} (hs : 0 < s) :
    Tendsto (expo_h α β s) atTop atBot := by
  rw [show expo_h α β s = fun θ ↦
      (-s ^ 2 * θ ^ 2 + (s ^ 2 + β - expoMean α β) * θ + (expoMean α β - β - 1)) *
        exp ((θ - 1) * (β - α)) +
      (s ^ 2 * θ ^ 2 + (-(s ^ 2 + α - expoMean α β)) * θ + (-expoMean α β + α + 1)) by
    ext θ; simp [expo_h_def]; ring]
  exact tendsto_quad_mul_exp_add_quad_atTop _ _ _ _ _
    (neg_lt_zero.mpr (sq_pos_of_pos hs)) (sub_pos.mpr hαβ)

private lemma tendsto_deriv_expo_h_atBot {α β : ℝ} (hαβ : α < β) {s : ℝ} (hs : 0 < s) :
    Tendsto (deriv (expo_h α β s)) atBot atBot := by
  rw [show deriv (expo_h α β s) = fun θ ↦
      (-(β - α) * s ^ 2 * θ ^ 2 + (-2 * s ^ 2 + (β - α) * (s ^ 2 + β - expoMean α β)) * θ +
        (s ^ 2 + β - expoMean α β + (β - α) * (expoMean α β - β - 1))) *
        exp ((θ - 1) * (β - α)) + (2 * s ^ 2 * θ - (s ^ 2 + α - expoMean α β)) by
    ext θ; rw [(hasDerivAt_expo_h α β s θ).deriv]; ring]
  have h1 := tendsto_quad_mul_exp_atBot (-(β - α) * s ^ 2)
    (-2 * s ^ 2 + (β - α) * (s ^ 2 + β - expoMean α β))
    (s ^ 2 + β - expoMean α β + (β - α) * (expoMean α β - β - 1)) (sub_pos.mpr hαβ)
  have h2 : Tendsto (fun θ : ℝ ↦ 2 * s ^ 2 * θ - (s ^ 2 + α - expoMean α β)) atBot atBot :=
    (tendsto_id.const_mul_atBot (mul_pos two_pos (sq_pos_of_pos hs))).atBot_add tendsto_const_nhds
  exact (h2.atBot_add h1).congr fun θ ↦ add_comm _ _

private lemma tendsto_deriv_expo_h_atTop {α β : ℝ} (hαβ : α < β) {s : ℝ} (hs : 0 < s) :
    Tendsto (deriv (expo_h α β s)) atTop atBot := by
  rw [show deriv (expo_h α β s) = fun θ ↦
      (-(β - α) * s ^ 2 * θ ^ 2 + (-2 * s ^ 2 + (β - α) * (s ^ 2 + β - expoMean α β)) * θ +
        (s ^ 2 + β - expoMean α β + (β - α) * (expoMean α β - β - 1))) *
        exp ((θ - 1) * (β - α)) + (0 * θ ^ 2 + 2 * s ^ 2 * θ + (-(s ^ 2 + α - expoMean α β))) by
    ext θ; rw [(hasDerivAt_expo_h α β s θ).deriv]; ring]
  exact tendsto_quad_mul_exp_add_quad_atTop _ _ _ _ _
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr hαβ)) (sq_pos_of_pos hs)) (sub_pos.mpr hαβ)

private lemma tendsto_deriv_two_expo_h_atBot {α β : ℝ} (hαβ : α < β) (s : ℝ) :
    Tendsto (deriv^[2] (expo_h α β s)) atBot (𝓝 (2 * s ^ 2)) := by
  rw [show deriv^[2] (expo_h α β s) = fun θ ↦
      (-(β - α) ^ 2 * s ^ 2 * θ ^ 2 +
        ((β - α) * (-2 * s ^ 2 + (β - α) * (s ^ 2 + β - expoMean α β)) -
          2 * (β - α) * s ^ 2) * θ +
        (-2 * s ^ 2 + (β - α) * (s ^ 2 + β - expoMean α β) +
          (β - α) * (s ^ 2 + β - expoMean α β + (β - α) * (expoMean α β - β - 1)))) *
        exp ((θ - 1) * (β - α)) + 2 * s ^ 2 by
    ext θ; change deriv (deriv (expo_h α β s)) θ = _; rw [(hasDerivAt_deriv_expo_h α β s θ).deriv]]
  convert (tendsto_quad_mul_exp_atBot _ _ _ (sub_pos.mpr hαβ)).add
    (tendsto_const_nhds (x := 2 * s ^ 2)) using 1; simp

private lemma tendsto_deriv_two_expo_h_atTop {α β : ℝ} (hαβ : α < β) {s : ℝ} (hs : 0 < s) :
    Tendsto (deriv^[2] (expo_h α β s)) atTop atBot := by
  rw [show deriv^[2] (expo_h α β s) = fun θ ↦
      (-(β - α) ^ 2 * s ^ 2 * θ ^ 2 +
        ((β - α) * (-2 * s ^ 2 + (β - α) * (s ^ 2 + β - expoMean α β)) -
          2 * (β - α) * s ^ 2) * θ +
        (-2 * s ^ 2 + (β - α) * (s ^ 2 + β - expoMean α β) +
          (β - α) * (s ^ 2 + β - expoMean α β + (β - α) * (expoMean α β - β - 1)))) *
        exp ((θ - 1) * (β - α)) + (0 * θ ^ 2 + 0 * θ + 2 * s ^ 2) by
    ext θ; change deriv (deriv (expo_h α β s)) θ = _
    rw [(hasDerivAt_deriv_expo_h α β s θ).deriv]; ring]
  exact tendsto_quad_mul_exp_add_quad_atTop _ _ 0 0 (2 * s ^ 2)
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos (sub_pos.mpr hαβ))) (sq_pos_of_pos hs))
    (sub_pos.mpr hαβ)

private lemma expo_G_strictGlobalMax_zero_of_h_sign {α β s w z : ℝ} (hw0 : w ≤ 0)
    (hpos : ∀ θ < 0, θ ≠ w → 0 < expo_h α β s θ)
    (hneg : ∀ θ > 0, θ ≠ 1 → θ ≠ z → expo_h α β s θ < 0) :
    expo_G α β s 0 = 0 ∧ (∀ θ : ℝ, θ ≠ 0 → expo_G α β s θ < 0) ∧
      IsLocalMax (expo_G α β s) 0 ∧ (∀ θ : ℝ, IsLocalMax (expo_G α β s) θ → θ = 0) := by
  have hm1 := expo_G_strictMonoOn_convex (α := α) (β := β) (s := s) (convex_Iic w)
    fun θ hθ _ ↦ by rw [interior_Iic] at hθ; exact hpos θ (hθ.trans_le hw0) hθ.ne
  have hm2 := expo_G_strictMonoOn_convex (α := α) (β := β) (s := s) (convex_Icc w 0)
    fun θ hθ _ ↦ by rw [interior_Icc] at hθ; exact hpos θ hθ.2 hθ.1.ne'
  have hmono : StrictMonoOn (expo_G α β s) (Iic 0) :=
    strictMonoOn_split w hw0 (hm1.mono inter_subset_right) (hm2.mono fun _ h ↦ ⟨h.2, h.1⟩)
  have hanti : StrictAntiOn (expo_G α β s) (Ici 0) :=
    expo_G_strictAntiOn_convex_except (z := z) (convex_Ici 0)
      fun θ hθ h1 hz ↦ by rw [interior_Ici] at hθ; exact hneg θ hθ h1 hz
  have hG0 : expo_G α β s 0 = 0 := expo_G_zero α β s
  have hlt : ∀ θ : ℝ, θ ≠ 0 → expo_G α β s θ < 0 := fun θ hθ ↦ by
    rw [← hG0]
    exact (lt_or_gt_of_ne hθ).elim (fun h ↦ hmono h.le le_rfl h) (fun h ↦ hanti le_rfl h.le h)
  refine ⟨hG0, hlt, Eventually.of_forall fun θ ↦ ?_, ?_⟩
  · by_cases hθ : θ = 0
    · subst hθ; exact le_rfl
    · calc expo_G α β s θ ≤ 0 := (hlt θ hθ).le
        _ = expo_G α β s 0 := hG0.symm
  · intro θ hmax; by_contra hθ; obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hmax
    rcases lt_or_gt_of_ne hθ with h | h
    · let x := min 0 (θ + r / 2)
      have hmem : x ∈ Metric.ball θ r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        refine ⟨?_, ?_⟩ <;> linarith [min_le_left 0 (θ + r / 2), min_le_right 0 (θ + r / 2),
          le_min h.le (by linarith : θ ≤ θ + r / 2)]
      have hxle : expo_G α β s x ≤ expo_G α β s θ := hball hmem
      linarith [hxle, hmono h.le (min_le_left 0 (θ + r / 2)) (lt_min h (by linarith))]
    · let x := max 0 (θ - r / 2)
      have hmem : x ∈ Metric.ball θ r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        refine ⟨?_, ?_⟩ <;> linarith [le_max_left 0 (θ - r / 2), le_max_right 0 (θ - r / 2),
          max_le h.le (by linarith : θ - r / 2 ≤ θ)]
      have hxle : expo_G α β s x ≤ expo_G α β s θ := hball hmem
      linarith [hxle, hanti (le_max_left 0 (θ - r / 2)) h.le (max_lt h (by linarith))]

private lemma expo_G_secondLocalMax_neg_of_h_sign {α β s θ_c c_mid : ℝ}
    (hlt : θ_c < c_mid) (hc_neg : c_mid < 0)
    (h1 : ∀ θ < θ_c, 0 ≤ expo_h α β s θ) (h2 : ∀ θ ∈ Ioo θ_c c_mid, expo_h α β s θ ≤ 0)
    (h3 : ∀ θ ∈ Ioo c_mid 0, 0 ≤ expo_h α β s θ) (h4 : ∀ θ > 0, θ ≠ 1 → expo_h α β s θ ≤ 0) :
    IsLocalMax (expo_G α β s) θ_c ∧
      ((∀ θ : ℝ, expo_G α β s θ ≤ 0) ↔ expo_G α β s θ_c ≤ 0) := by
  have hG1 := expo_G_monotoneOn_convex (α := α) (β := β) (s := s) (convex_Iic θ_c)
    fun θ hθ _ ↦ by rw [interior_Iic] at hθ; exact h1 θ hθ
  have hG2 := expo_G_antitoneOn_convex (α := α) (β := β) (s := s) (convex_Icc θ_c c_mid)
    fun θ hθ _ ↦ by rw [interior_Icc] at hθ; exact h2 θ hθ
  have hG3 := expo_G_monotoneOn_convex (α := α) (β := β) (s := s) (convex_Icc c_mid 0)
    fun θ hθ _ ↦ by rw [interior_Icc] at hθ; exact h3 θ hθ
  have hG4 := expo_G_antitoneOn_convex (α := α) (β := β) (s := s) (convex_Ici 0)
    fun θ hθ h1' ↦ by rw [interior_Ici] at hθ; exact h4 θ hθ h1'
  have hmax_Iic : ∀ θ ∈ Iic c_mid, expo_G α β s θ ≤ expo_G α β s θ_c := fun θ hθ ↦
    (le_or_gt θ θ_c).elim (fun hle ↦ hG1 hle le_rfl hle)
      (fun hgt ↦ hG2 ⟨le_rfl, hlt.le⟩ ⟨hgt.le, hθ⟩ hgt.le)
  refine ⟨Eventually.mono (Iic_mem_nhds hlt) hmax_Iic, ⟨fun hall ↦ hall θ_c, fun hθc θ ↦ ?_⟩⟩
  rcases le_or_gt θ c_mid with hθc' | hcθ
  · exact (hmax_Iic θ hθc').trans hθc
  · rcases le_or_gt θ 0 with hθ0 | h0θ
    · rw [← expo_G_zero α β s]; exact hG3 ⟨hcθ.le, hθ0⟩ ⟨hc_neg.le, le_rfl⟩ hθ0
    · rw [← expo_G_zero α β s]; exact hG4 le_rfl h0θ.le h0θ.le

private lemma expo_G_uniqueMax_of_h'_unimodal {α β s θ₁ : ℝ}
    (hαβ : α < β) (hs : 0 < s) (hsinf : expoSInf α β ≤ s)
    (hinc : StrictMonoOn (deriv (expo_h α β s)) (Iic θ₁))
    (hdec : StrictAntiOn (deriv (expo_h α β s)) (Ici θ₁)) :
    expo_G α β s 0 = 0 ∧ ∀ θ : ℝ, θ ≠ 0 → expo_G α β s θ < 0 := by
  let h := expo_h α β s; let h' := deriv h; have h'1 : h' 1 = 0 := expo_h_deriv_one α β s
  have hθ₁_lt1 : θ₁ < 1 := by
    by_contra! h1le
    have hanti : StrictAntiOn h (Iic 1) :=
      strictAntiOn_of_deriv_neg (convex_Iic 1) (continuous_expo_h α β s).continuousOn
        fun x hx ↦ by
          rw [interior_Iic] at hx; rw [(hh_deriv α β s x).deriv]
          have := hinc (hx.le.trans h1le) h1le hx; linarith [h'1]
    linarith [hanti (show (0 : ℝ) ≤ 1 by norm_num) le_rfl zero_lt_one,
      expo_h_zero hαβ.ne s, expo_h_one α β s]
  have h'θ₁_pos : 0 < h' θ₁ := by have := hdec le_rfl hθ₁_lt1.le hθ₁_lt1; linarith [h'1]
  obtain ⟨L, hL_lt, hL_neg⟩ : ∃ L < θ₁, h' L < 0 := by
    obtain ⟨M, hM⟩ := eventually_atBot.mp
      (tendsto_atBot.mp (tendsto_deriv_expo_h_atBot hαβ hs) (-1))
    exact ⟨min M (θ₁ - 1), (min_le_right _ _).trans_lt (by linarith),
      by linarith [hM (min M (θ₁ - 1)) (min_le_left M (θ₁ - 1))]⟩
  obtain ⟨θ₂, hθ₂, hθ₂_eq⟩ := ivt_zero_of_neg_pos hL_lt (continuous_deriv_expo_h α β s)
    hL_neg h'θ₁_pos
  have hθ₂_lt1 : θ₂ < 1 := hθ₂.2.trans hθ₁_lt1
  have hh_anti1 := strictAntiOn_of_deriv_neg_except (convex_Iic θ₂) θ₂ (hh_deriv α β s)
    fun x hx _ ↦ by
      rw [interior_Iic] at hx; have := hinc (hx.le.trans hθ₂.2.le) hθ₂.2.le hx; linarith [hθ₂_eq]
  have hh_mono := strictMonoOn_of_deriv_pos_except (convex_Icc θ₂ 1) θ₁ (hh_deriv α β s)
    fun x hx _ ↦ by
      rw [interior_Icc] at hx
      exact pos_of_mono_anti hθ₂.2.le hθ₁_lt1.le (hinc.mono Icc_subset_Iic_self)
        (hdec.mono Icc_subset_Ici_self) hθ₂_eq.ge h'1.ge x hx
  have hh_anti2 := strictAntiOn_of_deriv_neg_except (convex_Ici 1) 1 (hh_deriv α β s)
    fun x hx _ ↦ by
      rw [interior_Ici] at hx; have := hdec hθ₁_lt1.le (hθ₁_lt1.le.trans hx.le) hx; linarith [h'1]
  have h'0_nonpos : h' 0 ≤ 0 := by
    change deriv (expo_h α β s) 0 ≤ 0; rw [expo_h_deriv_zero hαβ s]
    have hvar : expoVar α β ≤ s ^ 2 := by
      rw [← expoSInf_sq hαβ]
      exact sq_le_sq' (by linarith [Real.sqrt_nonneg (expoVar α β), expoSInf_def α β]) hsinf
    exact mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr hαβ.le)) (exp_pos _).le) (sub_nonpos.mpr hvar)
  have h0_lt_θ₂ : 0 < θ₂ := by
    by_contra! hle; rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith [hh_mono ⟨le_rfl, hθ₂_lt1.le⟩ ⟨hθ₂_lt1.le, le_rfl⟩ hθ₂_lt1,
        expo_h_zero hαβ.ne s, expo_h_one α β s]
    · have : 0 < h' 0 := (le_or_gt 0 θ₁).elim
        (fun h0θ ↦ by have := hinc hθ₂.2.le h0θ hlt; linarith [hθ₂_eq])
        (fun hθ0 ↦ by have := hdec hθ0.le hθ₁_lt1.le zero_lt_one; linarith [h'1])
      linarith
  have hh0 : h 0 = 0 := expo_h_zero hαβ.ne s; have hh1 : h 1 = 0 := expo_h_one α β s
  have hmain := expo_G_strictGlobalMax_zero_of_h_sign (s := s) (w := 0) (z := 1) le_rfl
    (fun θ hθ _ ↦ by linarith [hh_anti1 (hθ.le.trans h0_lt_θ₂.le) h0_lt_θ₂.le hθ, hh0])
    (fun θ hθ hθ1 _ ↦ (le_total θ θ₂).elim
      (fun hθ2 ↦ by linarith [hh_anti1 h0_lt_θ₂.le hθ2 hθ, hh0])
      (fun h2θ ↦ (lt_or_gt_of_ne hθ1).elim
        (fun hlt1 ↦ by linarith [hh_mono ⟨h2θ, hlt1.le⟩ ⟨hθ₂_lt1.le, le_rfl⟩ hlt1, hh1])
        (fun hgt1 ↦ by linarith [hh_anti2 le_rfl hgt1.le hgt1, hh1])))
  exact ⟨hmain.1, hmain.2.1⟩

/-- Valid first case of `lem:char1`: if `expo_Delta α β s ≤ 0` (`α < β`, `0 < s`,
`expoSInf α β ≤ s`), then `expo_G α β s 0 = 0` and `expo_G α β s θ < 0` for all `θ ≠ 0`. -/
theorem expo_G_le_zero_of_expoDelta_nonpos {α β s : ℝ} (hαβ : α < β) (hs : 0 < s)
    (hsinf : expoSInf α β ≤ s) (hΔ : expo_Delta α β s ≤ 0) :
    expo_G α β s 0 = 0 ∧ ∀ θ : ℝ, θ ≠ 0 → expo_G α β s θ < 0 := by
  let h' := deriv (expo_h α β s); let h'' := deriv^[2] (expo_h α β s)
  let h''' := deriv^[3] (expo_h α β s)
  have hh''_deriv : ∀ x, HasDerivAt h'' (h''' x) x := hasDerivAt_deriv_two_expo_h α β s
  let A := expo_A α β s; let B := expo_B α β s
  have hA_neg : A < 0 := by
    rw [show A = expo_A α β s from rfl, expo_A_def]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hs))
      (sq_pos_of_pos (sub_pos.mpr hαβ))
  let x₀ := -B / (2 * A)
  have h3_neg : ∀ x, x ≠ x₀ → h''' x < 0 := fun x hne ↦ by
    change deriv^[3] (expo_h α β s) x < 0; rw [expo_h_deriv_three]
    have h4A : 4 * A * expo_P α β s x = (2 * A * x + B) ^ 2 - expo_Delta α β s := by
      rw [expo_P_def, expo_Delta_def]; ring
    have hlin : 2 * A * x + B ≠ 0 := fun heq ↦ hne (by
      calc x = (2 * A * x) / (2 * A) := by field_simp [hA_neg.ne]
        _ = (-B) / (2 * A) := by rw [show 2 * A * x = -B by linarith [heq]]
        _ = x₀ := rfl)
    have hpos : 0 < 4 * A * expo_P α β s x := by rw [h4A]; linarith [sq_pos_of_ne_zero hlin, hΔ]
    have hP_neg : expo_P α β s x < 0 := by nlinarith
    exact mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hαβ) (exp_pos _)) hP_neg
  have h''_anti : StrictAnti h'' := by
    have hL := strictAntiOn_of_deriv_neg_except (convex_Iic x₀) x₀ hh''_deriv fun x _ h ↦ h3_neg x h
    have hR := strictAntiOn_of_deriv_neg_except (convex_Ici x₀) x₀ hh''_deriv fun x _ h ↦ h3_neg x h
    intro x y hxy; rcases lt_or_ge x x₀ with hxx₀ | hx₀x
    · exact (le_or_gt y x₀).elim (fun hyx₀ ↦ hL hxx₀.le hyx₀ hxy)
        (fun hx₀y ↦ (hR le_rfl hx₀y.le hx₀y).trans (hL hxx₀.le le_rfl hxx₀))
    · exact hR hx₀x (hx₀x.trans hxy.le) hxy
  obtain ⟨L, hL_pos⟩ : ∃ L : ℝ, 0 < h'' L := by
    obtain ⟨M, hM⟩ := eventually_atBot.mp ((tendsto_deriv_two_expo_h_atBot hαβ s).eventually
      (Ioi_mem_nhds (by linarith [sq_pos_of_pos hs] : s ^ 2 < 2 * s ^ 2)))
    exact ⟨M, lt_trans (sq_pos_of_pos hs) (mem_Ioi.mp (hM M le_rfl))⟩
  obtain ⟨R, hLR, hR_neg⟩ : ∃ R > L, h'' R < 0 := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      (tendsto_atBot.mp (tendsto_deriv_two_expo_h_atTop hαβ hs) (-1))
    exact ⟨max M (L + 1), by linarith [le_max_right M (L + 1)],
      by linarith [hM (max M (L + 1)) (le_max_left M (L + 1))]⟩
  obtain ⟨θ₁, _, hθ₁_eq⟩ := ivt_zero_of_pos_neg hLR (continuous_deriv_two_expo_h α β s)
    hL_pos hR_neg
  have hinc : StrictMonoOn h' (Iic θ₁) :=
    strictMonoOn_of_deriv_pos (convex_Iic θ₁) (continuous_deriv_expo_h α β s).continuousOn
      fun x hx ↦ by
        rw [interior_Iic] at hx; rw [(hh'_deriv α β s x).deriv]; change 0 < h'' x
        linarith [h''_anti hx, hθ₁_eq]
  have hdec : StrictAntiOn h' (Ici θ₁) :=
    strictAntiOn_of_deriv_neg (convex_Ici θ₁) (continuous_deriv_expo_h α β s).continuousOn
      fun x hx ↦ by
        rw [interior_Ici] at hx; rw [(hh'_deriv α β s x).deriv]; change h'' x < 0
        linarith [h''_anti hx, hθ₁_eq]
  exact expo_G_uniqueMax_of_h'_unimodal hαβ hs hsinf hinc hdec

private lemma ce_exp1_bounds : (2.7 : ℝ) < exp 1 ∧ exp 1 < (2.75 : ℝ) ∧
    exp (-1) < (1 / 2 : ℝ) ∧ 0 < expoMean 0 1 ∧ expoMean 0 1 < (1 / 2 : ℝ) := by
  have he_gt : (2.7 : ℝ) < exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_lt : exp 1 < (2.75 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_neg : exp (-1) < 1 / 2 := by
    rw [exp_neg, one_div]; exact inv_strictAnti₀ two_pos (by linarith)
  have hm_eq : expoMean 0 1 = (exp 1 - 2) / (exp 1 - 1) := by
    rw [expoMean_eq_pos (by norm_num), exp_zero]
    field_simp [show (1 : ℝ) - exp 1 ≠ 0 by linarith, show exp 1 - 1 ≠ 0 by linarith]; ring
  exact ⟨he_gt, he_lt, hexp_neg, by rw [hm_eq]; exact div_pos (by linarith) (by linarith),
    by rw [hm_eq, div_lt_div_iff₀ (by linarith) two_pos]; linarith⟩

/-- Witness parameters `(α, β, s) = (0, 1, 2)` for the counterexample to the second sentence of
`lem:char1`: `0 ≤ α < β`, `expoSInf 0 1 < 2`, and `0 < expo_Delta 0 1 2`. -/
theorem counterexample_char1_alpha_beta_s :
    (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 ∧ expoSInf 0 1 < 2 ∧ 0 < expo_Delta 0 1 2 := by
  rcases ce_exp1_bounds with ⟨he_gt, _, _, hm_pos, hm_lt⟩
  have hvar : expoVar 0 1 < 1 := by
    rw [expoVar_def, exp_zero, show (0 : ℝ) + 1 = 1 by norm_num,
      show (1 - 0 : ℝ) ^ 2 * exp 1 / (exp 1 - 1) ^ 2 = exp 1 / (exp 1 - 1) ^ 2 by ring]
    linarith [div_pos (exp_pos 1) (sq_pos_of_ne_zero (by linarith : exp 1 - 1 ≠ 0))]
  have hsinf : expoSInf 0 1 < 2 := by
    rw [expoSInf_def]
    calc √(expoVar 0 1) < √1 := Real.sqrt_lt_sqrt (expoVar_pos zero_lt_one).le hvar
      _ = 1 := Real.sqrt_one
      _ < 2 := by norm_num
  exact ⟨le_rfl, zero_lt_one, hsinf,
    by rw [expo_Delta_def, expo_A_def, expo_B_def, expo_C_def]; nlinarith⟩

private lemma ce_h'_zero_neg : deriv (expo_h 0 1 2) 0 < 0 := by
  rcases ce_exp1_bounds with ⟨_, _, hexp_neg, _, hm_lt⟩
  have hid : deriv (expo_h 0 1 2) 0 = 3 * exp (-1) - (4 - expoMean 0 1) := by
    rw [(hasDerivAt_expo_h 0 1 2 0).deriv, show ((0 : ℝ) - 1) * (1 - 0) = -1 by ring]; ring
  rw [hid]; linarith

/-- Sign of `expo_h 0 1 2` on `(-∞, 0)`: `0 < expo_h 0 1 2 θ` for all `θ < 0`. -/
theorem counterexample_char1_h_pos_neg {θ : ℝ} (hθ : θ < 0) : 0 < expo_h 0 1 2 θ := by
  rcases ce_exp1_bounds with ⟨_, _, hexp_neg, hm_pos, hm_lt⟩
  have h''_pos : ∀ x ≤ (0 : ℝ), 0 < deriv (deriv (expo_h 0 1 2)) x := fun x hx ↦ by
    have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ -x) 3
    have hpoly : ∑ i ∈ Finset.range 3, (-x) ^ i / ↑(i.factorial) = 1 + (-x) + (-x) ^ 2 / 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [hpoly] at hsum
    have hid : deriv (deriv (expo_h 0 1 2)) x =
        8 - (4 * (-x) ^ 2 - (11 + expoMean 0 1) * (-x) + expoMean 0 1) *
          exp (-1) * exp (-(-x)) := by
      rw [(hasDerivAt_deriv_expo_h 0 1 2 x).deriv]
      have : exp ((x - 1) * (1 - 0)) = exp (-1) * exp (-(-x)) := by rw [← exp_add]; congr 1; ring
      rw [this]; ring
    rw [hid]
    have hpoly_bd : 4 * (-x) ^ 2 - (11 + expoMean 0 1) * (-x) + expoMean 0 1 ≤ 8 * exp (-x) := by
      nlinarith
    have hprod : (4 * (-x) ^ 2 - (11 + expoMean 0 1) * (-x) + expoMean 0 1) *
        exp (-1) * exp (-(-x)) ≤ 4 := by
      calc (4 * (-x) ^ 2 - (11 + expoMean 0 1) * (-x) + expoMean 0 1) * exp (-1) * exp (-(-x))
          ≤ (8 * exp (-x)) * (exp (-1) * exp (-(-x))) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right hpoly_bd (mul_pos (exp_pos _) (exp_pos _)).le
        _ = 8 * exp (-1) * (exp (-x) * exp (-(-x))) := by ring
        _ = 8 * exp (-1) := by rw [← exp_add, add_neg_cancel, exp_zero, mul_one]
        _ ≤ 4 := by linarith
    linarith
  have h'mono : StrictMonoOn (deriv (expo_h 0 1 2)) (Iic 0) :=
    strictMonoOn_of_deriv_pos (convex_Iic 0) (continuous_deriv_expo_h 0 1 2).continuousOn
      fun x hx ↦ by rw [interior_Iic] at hx; rw [(hh'_deriv 0 1 2 x).deriv]; exact h''_pos x hx.le
  have h'neg : ∀ x ≤ (0 : ℝ), deriv (expo_h 0 1 2) x < 0 := fun x hx ↦
    (eq_or_lt_of_le hx).elim (fun r ↦ r ▸ ce_h'_zero_neg)
      (fun hlt ↦ (h'mono hx le_rfl hlt).trans ce_h'_zero_neg)
  have hanti : StrictAntiOn (expo_h 0 1 2) (Iic 0) :=
    strictAntiOn_of_deriv_neg (convex_Iic 0) (continuous_expo_h 0 1 2).continuousOn
      fun x hx ↦ by rw [interior_Iic] at hx; rw [(hh_deriv 0 1 2 x).deriv]; exact h'neg x hx.le
  have h0eq : expo_h 0 1 2 0 = 0 := expo_h_zero (by norm_num) 2
  linarith [hanti hθ.le le_rfl hθ]

/-- Sign of `expo_h 0 1 2` on `(0, +∞) \ {1}`: `expo_h 0 1 2 θ < 0` for `θ > 0`, `θ ≠ 1`. -/
theorem counterexample_char1_h_neg_pos {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≠ 1) :
    expo_h 0 1 2 θ < 0 := by
  rcases ce_exp1_bounds with ⟨_, _, hexp_neg, hm_pos, hm_lt⟩
  let h := expo_h 0 1 2; let h' := deriv h; let h'' := deriv^[2] (expo_h 0 1 2)
  have h'''_neg : ∀ x ≥ (0 : ℝ), deriv^[3] (expo_h 0 1 2) x < 0 := fun x _ ↦ by
    rw [expo_h_deriv_three]
    have hpoly : expo_P 0 1 2 x < 0 := by
      rw [expo_P_def, expo_A_def, expo_B_def, expo_C_def]; nlinarith [sq_nonneg x]
    exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (exp_pos _)) hpoly
  have h''_anti : StrictAntiOn h'' (Ici 0) :=
    strictAntiOn_of_deriv_neg (convex_Ici 0) (continuous_deriv_two_expo_h 0 1 2).continuousOn
      fun x hx ↦ by
        rw [interior_Ici] at hx; rw [(hasDerivAt_deriv_two_expo_h 0 1 2 x).deriv]
        exact h'''_neg x hx.le
  have h''0 : 0 < h'' 0 := by
    have hid : h'' 0 = -expoMean 0 1 * exp (-1) + 8 := by
      change deriv (deriv (expo_h 0 1 2)) 0 = _
      rw [(hasDerivAt_deriv_expo_h 0 1 2 0).deriv, show ((0 : ℝ) - 1) * (1 - 0) = -1 by ring]; ring
    rw [hid]; nlinarith
  have h''1 : h'' 1 < 0 := by
    have hid : h'' 1 = -7 - 2 * expoMean 0 1 := by
      change deriv (deriv (expo_h 0 1 2)) 1 = _
      rw [(hasDerivAt_deriv_expo_h 0 1 2 1).deriv, show ((1 : ℝ) - 1) * (1 - 0) = 0 by ring,
        exp_zero]; ring
    rw [hid]; linarith
  obtain ⟨θ₁, hθ₁, hθ₁_eq⟩ := ivt_zero_of_pos_neg zero_lt_one (continuous_deriv_two_expo_h 0 1 2)
    h''0 h''1
  have h'mono : StrictMonoOn h' (Icc 0 θ₁) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 θ₁) (continuous_deriv_expo_h 0 1 2).continuousOn
      fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(hh'_deriv 0 1 2 x).deriv]; change 0 < h'' x
        linarith [h''_anti hx.1.le hθ₁.1.le hx.2, hθ₁_eq]
  have h'anti : StrictAntiOn h' (Ici θ₁) :=
    strictAntiOn_of_deriv_neg (convex_Ici θ₁) (continuous_deriv_expo_h 0 1 2).continuousOn
      fun x hx ↦ by
        rw [interior_Ici] at hx; rw [(hh'_deriv 0 1 2 x).deriv]; change h'' x < 0
        linarith [h''_anti hθ₁.1.le (hθ₁.1.le.trans hx.le) hx, hθ₁_eq]
  have h'1 : h' 1 = 0 := expo_h_deriv_one 0 1 2
  have h'θ₁_pos : 0 < h' θ₁ := by have := h'anti le_rfl hθ₁.2.le hθ₁.2; linarith [h'1]
  obtain ⟨θ₂, hθ₂, hθ₂_eq⟩ := ivt_zero_of_neg_pos hθ₁.1 (continuous_deriv_expo_h 0 1 2)
    ce_h'_zero_neg h'θ₁_pos
  have hh_anti1 : StrictAntiOn h (Icc 0 θ₂) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 θ₂) (continuous_expo_h 0 1 2).continuousOn
      fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(hh_deriv 0 1 2 x).deriv]
        have := h'mono ⟨hx.1.le, hx.2.le.trans hθ₂.2.le⟩ ⟨hθ₂.1.le, hθ₂.2.le⟩ hx.2
        linarith [hθ₂_eq]
  have hh_mono : StrictMonoOn h (Icc θ₂ 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc θ₂ 1) (continuous_expo_h 0 1 2).continuousOn
      fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(hh_deriv 0 1 2 x).deriv]
        exact pos_of_mono_anti hθ₂.2.le hθ₁.2.le (h'mono.mono (Icc_subset_Icc_left hθ₂.1.le))
          (h'anti.mono Icc_subset_Ici_self) hθ₂_eq.ge h'1.ge x hx
  have hh_anti2 : StrictAntiOn h (Ici 1) :=
    strictAntiOn_of_deriv_neg (convex_Ici 1) (continuous_expo_h 0 1 2).continuousOn
      fun x hx ↦ by
        rw [interior_Ici] at hx; rw [(hh_deriv 0 1 2 x).deriv]
        have := h'anti hθ₁.2.le (hθ₁.2.le.trans hx.le) hx; linarith [h'1]
  have hh0 : h 0 = 0 := expo_h_zero (by norm_num : (0 : ℝ) ≠ 1) 2
  have hh1 : h 1 = 0 := expo_h_one 0 1 2
  rcases le_or_gt θ θ₂ with hθ2 | h2θ
  · linarith [hh_anti1 ⟨le_rfl, hθ₂.1.le⟩ ⟨hθ.le, hθ2⟩ hθ, hh0]
  · exact (lt_or_gt_of_ne hθ1).elim
      (fun hlt1 ↦ by
        linarith [hh_mono ⟨h2θ.le, hlt1.le⟩ ⟨(hθ₂.2.trans hθ₁.2).le, le_rfl⟩ hlt1, hh1])
      (fun hgt1 ↦ by linarith [hh_anti2 le_rfl hgt1.le hgt1, hh1])

/-- Counterexample refuting the second sentence of `lem:char1` in the source preprint: for
`(α, β, s) = (0, 1, 2)`, `expo_G 0 1 2` has a unique local maximum at `θ = 0` and no nonzero
local maximum. -/
theorem counterexample_char1_unique_localMax :
    IsLocalMax (expo_G 0 1 2) 0 ∧ (∀ θ : ℝ, IsLocalMax (expo_G 0 1 2) θ → θ = 0) ∧
      ¬ ∃ θ_c : ℝ, θ_c ≠ 0 ∧ IsLocalMax (expo_G 0 1 2) θ_c := by
  have hmain := expo_G_strictGlobalMax_zero_of_h_sign (α := 0) (β := 1) (s := 2) (w := 0) (z := 1)
    le_rfl (fun θ hθ _ ↦ counterexample_char1_h_pos_neg hθ)
    (fun θ hθ h1 _ ↦ counterexample_char1_h_neg_pos hθ h1)
  exact ⟨hmain.2.2.1, hmain.2.2.2, fun ⟨θ, hne, hloc⟩ ↦ hne (hmain.2.2.2 θ hloc)⟩

private lemma expo_G_char_of_h_three_monotone {α β s b₁ b₂ : ℝ} (hαβ : α < β) (hb : b₁ < b₂)
    (hs0 : deriv (expo_h α β s) 0 < 0) (hanti1 : StrictAntiOn (expo_h α β s) (Iic b₁))
    (hmono : StrictMonoOn (expo_h α β s) (Icc b₁ b₂))
    (hanti2 : StrictAntiOn (expo_h α β s) (Ici b₂))
    (h'nonneg : ∀ x ∈ Icc b₁ b₂, 0 ≤ deriv (expo_h α β s) x)
    (htop : Tendsto (expo_h α β s) atTop atBot) :
    (∀ θ : ℝ, θ ≠ 0 → expo_G α β s θ < 0) ∨
      ∃ θ_c : ℝ, θ_c ≠ 0 ∧ IsLocalMax (expo_G α β s) θ_c ∧
        ((∀ θ : ℝ, expo_G α β s θ ≤ 0) ↔ expo_G α β s θ_c ≤ 0) := by
  let h := expo_h α β s
  have hh0 : h 0 = 0 := expo_h_zero hαβ.ne s; have hh1 : h 1 = 0 := expo_h_one α β s
  rcases le_or_gt 1 b₁ with h1b₁ | hb₁1
  · exfalso; linarith [hanti1 (by linarith : (0 : ℝ) ≤ b₁) h1b₁ zero_lt_one]
  · have h0_lt_b₁ : 0 < b₁ := by
      by_contra! hb₁0
      by_cases h0in : (0 : ℝ) ∈ Icc b₁ b₂
      · linarith [h'nonneg 0 h0in]
      · have hgt : b₂ < 0 := lt_of_not_ge fun hle ↦ h0in ⟨hb₁0, hle⟩
        linarith [hanti2 hgt.le (hgt.trans zero_lt_one).le zero_lt_one]
    rcases lt_trichotomy 1 b₂ with h1b₂ | rfl | hb₂1
    · have hb₂_pos : 0 < h b₂ := by linarith [hmono ⟨hb₁1.le, h1b₂.le⟩ ⟨hb.le, le_rfl⟩ h1b₂, hh1]
      obtain ⟨M, hM_gt, hM_neg⟩ : ∃ M > b₂, h M < 0 := by
        obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atBot.mp htop (-1))
        exact ⟨max N (b₂ + 1), by linarith [le_max_right N (b₂ + 1)],
          by linarith [hN (max N (b₂ + 1)) (le_max_left N (b₂ + 1))]⟩
      obtain ⟨θ_c, hθ_c, hθ_c_eq⟩ := ivt_zero_of_pos_neg hM_gt (continuous_expo_h α β s)
        hb₂_pos hM_neg
      exact Or.inr ⟨θ_c, (zero_lt_one.trans (h1b₂.trans hθ_c.1)).ne',
        expo_G_secondLocalMax_of_h_sign (s := s) zero_lt_one (h1b₂.trans hθ_c.1)
          (fun θ hθ ↦ by linarith [hanti1 (hθ.le.trans h0_lt_b₁.le) h0_lt_b₁.le hθ, hh0])
          (fun θ hθ _ ↦ le_zero_of_anti_mono h0_lt_b₁.le hb₁1.le
            (hanti1.mono Icc_subset_Iic_self) (hmono.mono (Icc_subset_Icc_right h1b₂.le))
            hh0.le hh1.le θ ⟨hθ.1.le, hθ.2.le⟩)
          (fun θ hθ _ ↦ ge_zero_of_mono_anti h1b₂.le hθ_c.1.le
            (hmono.mono (Icc_subset_Icc_left hb₁1.le)) (hanti2.mono Icc_subset_Ici_self)
            hh1.ge hθ_c_eq.ge θ ⟨hθ.1.le, hθ.2.le⟩)
          (fun θ hθ _ ↦ by linarith [hanti2 hθ_c.1.le (hθ_c.1.le.trans hθ.le) hθ, hθ_c_eq])⟩
    · exact Or.inl (expo_G_strictGlobalMax_zero_of_h_sign (s := s) (w := 0) (z := 1) le_rfl
        (fun θ hθ _ ↦ by linarith [hanti1 (hθ.le.trans h0_lt_b₁.le) h0_lt_b₁.le hθ, hh0])
        (fun θ hθ hθ1 _ ↦ (le_total θ b₁).elim
          (fun h ↦ by linarith [hanti1 h0_lt_b₁.le h hθ, hh0])
          (fun h ↦ (lt_or_gt_of_ne hθ1).elim
            (fun hlt1 ↦ by linarith [hmono ⟨h, hlt1.le⟩ ⟨hb₁1.le, le_rfl⟩ hlt1, hh1])
            (fun hgt1 ↦ by linarith [hanti2 le_rfl hgt1.le hgt1, hh1])))).2.1
    · have hb₁_neg : h b₁ < 0 := by linarith [hanti1 h0_lt_b₁.le le_rfl h0_lt_b₁, hh0]
      have hb₂_pos : 0 < h b₂ := by linarith [hanti2 le_rfl hb₂1.le hb₂1, hh1]
      obtain ⟨c₁, hc₁, hc₁_eq⟩ := ivt_zero_of_neg_pos hb (continuous_expo_h α β s) hb₁_neg hb₂_pos
      exact Or.inr ⟨1, one_ne_zero,
        expo_G_secondLocalMax_of_h_sign (s := s) (h0_lt_b₁.trans hc₁.1) (hc₁.2.trans hb₂1)
          (fun θ hθ ↦ by linarith [hanti1 (hθ.le.trans h0_lt_b₁.le) h0_lt_b₁.le hθ, hh0])
          (fun θ hθ _ ↦ le_zero_of_anti_mono h0_lt_b₁.le hc₁.1.le
            (hanti1.mono Icc_subset_Iic_self) (hmono.mono (Icc_subset_Icc_right hc₁.2.le))
            hh0.le hc₁_eq.le θ ⟨hθ.1.le, hθ.2.le⟩)
          (fun θ hθ _ ↦ ge_zero_of_mono_anti hc₁.2.le hb₂1.le
            (hmono.mono (Icc_subset_Icc_left hc₁.1.le)) (hanti2.mono Icc_subset_Ici_self)
            hc₁_eq.ge hh1.ge θ ⟨hθ.1.le, hθ.2.le⟩)
          (fun θ hθ _ ↦ by linarith [hanti2 hb₂1.le (hb₂1.le.trans hθ.le) hθ, hh1])⟩

private lemma expo_G_char_of_three_h''_roots {α β s a₁ a₂ a₃ : ℝ} (hαβ : α < β) (hs : 0 < s)
    (hs0 : deriv (expo_h α β s) 0 < 0) (ha12 : a₁ < a₂) (ha23 : a₂ < a₃)
    (h'mono1 : StrictMonoOn (deriv (expo_h α β s)) (Iic a₁))
    (h'anti1 : StrictAntiOn (deriv (expo_h α β s)) (Icc a₁ a₂))
    (h'mono2 : StrictMonoOn (deriv (expo_h α β s)) (Icc a₂ a₃))
    (h'anti2 : StrictAntiOn (deriv (expo_h α β s)) (Ici a₃)) :
    (∀ θ : ℝ, θ ≠ 0 → expo_G α β s θ < 0) ∨
      ∃ θ_c : ℝ, θ_c ≠ 0 ∧ IsLocalMax (expo_G α β s) θ_c ∧
        ((∀ θ : ℝ, expo_G α β s θ ≤ 0) ↔ expo_G α β s θ_c ≤ 0) := by
  let h := expo_h α β s; let h' := deriv h
  have hh0 : h 0 = 0 := expo_h_zero hαβ.ne s; have hh1 : h 1 = 0 := expo_h_one α β s
  have htop := tendsto_expo_h_atTop hαβ hs
  have h'bot : ∃ L < a₁, h' L < 0 := by
    obtain ⟨M, hM⟩ := eventually_atBot.mp
      (tendsto_atBot.mp (tendsto_deriv_expo_h_atBot hαβ hs) (-1))
    exact ⟨min M (a₁ - 1), (min_le_right _ _).trans_lt (by linarith),
      by linarith [hM (min M (a₁ - 1)) (min_le_left M (a₁ - 1))]⟩
  have h'top : ∃ R > a₃, h' R < 0 := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      (tendsto_atBot.mp (tendsto_deriv_expo_h_atTop hαβ hs) (-1))
    exact ⟨max M (a₃ + 1), by linarith [le_max_right M (a₃ + 1)],
      by linarith [hM (max M (a₃ + 1)) (le_max_left M (a₃ + 1))]⟩
  by_cases ha1_le : h' a₁ ≤ 0 ∧ h' a₃ ≤ 0
  · exfalso
    have hL := strictAntiOn_of_deriv_neg_except (convex_Iic a₂) a₁ (hh_deriv α β s)
      fun x hx hxa ↦ by
        rw [interior_Iic] at hx
        exact (lt_or_gt_of_ne hxa).elim (fun hlt ↦ (h'mono1 hlt.le le_rfl hlt).trans_le ha1_le.1)
          (fun hgt ↦ (h'anti1 ⟨le_rfl, ha12.le⟩ ⟨hgt.le, hx.le⟩ hgt).trans_le ha1_le.1)
    have hR := strictAntiOn_of_deriv_neg_except (convex_Ici a₂) a₃ (hh_deriv α β s)
      fun x hx hxa ↦ by
        rw [interior_Ici] at hx
        exact (lt_or_gt_of_ne hxa).elim
          (fun hlt ↦ (h'mono2 ⟨hx.le, hlt.le⟩ ⟨ha23.le, le_rfl⟩ hlt).trans_le ha1_le.2)
          (fun hgt ↦ (h'anti2 le_rfl hgt.le hgt).trans_le ha1_le.2)
    have hanti : StrictAnti h := fun x y hxy ↦
      (lt_or_ge x a₂).elim (fun hxa ↦ (le_or_gt y a₂).elim (fun hya ↦ hL hxa.le hya hxy)
        (fun hay ↦ (hR le_rfl hay.le hay).trans (hL hxa.le le_rfl hxa)))
        (fun hax ↦ hR hax (hax.trans hxy.le) hxy)
    linarith [hanti zero_lt_one, hh0, hh1]
  rcases le_or_gt 0 (h' a₂) with ha2_nn | ha2_neg
  · have ha1_pos : 0 < h' a₁ := ha2_nn.trans_lt (h'anti1 ⟨le_rfl, ha12.le⟩ ⟨ha12.le, le_rfl⟩ ha12)
    have ha3_pos : 0 < h' a₃ := ha2_nn.trans_lt (h'mono2 ⟨le_rfl, ha23.le⟩ ⟨ha23.le, le_rfl⟩ ha23)
    obtain ⟨L, hL, hL_neg⟩ := h'bot; obtain ⟨R, hR, hR_neg⟩ := h'top
    obtain ⟨b₁, hb₁, hb₁_eq⟩ := ivt_zero_of_neg_pos hL (continuous_deriv_expo_h α β s)
      hL_neg ha1_pos
    obtain ⟨b₂, hb₂, hb₂_eq⟩ := ivt_zero_of_pos_neg hR (continuous_deriv_expo_h α β s)
      ha3_pos hR_neg
    have hpos_mid : ∀ x ∈ Ioo b₁ b₂, x ≠ a₂ → 0 < h' x := fun x hx hxa ↦
      (lt_or_gt_of_ne hxa).elim
        (fun hlt ↦ pos_of_mono_anti hb₁.2.le ha12.le (h'mono1.mono Icc_subset_Iic_self)
          h'anti1 hb₁_eq.ge ha2_nn x ⟨hx.1, hlt⟩)
        (fun hgt ↦ pos_of_mono_anti ha23.le hb₂.1.le h'mono2
          (h'anti2.mono Icc_subset_Ici_self) ha2_nn hb₂_eq.ge x ⟨hgt, hx.2⟩)
    exact expo_G_char_of_h_three_monotone hαβ (hb₁.2.trans (ha12.trans (ha23.trans hb₂.1))) hs0
      (strictAntiOn_of_deriv_neg_except (convex_Iic b₁) b₁ (hh_deriv α β s) fun x hx _ ↦ by
        rw [interior_Iic] at hx
        have := h'mono1 (hx.le.trans hb₁.2.le) hb₁.2.le hx; linarith [hb₁_eq])
      (strictMonoOn_of_deriv_pos_except (convex_Icc b₁ b₂) a₂ (hh_deriv α β s) fun x hx hxa ↦ by
        rw [interior_Icc] at hx; exact hpos_mid x hx hxa)
      (strictAntiOn_of_deriv_neg_except (convex_Ici b₂) b₂ (hh_deriv α β s) fun x hx _ ↦ by
        rw [interior_Ici] at hx
        have := h'anti2 hb₂.1.le (hb₂.1.le.trans hx.le) hx; linarith [hb₂_eq])
      (fun x hx ↦ by
        rcases eq_or_ne x b₁ with rfl | hb1; · exact hb₁_eq.ge
        rcases eq_or_ne x b₂ with rfl | hb2; · exact hb₂_eq.ge
        rcases eq_or_ne x a₂ with rfl | ha2; · exact ha2_nn
        exact (hpos_mid x ⟨lt_of_le_of_ne hx.1 hb1.symm, lt_of_le_of_ne hx.2 hb2⟩ ha2).le) htop
  · have hcases : (0 < h' a₁ ∧ h' a₃ ≤ 0) ∨ (h' a₁ ≤ 0 ∧ 0 < h' a₃) ∨ (0 < h' a₁ ∧ 0 < h' a₃) := by
      push Not at ha1_le
      exact (lt_or_ge 0 (h' a₁)).elim (fun ha1 ↦ (lt_or_ge 0 (h' a₃)).elim
        (fun ha3 ↦ Or.inr (Or.inr ⟨ha1, ha3⟩)) (fun ha3 ↦ Or.inl ⟨ha1, ha3⟩))
        (fun ha1 ↦ Or.inr (Or.inl ⟨ha1, ha1_le ha1⟩))
    rcases hcases with ⟨ha1_pos, ha3_nonpos⟩ | ⟨ha1_nonpos, ha3_pos⟩ | ⟨ha1_pos, ha3_pos⟩
    · obtain ⟨L, hL, hL_neg⟩ := h'bot
      obtain ⟨b₁, hb₁, hb₁_eq⟩ := ivt_zero_of_neg_pos hL (continuous_deriv_expo_h α β s)
        hL_neg ha1_pos
      obtain ⟨b₂, hb₂, hb₂_eq⟩ := ivt_zero_of_pos_neg ha12 (continuous_deriv_expo_h α β s)
        ha1_pos ha2_neg
      exact expo_G_char_of_h_three_monotone hαβ (hb₁.2.trans hb₂.1) hs0
        (strictAntiOn_of_deriv_neg_except (convex_Iic b₁) b₁ (hh_deriv α β s) fun x hx _ ↦ by
          rw [interior_Iic] at hx
          have := h'mono1 (hx.le.trans hb₁.2.le) hb₁.2.le hx; linarith [hb₁_eq])
        (strictMonoOn_of_deriv_pos_except (convex_Icc b₁ b₂) a₁ (hh_deriv α β s) fun x hx _ ↦ by
          rw [interior_Icc] at hx; exact pos_of_mono_anti hb₁.2.le hb₂.1.le
            (h'mono1.mono Icc_subset_Iic_self) (h'anti1.mono (Icc_subset_Icc_right hb₂.2.le))
            hb₁_eq.ge hb₂_eq.ge x hx)
        (strictAntiOn_of_deriv_neg_except (convex_Ici b₂) a₃ (hh_deriv α β s) fun x hx hxa ↦ by
          rw [interior_Ici] at hx
          exact (le_total x a₂).elim
            (fun h2 ↦ by
              have := h'anti1 ⟨hb₂.1.le, hb₂.2.le⟩ ⟨hb₂.1.le.trans hx.le, h2⟩ hx
              linarith [hb₂_eq])
            (fun h2 ↦ (lt_or_gt_of_ne hxa).elim
              (fun h3 ↦ (h'mono2 ⟨h2, h3.le⟩ ⟨ha23.le, le_rfl⟩ h3).trans_le ha3_nonpos)
              (fun h3 ↦ (h'anti2 le_rfl h3.le h3).trans_le ha3_nonpos)))
        (fun x hx ↦ ge_zero_of_mono_anti hb₁.2.le hb₂.1.le (h'mono1.mono Icc_subset_Iic_self)
          (h'anti1.mono (Icc_subset_Icc_right hb₂.2.le)) hb₁_eq.ge hb₂_eq.ge x hx) htop
    · obtain ⟨R, hR, hR_neg⟩ := h'top
      obtain ⟨b₃, hb₃, hb₃_eq⟩ := ivt_zero_of_neg_pos ha23 (continuous_deriv_expo_h α β s)
        ha2_neg ha3_pos
      obtain ⟨b₄, hb₄, hb₄_eq⟩ := ivt_zero_of_pos_neg hR (continuous_deriv_expo_h α β s)
        ha3_pos hR_neg
      exact expo_G_char_of_h_three_monotone hαβ (hb₃.2.trans hb₄.1) hs0
        (strictAntiOn_of_deriv_neg_except (convex_Iic b₃) a₁ (hh_deriv α β s) fun x hx hxa ↦ by
          rw [interior_Iic] at hx
          exact (le_total a₂ x).elim
            (fun h2 ↦ by
              have := h'mono2 ⟨h2, hx.le.trans hb₃.2.le⟩ ⟨hb₃.1.le, hb₃.2.le⟩ hx
              linarith [hb₃_eq])
            (fun h2 ↦ (lt_or_gt_of_ne hxa).elim
              (fun h1 ↦ (h'mono1 h1.le le_rfl h1).trans_le ha1_nonpos)
              (fun h1 ↦ (h'anti1 ⟨le_rfl, ha12.le⟩ ⟨h1.le, h2⟩ h1).trans_le ha1_nonpos)))
        (strictMonoOn_of_deriv_pos_except (convex_Icc b₃ b₄) a₃ (hh_deriv α β s) fun x hx _ ↦ by
          rw [interior_Icc] at hx; exact pos_of_mono_anti hb₃.2.le hb₄.1.le
            (h'mono2.mono (Icc_subset_Icc_left hb₃.1.le)) (h'anti2.mono Icc_subset_Ici_self)
            hb₃_eq.ge hb₄_eq.ge x hx)
        (strictAntiOn_of_deriv_neg_except (convex_Ici b₄) b₄ (hh_deriv α β s) fun x hx _ ↦ by
          rw [interior_Ici] at hx
          have := h'anti2 hb₄.1.le (hb₄.1.le.trans hx.le) hx; linarith [hb₄_eq])
        (fun x hx ↦ ge_zero_of_mono_anti hb₃.2.le hb₄.1.le
          (h'mono2.mono (Icc_subset_Icc_left hb₃.1.le)) (h'anti2.mono Icc_subset_Ici_self)
          hb₃_eq.ge hb₄_eq.ge x hx) htop
    · obtain ⟨L, hL, hL_neg⟩ := h'bot; obtain ⟨R, hR, hR_neg⟩ := h'top
      obtain ⟨b₁, hb₁, hb₁_eq⟩ := ivt_zero_of_neg_pos hL (continuous_deriv_expo_h α β s)
        hL_neg ha1_pos
      obtain ⟨b₂, hb₂, hb₂_eq⟩ := ivt_zero_of_pos_neg ha12 (continuous_deriv_expo_h α β s)
        ha1_pos ha2_neg
      obtain ⟨b₃, hb₃, hb₃_eq⟩ := ivt_zero_of_neg_pos ha23 (continuous_deriv_expo_h α β s)
        ha2_neg ha3_pos
      obtain ⟨b₄, hb₄, hb₄_eq⟩ := ivt_zero_of_pos_neg hR (continuous_deriv_expo_h α β s)
        ha3_pos hR_neg
      have hb12 : b₁ < b₂ := hb₁.2.trans hb₂.1; have hb23 : b₂ < b₃ := hb₂.2.trans hb₃.1
      have hb34 : b₃ < b₄ := hb₃.2.trans hb₄.1
      have h'neg1 : ∀ x < b₁, h' x < 0 := fun x hx ↦ by
        have := h'mono1 (hx.le.trans hb₁.2.le) hb₁.2.le hx; linarith [hb₁_eq]
      have h'pos1 : ∀ x ∈ Ioo b₁ b₂, 0 < h' x := pos_of_mono_anti hb₁.2.le hb₂.1.le
        (h'mono1.mono Icc_subset_Iic_self) (h'anti1.mono (Icc_subset_Icc_right hb₂.2.le))
        hb₁_eq.ge hb₂_eq.ge
      have h'neg2 : ∀ x ∈ Ioo b₂ b₃, h' x < 0 := neg_of_anti_mono hb₂.2.le hb₃.1.le
        (h'anti1.mono (Icc_subset_Icc_left hb₂.1.le))
        (h'mono2.mono (Icc_subset_Icc_right hb₃.2.le)) hb₂_eq.le hb₃_eq.le
      have h'pos2 : ∀ x ∈ Ioo b₃ b₄, 0 < h' x := pos_of_mono_anti hb₃.2.le hb₄.1.le
        (h'mono2.mono (Icc_subset_Icc_left hb₃.1.le)) (h'anti2.mono Icc_subset_Ici_self)
        hb₃_eq.ge hb₄_eq.ge
      have h'neg3 : ∀ x > b₄, h' x < 0 := fun x hx ↦ by
        have := h'anti2 hb₄.1.le (hb₄.1.le.trans hx.le) hx; linarith [hb₄_eq]
      have hh_anti1 := strictAntiOn_of_deriv_neg_except (convex_Iic b₁) b₁ (hh_deriv α β s)
        fun x hx _ ↦ by rw [interior_Iic] at hx; exact h'neg1 x hx
      have hh_mono1 := strictMonoOn_of_deriv_pos_except (convex_Icc b₁ b₂) b₁ (hh_deriv α β s)
        fun x hx _ ↦ by rw [interior_Icc] at hx; exact h'pos1 x hx
      have hh_anti2 := strictAntiOn_of_deriv_neg_except (convex_Icc b₂ b₃) b₂ (hh_deriv α β s)
        fun x hx _ ↦ by rw [interior_Icc] at hx; exact h'neg2 x hx
      have hh_mono2 := strictMonoOn_of_deriv_pos_except (convex_Icc b₃ b₄) b₃ (hh_deriv α β s)
        fun x hx _ ↦ by rw [interior_Icc] at hx; exact h'pos2 x hx
      have hh_anti3 := strictAntiOn_of_deriv_neg_except (convex_Ici b₄) b₄ (hh_deriv α β s)
        fun x hx _ ↦ by rw [interior_Ici] at hx; exact h'neg3 x hx
      have h1_mem : (1 : ℝ) = b₁ ∨ 1 = b₂ ∨ 1 = b₃ ∨ 1 = b₄ := by
        have h'1 : h' 1 = 0 := expo_h_deriv_one α β s
        by_contra! hne; rcases hne with ⟨h1, h2, h3, h4⟩
        rcases lt_or_gt_of_ne h1 with hlt1 | hgt1
        · exact (h'neg1 1 hlt1).ne h'1
        · rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
          · exact (h'pos1 1 ⟨hgt1, hlt2⟩).ne' h'1
          · rcases lt_or_gt_of_ne h3 with hlt3 | hgt3
            · exact (h'neg2 1 ⟨hgt2, hlt3⟩).ne h'1
            · exact (lt_or_gt_of_ne h4).elim (fun hlt4 ↦ (h'pos2 1 ⟨hgt3, hlt4⟩).ne' h'1)
                (fun hgt4 ↦ (h'neg3 1 hgt4).ne h'1)
      have htop_witness : ∀ bound : ℝ, ∃ M > bound, h M < 0 := fun bound ↦ by
        obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atBot.mp htop (-1))
        exact ⟨max N (bound + 1), by linarith [le_max_right N (bound + 1)],
          by linarith [hN (max N (bound + 1)) (le_max_left N (bound + 1))]⟩
      rcases h1_mem with h1 | h1 | h1 | h1
      · exfalso; linarith [hh_anti1 (show (0 : ℝ) ≤ b₁ by linarith) h1.le zero_lt_one]
      · subst h1
        have h0b₁ : 0 < b₁ := by
          by_contra! h0; rcases eq_or_lt_of_le h0 with rfl | hlt
          · exact absurd hb₁_eq hs0.ne
          · linarith [h'pos1 0 ⟨hlt, zero_lt_one⟩]
        have hb₃_neg : h b₃ < 0 := by
          linarith [hh_anti2 ⟨le_rfl, hb23.le⟩ ⟨hb23.le, le_rfl⟩ hb23, hh1]
        rcases le_or_gt (h b₄) 0 with hb₄_le | hb₄_pos
        · exact Or.inl (expo_G_strictGlobalMax_zero_of_h_sign (s := s) (w := 0) (z := b₄) le_rfl
            (fun θ hθ _ ↦ by linarith [hh_anti1 (hθ.le.trans h0b₁.le) h0b₁.le hθ, hh0])
            (fun θ hθ hθ1 hθ4 ↦ (le_total θ b₁).elim
              (fun h1 ↦ by linarith [hh_anti1 h0b₁.le h1 hθ, hh0])
              (fun h1 ↦ (lt_or_gt_of_ne hθ1).elim
                (fun hlt1 ↦ by linarith [hh_mono1 ⟨h1, hlt1.le⟩ ⟨hb12.le, le_rfl⟩ hlt1, hh1])
                (fun hgt1 ↦ (le_total θ b₃).elim
                  (fun h3 ↦ by linarith [hh_anti2 ⟨le_rfl, hb23.le⟩ ⟨hgt1.le, h3⟩ hgt1, hh1])
                  (fun h3 ↦ (lt_or_gt_of_ne hθ4).elim
                    (fun hlt4 ↦ (hh_mono2 ⟨h3, hlt4.le⟩ ⟨hb34.le, le_rfl⟩ hlt4).trans_le hb₄_le)
                    (fun hgt4 ↦ (hh_anti3 le_rfl hgt4.le hgt4).trans_le hb₄_le)))))).2.1
        · obtain ⟨c₂, hc₂, hc₂_eq⟩ := ivt_zero_of_neg_pos hb34 (continuous_expo_h α β s)
            hb₃_neg hb₄_pos
          obtain ⟨M, hM_gt, hM_neg⟩ := htop_witness b₄
          obtain ⟨c₃, hc₃, hc₃_eq⟩ := ivt_zero_of_pos_neg hM_gt (continuous_expo_h α β s)
            hb₄_pos hM_neg
          exact Or.inr ⟨c₃, (zero_lt_one.trans (hb23.trans (hc₂.1.trans (hc₂.2.trans hc₃.1)))).ne',
            expo_G_secondLocalMax_of_h_sign (s := s) (zero_lt_one.trans (hb23.trans hc₂.1))
              (hc₂.2.trans hc₃.1)
              (fun θ hθ ↦ by linarith [hh_anti1 (hθ.le.trans h0b₁.le) h0b₁.le hθ, hh0])
              (fun θ hθ _ ↦ (le_total θ 1).elim
                (fun h2 ↦ le_zero_of_anti_mono h0b₁.le hb12.le (hh_anti1.mono Icc_subset_Iic_self)
                  hh_mono1 hh0.le hh1.le θ ⟨hθ.1.le, h2⟩)
                (fun h2 ↦ le_zero_of_anti_mono hb23.le hc₂.1.le hh_anti2
                  (hh_mono2.mono (Icc_subset_Icc_right hc₂.2.le)) hh1.le hc₂_eq.le θ ⟨h2, hθ.2.le⟩))
              (fun θ hθ _ ↦ ge_zero_of_mono_anti hc₂.2.le hc₃.1.le
                (hh_mono2.mono (Icc_subset_Icc_left hc₂.1.le))
                (hh_anti3.mono Icc_subset_Ici_self) hc₂_eq.ge hc₃_eq.ge θ ⟨hθ.1.le, hθ.2.le⟩)
              (fun θ hθ _ ↦ by linarith [hh_anti3 hc₃.1.le (hc₃.1.le.trans hθ.le) hθ, hc₃_eq])⟩
      · subst h1
        have hb₂_pos : 0 < h b₂ := by
          linarith [hh_anti2 ⟨le_rfl, hb23.le⟩ ⟨hb23.le, le_rfl⟩ hb23, hh1]
        have hb₄_pos : 0 < h b₄ := by
          linarith [hh_mono2 ⟨le_rfl, hb34.le⟩ ⟨hb34.le, le_rfl⟩ hb34, hh1]
        have h0_lt_b₁ : 0 < b₁ := by
          by_contra! h0
          by_cases h0in : (0 : ℝ) ∈ Icc b₁ b₂
          · rcases eq_or_lt_of_le h0in.1 with h01 | h10
            · exact absurd (h01 ▸ hb₁_eq) hs0.ne
            · rcases eq_or_lt_of_le h0in.2 with h02 | h20
              · exact absurd (h02 ▸ hb₂_eq) hs0.ne
              · linarith [h'pos1 0 ⟨h10, h20⟩]
          · have h20 : b₂ < 0 := lt_of_not_ge fun hle ↦ h0in ⟨h0, hle⟩
            linarith [hh_anti2 ⟨h20.le, zero_lt_one.le⟩ ⟨hb23.le, le_rfl⟩ zero_lt_one, hh1]
        have hb₁_neg : h b₁ < 0 := by linarith [hh_anti1 h0_lt_b₁.le le_rfl h0_lt_b₁, hh0]
        obtain ⟨c₁, hc₁, hc₁_eq⟩ := ivt_zero_of_neg_pos hb12 (continuous_expo_h α β s)
          hb₁_neg hb₂_pos
        obtain ⟨M, hM_gt, hM_neg⟩ := htop_witness b₄
        obtain ⟨c₃, hc₃, hc₃_eq⟩ := ivt_zero_of_pos_neg hM_gt (continuous_expo_h α β s)
          hb₄_pos hM_neg
        exact Or.inr ⟨c₃, (zero_lt_one.trans (hb34.trans hc₃.1)).ne',
          expo_G_secondLocalMax_of_h_sign (s := s) (h0_lt_b₁.trans hc₁.1)
            ((hc₁.2.trans hb23).trans (hb34.trans hc₃.1))
            (fun θ hθ ↦ by linarith [hh_anti1 (hθ.le.trans h0_lt_b₁.le) h0_lt_b₁.le hθ, hh0])
            (fun θ hθ _ ↦ le_zero_of_anti_mono h0_lt_b₁.le hc₁.1.le
              (hh_anti1.mono Icc_subset_Iic_self) (hh_mono1.mono (Icc_subset_Icc_right hc₁.2.le))
              hh0.le hc₁_eq.le θ ⟨hθ.1.le, hθ.2.le⟩)
            (fun θ hθ _ ↦ (le_total θ 1).elim
              (fun h3 ↦ ge_zero_of_mono_anti hc₁.2.le hb23.le
                (hh_mono1.mono (Icc_subset_Icc_left hc₁.1.le)) hh_anti2
                hc₁_eq.ge hh1.ge θ ⟨hθ.1.le, h3⟩)
              (fun h3 ↦ ge_zero_of_mono_anti hb34.le hc₃.1.le hh_mono2
                (hh_anti3.mono Icc_subset_Ici_self) hh1.ge hc₃_eq.ge θ ⟨h3, hθ.2.le⟩))
            (fun θ hθ _ ↦ by linarith [hh_anti3 hc₃.1.le (hc₃.1.le.trans hθ.le) hθ, hc₃_eq])⟩
      · subst h1
        have hb₃_neg : h b₃ < 0 := by
          linarith [hh_mono2 ⟨le_rfl, hb34.le⟩ ⟨hb34.le, le_rfl⟩ hb34, hh1]
        rcases le_or_gt (h b₂) 0 with hb₂_le | hb₂_pos
        · have h0_lt_b₁ : 0 < b₁ := by
            by_contra! h0
            by_cases h0in : (0 : ℝ) ∈ Icc b₁ b₂
            · rcases eq_or_lt_of_le h0in.2 with h02 | h20
              · exact absurd (h02 ▸ hb₂_eq) hs0.ne
              · linarith [hh_mono1 ⟨h0, h20.le⟩ ⟨hb12.le, le_rfl⟩ h20]
            · have h20 : b₂ < 0 := lt_of_not_ge fun hle ↦ h0in ⟨h0, hle⟩
              exact (le_total 0 b₃).elim
                (fun h03 ↦ by linarith [hh_anti2 ⟨le_rfl, hb23.le⟩ ⟨h20.le, h03⟩ h20])
                (fun h30 ↦ by
                  linarith [hh_mono2 ⟨h30, zero_lt_one.le⟩ ⟨hb34.le, le_rfl⟩ zero_lt_one])
          exact Or.inl (expo_G_strictGlobalMax_zero_of_h_sign (s := s) (w := 0) (z := b₂) le_rfl
            (fun θ hθ _ ↦ by linarith [hh_anti1 (hθ.le.trans h0_lt_b₁.le) h0_lt_b₁.le hθ, hh0])
            (fun θ hθ hθ1 hθ2 ↦ (le_total θ b₁).elim
              (fun h1 ↦ by linarith [hh_anti1 h0_lt_b₁.le h1 hθ, hh0])
              (fun h1 ↦ (lt_or_gt_of_ne hθ2).elim
                (fun hlt2 ↦ (hh_mono1 ⟨h1, hlt2.le⟩ ⟨hb12.le, le_rfl⟩ hlt2).trans_le hb₂_le)
                (fun hgt2 ↦ (le_total θ b₃).elim
                  (fun h3 ↦ (hh_anti2 ⟨le_rfl, hb23.le⟩ ⟨hgt2.le, h3⟩ hgt2).trans_le hb₂_le)
                  (fun h3 ↦ (lt_or_gt_of_ne hθ1).elim
                    (fun hlt1 ↦ by linarith [hh_mono2 ⟨h3, hlt1.le⟩ ⟨hb34.le, le_rfl⟩ hlt1, hh1])
                    (fun hgt1 ↦ by linarith [hh_anti3 le_rfl hgt1.le hgt1, hh1])))))).2.1
        · obtain ⟨c₂, hc₂, hc₂_eq⟩ := ivt_zero_of_pos_neg hb23 (continuous_expo_h α β s)
            hb₂_pos hb₃_neg
          have h0_split : 0 < b₁ ∨ (0 = c₂ ∧ 0 ≤ h b₁) ∨ (0 = c₂ ∧ h b₁ < 0) := by
            rcases lt_or_ge 0 b₁ with h01 | h10
            · exact Or.inl h01
            · have h0_eq : 0 = c₂ := by
                by_contra h0ne
                by_cases h0in : (0 : ℝ) ∈ Icc b₁ b₂
                · rcases eq_or_lt_of_le h0in.1 with h01 | h10'
                  · exact absurd (h01 ▸ hb₁_eq) hs0.ne
                  · rcases eq_or_lt_of_le h0in.2 with h02 | h20
                    · exact absurd (h02 ▸ hb₂_eq) hs0.ne
                    · linarith [h'pos1 0 ⟨h10', h20⟩]
                · have h20 : b₂ < 0 := lt_of_not_ge fun hle ↦ h0in ⟨h10, hle⟩
                  rcases lt_or_gt_of_ne h0ne with hlt | hgt
                  · linarith [hh_anti2 ⟨h20.le, hlt.le.trans hc₂.2.le⟩ ⟨hc₂.1.le, hc₂.2.le⟩ hlt]
                  · exact (le_total 0 b₃).elim
                      (fun h03 ↦ by
                        linarith [hh_anti2 ⟨hc₂.1.le, hc₂.2.le⟩ ⟨hc₂.1.le.trans hgt.le, h03⟩ hgt])
                      (fun h30 ↦ by
                        linarith [hh_mono2 ⟨h30, zero_lt_one.le⟩ ⟨hb34.le, le_rfl⟩ zero_lt_one])
              exact Or.inr ((le_or_gt 0 (h b₁)).elim (fun hge ↦ Or.inl ⟨h0_eq, hge⟩)
                (fun hlt ↦ Or.inr ⟨h0_eq, hlt⟩))
          rcases h0_split with h01 | ⟨hc2_zero, hb1_nn⟩ | ⟨hc2_zero, hb1_neg⟩
          · have hb₁_neg : h b₁ < 0 := by linarith [hh_anti1 h01.le le_rfl h01, hh0]
            obtain ⟨c₁, hc₁, hc₁_eq⟩ := ivt_zero_of_neg_pos hb12 (continuous_expo_h α β s)
              hb₁_neg hb₂_pos
            exact Or.inr ⟨c₂, (h01.trans (hc₁.1.trans (hc₁.2.trans hc₂.1))).ne',
              expo_G_secondLocalMax_of_h_sign (s := s) (h01.trans hc₁.1) (hc₁.2.trans hc₂.1)
                (fun θ hθ ↦ by linarith [hh_anti1 (hθ.le.trans h01.le) h01.le hθ, hh0])
                (fun θ hθ _ ↦ le_zero_of_anti_mono h01.le hc₁.1.le
                  (hh_anti1.mono Icc_subset_Iic_self)
                  (hh_mono1.mono (Icc_subset_Icc_right hc₁.2.le))
                  hh0.le hc₁_eq.le θ ⟨hθ.1.le, hθ.2.le⟩)
                (fun θ hθ _ ↦ ge_zero_of_mono_anti hc₁.2.le hc₂.1.le
                  (hh_mono1.mono (Icc_subset_Icc_left hc₁.1.le))
                  (hh_anti2.mono (Icc_subset_Icc_right hc₂.2.le))
                  hc₁_eq.ge hc₂_eq.ge θ ⟨hθ.1.le, hθ.2.le⟩)
                (fun θ hθ _ ↦ (le_total θ 1).elim
                  (fun h4 ↦ le_zero_of_anti_mono hc₂.2.le hb34.le
                    (hh_anti2.mono (Icc_subset_Icc_left hc₂.1.le)) hh_mono2
                    hc₂_eq.le hh1.le θ ⟨hθ.le, h4⟩)
                  (fun h4 ↦ by linarith [hh_anti3.antitoneOn le_rfl h4 h4, hh1]))⟩
          · rw [← hc2_zero] at hc₂
            exact Or.inl (expo_G_strictGlobalMax_zero_of_h_sign (s := s) (w := b₁) (z := 1)
              (hb12.trans hc₂.1).le
              (fun θ hθ hθb ↦ (lt_or_gt_of_ne hθb).elim
                (fun h1 ↦ hb1_nn.trans_lt (hh_anti1 h1.le le_rfl h1))
                (fun h1 ↦ pos_of_mono_anti hb12.le hc₂.1.le hh_mono1
                  (hh_anti2.mono (Icc_subset_Icc_right hc₂.2.le)) hb1_nn hh0.ge θ ⟨h1, hθ⟩))
              (fun θ hθ hθ1 _ ↦ (le_total θ 1).elim
                (fun h4 ↦ neg_of_anti_mono hc₂.2.le hb34.le
                  (hh_anti2.mono (Icc_subset_Icc_left hc₂.1.le)) hh_mono2 hh0.le hh1.le θ
                  ⟨hθ, lt_of_le_of_ne h4 hθ1⟩)
                (fun h4 ↦ by
                  have hgt1 : 1 < θ := lt_of_le_of_ne h4 hθ1.symm
                  linarith [hh_anti3 le_rfl hgt1.le hgt1, hh1]))).2.1
          · rw [← hc2_zero] at hc₂
            obtain ⟨M, hM_lt, hM_pos⟩ : ∃ M < b₁, 0 < h M := by
              obtain ⟨N, hN⟩ := eventually_atBot.mp
                (tendsto_atTop.mp (tendsto_expo_h_atBot hαβ hs) 1)
              exact ⟨min N (b₁ - 1), (min_le_right _ _).trans_lt (by linarith),
                by linarith [hN (min N (b₁ - 1)) (min_le_left N (b₁ - 1))]⟩
            obtain ⟨d₁, hd₁, hd₁_eq⟩ := ivt_zero_of_pos_neg hM_lt (continuous_expo_h α β s)
              hM_pos hb1_neg
            obtain ⟨d₂, hd₂, hd₂_eq⟩ := ivt_zero_of_neg_pos hb12 (continuous_expo_h α β s)
              hb1_neg hb₂_pos
            exact Or.inr ⟨d₁, (hd₁.2.trans (hb12.trans hc₂.1)).ne,
              expo_G_secondLocalMax_neg_of_h_sign (s := s) (hd₁.2.trans hd₂.1) (hd₂.2.trans hc₂.1)
                (fun θ hθ ↦ by linarith [hh_anti1 (hθ.le.trans hd₁.2.le) hd₁.2.le hθ, hd₁_eq])
                (fun θ hθ ↦ le_zero_of_anti_mono hd₁.2.le hd₂.1.le
                  (hh_anti1.mono Icc_subset_Iic_self)
                  (hh_mono1.mono (Icc_subset_Icc_right hd₂.2.le))
                  hd₁_eq.le hd₂_eq.le θ ⟨hθ.1.le, hθ.2.le⟩)
                (fun θ hθ ↦ ge_zero_of_mono_anti hd₂.2.le hc₂.1.le
                  (hh_mono1.mono (Icc_subset_Icc_left hd₂.1.le))
                  (hh_anti2.mono (Icc_subset_Icc_right hc₂.2.le))
                  hd₂_eq.ge hh0.ge θ ⟨hθ.1.le, hθ.2.le⟩)
                (fun θ hθ _ ↦ (le_total θ 1).elim
                  (fun h4 ↦ le_zero_of_anti_mono hc₂.2.le hb34.le
                    (hh_anti2.mono (Icc_subset_Icc_left hc₂.1.le)) hh_mono2 hh0.le hh1.le θ
                    ⟨hθ.le, h4⟩)
                  (fun h4 ↦ by linarith [hh_anti3.antitoneOn le_rfl h4 h4, hh1]))⟩

/-- Repaired second case of `lem:char1`: if `0 < expo_Delta α β s` (`α < β`, `0 < s`,
`expoSInf α β ≤ s`), then either `expo_G α β s < 0` on `ℝ \ {0}`, or `expo_G α β s` has a nonzero
local maximum `θ_c` satisfying `(∀ θ, expo_G α β s θ ≤ 0) ↔ expo_G α β s θ_c ≤ 0`. -/
theorem expo_G_char_of_expoDelta_pos {α β s : ℝ} (hαβ : α < β) (hs : 0 < s)
    (hsinf : expoSInf α β ≤ s) (hΔ : 0 < expo_Delta α β s) :
    (∀ θ : ℝ, θ ≠ 0 → expo_G α β s θ < 0) ∨
      ∃ θ_c : ℝ, θ_c ≠ 0 ∧ IsLocalMax (expo_G α β s) θ_c ∧
        ((∀ θ : ℝ, expo_G α β s θ ≤ 0) ↔ expo_G α β s θ_c ≤ 0) := by
  let h := expo_h α β s; let h' := deriv h; let h'' := deriv^[2] (expo_h α β s)
  let h''' := deriv^[3] (expo_h α β s)
  have hh''_deriv : ∀ x, HasDerivAt h'' (h''' x) x := hasDerivAt_deriv_two_expo_h α β s
  rcases eq_or_lt_of_le hsinf with rfl | hsinf_lt
  · have h''0 : 0 < h'' 0 := by
      change 0 < deriv^[2] (expo_h α β (expoSInf α β)) 0; rw [expo_h_deriv_two_zero_sInf hαβ]
      exact div_pos (expoEpsilonPoly_pos (sub_pos.mpr hαβ))
        (mul_pos (exp_pos _) (sq_pos_of_ne_zero
          (sub_ne_zero.mpr (one_lt_exp_iff.mpr (sub_pos.mpr hαβ)).ne')))
    obtain ⟨ε, hε, hsub⟩ := nhds_basis_Ioo_pos (0 : ℝ) |>.mem_iff.mp
      ((continuous_deriv_two_expo_h α β (expoSInf α β)).continuousAt.preimage_mem_nhds
        (isOpen_Ioi.mem_nhds h''0))
    let δ : ℝ := min (ε / 2) (1 / 2); have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have h''_loc : ∀ x ∈ Icc 0 δ, 0 < h'' x := fun x hx ↦
      hsub ⟨by linarith [hx.1, hε], by linarith [hx.2, min_le_left (ε / 2) (1 / 2)]⟩
    have h'0 : h' 0 = 0 := by
      change deriv (expo_h α β (expoSInf α β)) 0 = 0
      rw [expo_h_deriv_zero hαβ, expoSInf_sq hαβ, sub_self, mul_zero]
    have h'_mono : StrictMonoOn h' (Icc 0 δ) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 δ) (continuous_deriv_expo_h α β _).continuousOn
        fun x hx ↦ by rw [(hh'_deriv α β _ x).deriv]; exact h''_loc x (interior_subset hx)
    have hh_mono : StrictMonoOn h (Icc 0 δ) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 δ) (continuous_expo_h α β _).continuousOn
        fun x hx ↦ by
          rw [interior_Icc] at hx; rw [(hh_deriv α β _ x).deriv]
          have := h'_mono ⟨le_rfl, hδ0.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1; linarith [h'0]
    have hG_mono : StrictMonoOn (expo_G α β (expoSInf α β)) (Icc 0 δ) :=
      expo_G_strictMonoOn_convex (convex_Icc 0 δ) fun θ hθ _ ↦ by
        rw [interior_Icc] at hθ; have := hh_mono ⟨le_rfl, hδ0.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1
        linarith [expo_h_zero hαβ.ne (expoSInf α β)]
    have hGδ_pos : 0 < expo_G α β (expoSInf α β) δ := by
      linarith [hG_mono ⟨le_rfl, hδ0.le⟩ ⟨hδ0.le, le_rfl⟩ hδ0, expo_G_zero α β (expoSInf α β)]
    obtain ⟨M, hM_gt, hM_neg⟩ : ∃ M > δ, expo_G α β (expoSInf α β) M < 0 := by
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_expo_G_atTop α β hs.ne').eventually
        (Iio_mem_nhds (sub_neg.mpr (exp_lt_exp.mpr hαβ))))
      exact ⟨max N (δ + 1), by linarith [le_max_right N (δ + 1)],
        mem_Iio.mp (hN (max N (δ + 1)) (le_max_left N (δ + 1)))⟩
    obtain ⟨θ_c, hθ_c_mem, hθ_c_max⟩ := isCompact_Icc.exists_isMaxOn
      ⟨(0 : ℝ), le_rfl, (hδ0.trans hM_gt).le⟩ (continuous_expo_G α β _).continuousOn
    have hGθ_pos : 0 < expo_G α β (expoSInf α β) θ_c :=
      lt_of_lt_of_le hGδ_pos (hθ_c_max ⟨hδ0.le, hM_gt.le⟩)
    have hθ_c_Ioo : θ_c ∈ Ioo 0 M := ⟨lt_of_le_of_ne hθ_c_mem.1 fun heq ↦ by
      rw [← heq, expo_G_zero] at hGθ_pos; exact lt_irrefl _ hGθ_pos,
      lt_of_le_of_ne hθ_c_mem.2 fun heq ↦ by rw [heq] at hGθ_pos; linarith⟩
    refine Or.inr ⟨θ_c, hθ_c_Ioo.1.ne', hθ_c_max.isLocalMax (Icc_mem_nhds hθ_c_Ioo.1 hθ_c_Ioo.2),
      ⟨fun hall ↦ hall θ_c, fun hle ↦ absurd (lt_of_lt_of_le hGθ_pos hle) (lt_irrefl _)⟩⟩
  · have hs0 : h' 0 < 0 := by
      change deriv (expo_h α β s) 0 < 0; rw [expo_h_deriv_zero hαβ]
      have hvar : expoVar α β < s ^ 2 := by
        rw [← expoSInf_sq hαβ]
        exact sq_lt_sq' (by linarith [Real.sqrt_nonneg (expoVar α β), expoSInf_def α β]) hsinf_lt
      exact mul_neg_of_pos_of_neg (div_pos (sub_pos.mpr (exp_lt_exp.mpr hαβ)) (exp_pos _))
        (sub_neg.mpr hvar)
    let A := expo_A α β s; let B := expo_B α β s
    have hA_neg : A < 0 := by
      rw [show A = expo_A α β s from rfl, expo_A_def]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hs))
        (sq_pos_of_pos (sub_pos.mpr hαβ))
    have hA_ne : expo_A α β s ≠ 0 := by dsimp only [A] at hA_neg; exact hA_neg.ne
    let r₀ := (-B + √(expo_Delta α β s)) / (2 * A); let r₁ := (-B - √(expo_Delta α β s)) / (2 * A)
    have hr01 : r₀ < r₁ := by
      dsimp only [r₀, r₁]; rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_lt_mul_of_neg_right (by linarith [Real.sqrt_pos.mpr hΔ])
        (inv_lt_zero.mpr (by linarith))
    have hP_fac : ∀ θ, expo_P α β s θ = A * (θ - r₀) * (θ - r₁) := fun θ ↦ by
      have hsq : (√(expo_Delta α β s)) ^ 2 = expo_Delta α β s := Real.sq_sqrt hΔ.le
      have hD : expo_Delta α β s = expo_B α β s ^ 2 - 4 * expo_A α β s * expo_C α β s :=
        expo_Delta_def α β s
      have hid : A * (θ - r₀) * (θ - r₁) =
          (4 * expo_A α β s ^ 2 * θ ^ 2 + 4 * expo_A α β s * expo_B α β s * θ +
            expo_B α β s ^ 2 - (√(expo_Delta α β s)) ^ 2) / (4 * expo_A α β s) := by
        dsimp only [r₀, r₁, A, B]; field_simp [hA_ne]; ring
      rw [hid, hsq, hD, expo_P_def]; field_simp [hA_ne]; ring
    have h3_eq : ∀ θ, h''' θ = (β - α) * exp ((θ - 1) * (β - α)) * (A * (θ - r₀) * (θ - r₁)) :=
      fun θ ↦ by change deriv^[3] (expo_h α β s) θ = _; rw [expo_h_deriv_three, hP_fac θ]
    have h3_neg_L : ∀ θ < r₀, h''' θ < 0 := fun θ hθ ↦ by
      rw [h3_eq]; exact mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hαβ) (exp_pos _))
        (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hA_neg (by linarith)) (by linarith))
    have h3_pos_M : ∀ θ ∈ Ioo r₀ r₁, 0 < h''' θ := fun θ hθ ↦ by
      rw [h3_eq]; exact mul_pos (mul_pos (sub_pos.mpr hαβ) (exp_pos _))
        (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hA_neg (by linarith [hθ.1]))
          (by linarith [hθ.2]))
    have h3_neg_R : ∀ θ > r₁, h''' θ < 0 := fun θ hθ ↦ by
      rw [h3_eq]; exact mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hαβ) (exp_pos _))
        (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hA_neg (by linarith)) (by linarith))
    have h''_anti1 := strictAntiOn_of_deriv_neg_except (convex_Iic r₀) r₀ hh''_deriv
      fun x hx _ ↦ by rw [interior_Iic] at hx; exact h3_neg_L x hx
    have h''_mono := strictMonoOn_of_deriv_pos_except (convex_Icc r₀ r₁) r₀ hh''_deriv
      fun x hx _ ↦ by rw [interior_Icc] at hx; exact h3_pos_M x hx
    have h''_anti2 := strictAntiOn_of_deriv_neg_except (convex_Ici r₁) r₁ hh''_deriv
      fun x hx _ ↦ by rw [interior_Ici] at hx; exact h3_neg_R x hx
    obtain ⟨L, hL_lt, hL_pos⟩ : ∃ L < r₀, 0 < h'' L := by
      obtain ⟨M, hM⟩ := eventually_atBot.mp ((tendsto_deriv_two_expo_h_atBot hαβ s).eventually
        (Ioi_mem_nhds (by linarith [sq_pos_of_pos hs] : s ^ 2 < 2 * s ^ 2)))
      exact ⟨min M (r₀ - 1), (min_le_right _ _).trans_lt (by linarith),
        lt_trans (sq_pos_of_pos hs) (mem_Ioi.mp (hM (min M (r₀ - 1)) (min_le_left M (r₀ - 1))))⟩
    obtain ⟨R, hR_gt, hR_neg⟩ : ∃ R > r₁, h'' R < 0 := by
      obtain ⟨M, hM⟩ := eventually_atTop.mp
        (tendsto_atBot.mp (tendsto_deriv_two_expo_h_atTop hαβ hs) (-1))
      exact ⟨max M (r₁ + 1), by linarith [le_max_right M (r₁ + 1)],
        by linarith [hM (max M (r₁ + 1)) (le_max_left M (r₁ + 1))]⟩
    rcases le_or_gt 0 (h'' r₀) with hr0 | hr0
    · have hr1 : 0 < h'' r₁ := hr0.trans_lt (h''_mono ⟨le_rfl, hr01.le⟩ ⟨hr01.le, le_rfl⟩ hr01)
      obtain ⟨θ₁, hθ₁, hθ₁_eq⟩ := ivt_zero_of_pos_neg hR_gt (continuous_deriv_two_expo_h α β s)
        hr1 hR_neg
      exact Or.inl (expo_G_uniqueMax_of_h'_unimodal hαβ hs hsinf
        (strictMonoOn_of_deriv_pos_except (convex_Iic θ₁) r₀ (hh'_deriv α β s) fun x hx hxr ↦ by
          rw [interior_Iic] at hx
          exact (lt_or_gt_of_ne hxr).elim (fun h ↦ hr0.trans_lt (h''_anti1 h.le le_rfl h))
            (fun h ↦ pos_of_mono_anti hr01.le hθ₁.1.le h''_mono
              (h''_anti2.mono Icc_subset_Ici_self) hr0 hθ₁_eq.ge x ⟨h, hx⟩))
        (strictAntiOn_of_deriv_neg_except (convex_Ici θ₁) θ₁ (hh'_deriv α β s) fun x hx _ ↦ by
          rw [interior_Ici] at hx; change h'' x < 0
          linarith [h''_anti2 hθ₁.1.le (hθ₁.1.le.trans hx.le) hx, hθ₁_eq])).2
    · rcases le_or_gt (h'' r₁) 0 with hr1 | hr1
      · obtain ⟨θ₁, hθ₁, hθ₁_eq⟩ := ivt_zero_of_pos_neg hL_lt (continuous_deriv_two_expo_h α β s)
          hL_pos hr0
        exact Or.inl (expo_G_uniqueMax_of_h'_unimodal hαβ hs hsinf
          (strictMonoOn_of_deriv_pos_except (convex_Iic θ₁) θ₁ (hh'_deriv α β s) fun x hx _ ↦ by
            rw [interior_Iic] at hx; change 0 < h'' x
            linarith [h''_anti1 (hx.le.trans hθ₁.2.le) hθ₁.2.le hx, hθ₁_eq])
          (strictAntiOn_of_deriv_neg_except (convex_Ici θ₁) r₁ (hh'_deriv α β s) fun x hx hxr ↦ by
            rw [interior_Ici] at hx
            exact (lt_or_gt_of_ne hxr).elim
              (fun h ↦ neg_of_anti_mono hθ₁.2.le hr01.le (h''_anti1.mono Icc_subset_Iic_self)
                h''_mono hθ₁_eq.le hr1 x ⟨hx, h⟩)
              (fun h ↦ (h''_anti2 le_rfl h.le h).trans_le hr1))).2
      · obtain ⟨a₁, ha₁, ha₁_eq⟩ := ivt_zero_of_pos_neg hL_lt (continuous_deriv_two_expo_h α β s)
          hL_pos hr0
        obtain ⟨a₂, ha₂, ha₂_eq⟩ := ivt_zero_of_neg_pos hr01 (continuous_deriv_two_expo_h α β s)
          hr0 hr1
        obtain ⟨a₃, ha₃, ha₃_eq⟩ := ivt_zero_of_pos_neg hR_gt (continuous_deriv_two_expo_h α β s)
          hr1 hR_neg
        exact expo_G_char_of_three_h''_roots hαβ hs hs0 (ha₁.2.trans ha₂.1) (ha₂.2.trans ha₃.1)
          (strictMonoOn_of_deriv_pos_except (convex_Iic a₁) a₁ (hh'_deriv α β s) fun x hx _ ↦ by
            rw [interior_Iic] at hx; change 0 < h'' x
            linarith [h''_anti1 (hx.le.trans ha₁.2.le) ha₁.2.le hx, ha₁_eq])
          (strictAntiOn_of_deriv_neg_except (convex_Icc a₁ a₂) r₀ (hh'_deriv α β s) fun x hx _ ↦ by
            rw [interior_Icc] at hx; exact neg_of_anti_mono ha₁.2.le ha₂.1.le
              (h''_anti1.mono Icc_subset_Iic_self) (h''_mono.mono (Icc_subset_Icc_right ha₂.2.le))
              ha₁_eq.le ha₂_eq.le x hx)
          (strictMonoOn_of_deriv_pos_except (convex_Icc a₂ a₃) r₁ (hh'_deriv α β s) fun x hx _ ↦ by
            rw [interior_Icc] at hx; exact pos_of_mono_anti ha₂.2.le ha₃.1.le
              (h''_mono.mono (Icc_subset_Icc_left ha₂.1.le)) (h''_anti2.mono Icc_subset_Ici_self)
              ha₂_eq.ge ha₃_eq.ge x hx)
          (strictAntiOn_of_deriv_neg_except (convex_Ici a₃) a₃ (hh'_deriv α β s) fun x hx _ ↦ by
            rw [interior_Ici] at hx; change h'' x < 0
            linarith [h''_anti2 ha₃.1.le (ha₃.1.le.trans hx.le) hx, ha₃_eq])

end Char1AndErratum

end Papers.arxiv_2403_08628
