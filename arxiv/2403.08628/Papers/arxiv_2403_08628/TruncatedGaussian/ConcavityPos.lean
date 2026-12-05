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

public import Papers.arxiv_2403_08628.TruncatedGaussian.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Truncated Gaussian Concavity Positivity (`R`, `B_s`, `\tilde{\Delta}`, and `S_\beta`)

This module proves strict positivity of the auxiliary functions used in the second half of
Appendix A of Barreto–Marchal–Arbel (`arXiv:2403.08628`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_08628.gaussR`, `Papers.arxiv_2403_08628.gaussR_pos`: the hyperbolic
  function `R(s)` and its strict positivity on `(0, ∞)`.
- `Papers.arxiv_2403_08628.gaussBsZero`, `Papers.arxiv_2403_08628.gaussBsZero_pos`:
  strict positivity of `B_s(0)` on `(0, ∞)`.
- `Papers.arxiv_2403_08628.gaussQ`, `Papers.arxiv_2403_08628.gaussQ_pos`,
  `Papers.arxiv_2403_08628.gaussTildeDelta`, `Papers.arxiv_2403_08628.gaussTildeDelta_pos`:
  strict positivity of `Q(s)` and `\tilde{\Delta}(s)` on `(0, ∞)`.
- `Papers.arxiv_2403_08628.gaussBs`, `Papers.arxiv_2403_08628.gaussBs_pos`,
  `Papers.arxiv_2403_08628.gaussA`, `Papers.arxiv_2403_08628.gaussA_pos`,
  `Papers.arxiv_2403_08628.gaussTildeS`, `Papers.arxiv_2403_08628.gaussTildeS_pos`:
  positivity of `B_s(\mu)`, `A_\beta(s)`, and `\tilde{S}_\beta(\theta)` on `(0, ∞)`.
- `Papers.arxiv_2403_08628.gaussSPoly`, `Papers.arxiv_2403_08628.gaussS`,
  `Papers.arxiv_2403_08628.gaussS_eq_tilde`, `Papers.arxiv_2403_08628.gaussS_pos`:
  the sixth-order polynomial `S_\beta(\theta)` in `F'_{-\beta, \beta}(\theta)` and
  `F''_{-\beta, \beta}(\theta)`, its factorization via `\tilde{S}_\beta(\theta)`, and its strict
  positivity for `0 < \beta` and `0 < \theta`.

## Source correspondence

Corresponds to Appendix A (`\label{sec:app:gauss}`, subsection "Proof of the sufficient condition")
of Barreto–Marchal–Arbel (`arXiv:2403.08628`):
- Eq. `\label{EqToSatisfy2}`: `gaussSPoly`, `gaussS`.
- Lemma `\label{LemmaBs0}`: `gaussBsZero`, `gaussBsZero_pos`.
- Proposition `\label{SSS}`: `gaussQ`, `gaussTildeDelta`, `gaussBs`, `gaussA`, `gaussTildeS`,
  `gaussTildeS_pos`, `gaussS_pos`.
- Proposition `\label{PropRPos}`: `gaussR`, `discR`, `gaussRPlus`, `gaussRMinus`, `gaussR_pos`.

## Formalization Notes

- In the proof of Appendix A.3, the paper writes
  `S_\beta(\theta) = 2 (2 / \sqrt{2\pi} e^{-\theta^2/2 - \beta^2/2})^5 \tilde{S}_\beta(\theta)`;
  the exact relation (verified in `gaussS_eq_tilde` and `gaussS_eq_tilde_two`) has `1 / \sqrt{2\pi}`
  inside the fifth power, equivalently a leading factor `1 / 16` instead of `2` when keeping
  `2 / \sqrt{2\pi}`. This constant factor does not affect strict positivity (`S_\beta > 0`).
- In the proof of `\label{PropRPos}`, the definition of `R_\pm` prints `-\pm` before the radical
  term; the derivative formula and signs `R_+ > 0`, `R_- < 0` on `(0, \infty)` correspond to
  `+` for `R_+` and `-` for `R_-`.
-/

@[expose] public section

open Real

namespace Papers.arxiv_2403_08628

/-! ### 1. Positivity of `R(s)` (`PropRPos`) -/

section PositivityR

/-- Auxiliary hyperbolic function `R(s)` appearing in the second derivative of `\tilde{\Delta}`. -/
noncomputable def gaussR (s : ℝ) : ℝ :=
  20 * s * Real.sinh s * Real.cosh s ^ 2 - 21 * Real.cosh s ^ 3 - 18 * s ^ 2 * Real.cosh s +
    19 * s * Real.sinh s + 21 * Real.cosh s

/-- Definitional unfolding of `gaussR`. -/
theorem gaussR_def (s : ℝ) :
    gaussR s =
      20 * s * Real.sinh s * Real.cosh s ^ 2 - 21 * Real.cosh s ^ 3 - 18 * s ^ 2 * Real.cosh s +
        19 * s * Real.sinh s + 21 * Real.cosh s :=
  rfl

/-- Discriminant polynomial `400 cosh(s)^4 - 752 cosh(s)^2 + 361` inside the roots of `R(s)`. -/
noncomputable def discR (s : ℝ) : ℝ :=
  400 * Real.cosh s ^ 4 - 752 * Real.cosh s ^ 2 + 361

/-- Definitional unfolding of `discR`. -/
theorem discR_def (s : ℝ) :
    discR s = 400 * Real.cosh s ^ 4 - 752 * Real.cosh s ^ 2 + 361 :=
  rfl

/-- Strict positivity of `discR s` for all `s : ℝ`. -/
theorem discR_pos (s : ℝ) : 0 < discR s := by
  have hc2 : 1 ≤ Real.cosh s ^ 2 := by
    have hcs := Real.cosh_sq_sub_sinh_sq s
    nlinarith [sq_nonneg (Real.sinh s)]
  rw [discR_def]
  have hid :
      400 * Real.cosh s ^ 4 - 752 * Real.cosh s ^ 2 + 361 =
        400 * (Real.cosh s ^ 2 - 1) ^ 2 + 48 * (Real.cosh s ^ 2 - 1) + 9 := by
    ring
  rw [hid]
  nlinarith [sq_nonneg (Real.cosh s ^ 2 - 1)]

/-- Upper root factor `R_+(s)` in the quadratic factorization of `R(s)`. -/
noncomputable def gaussRPlus (s : ℝ) : ℝ :=
  s - (20 * Real.sinh s * Real.cosh s ^ 2 + 19 * Real.sinh s) / (36 * Real.cosh s) +
    Real.sinh s / (36 * Real.cosh s) * √(discR s)

/-- Definitional unfolding of `gaussRPlus`. -/
theorem gaussRPlus_def (s : ℝ) :
    gaussRPlus s =
      s - (20 * Real.sinh s * Real.cosh s ^ 2 + 19 * Real.sinh s) / (36 * Real.cosh s) +
        Real.sinh s / (36 * Real.cosh s) * √(discR s) :=
  rfl

/-- Lower root factor `R_-(s)` in the quadratic factorization of `R(s)`. -/
noncomputable def gaussRMinus (s : ℝ) : ℝ :=
  s - (20 * Real.sinh s * Real.cosh s ^ 2 + 19 * Real.sinh s) / (36 * Real.cosh s) -
    Real.sinh s / (36 * Real.cosh s) * √(discR s)

/-- Definitional unfolding of `gaussRMinus`. -/
theorem gaussRMinus_def (s : ℝ) :
    gaussRMinus s =
      s - (20 * Real.sinh s * Real.cosh s ^ 2 + 19 * Real.sinh s) / (36 * Real.cosh s) -
        Real.sinh s / (36 * Real.cosh s) * √(discR s) :=
  rfl

/-- Value of `gaussRPlus` at `0`. -/
@[simp]
theorem gaussRPlus_zero : gaussRPlus 0 = 0 := by simp [gaussRPlus_def]

/-- Value of `gaussRMinus` at `0`. -/
@[simp]
theorem gaussRMinus_zero : gaussRMinus 0 = 0 := by simp [gaussRMinus_def]

/-- Exact quadratic factorization of `gaussR s` in terms of `gaussRPlus s` and `gaussRMinus s`. -/
theorem gaussR_eq_mul (s : ℝ) :
    gaussR s = -18 * Real.cosh s * gaussRPlus s * gaussRMinus s := by
  have hc : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
  have hcs : Real.sinh s ^ 2 = Real.cosh s ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq s]
  rw [gaussR_def, gaussRPlus_def, gaussRMinus_def]
  field_simp [hc]
  ring_nf
  rw [Real.sq_sqrt (discR_pos s).le, discR_def]
  ring_nf
  rw [hcs]
  ring

private noncomputable def gaussRBase (s : ℝ) : ℝ :=
  s - (20 * Real.sinh s * Real.cosh s ^ 2 + 19 * Real.sinh s) / (36 * Real.cosh s)

private noncomputable def gaussRSqrtTerm (s : ℝ) : ℝ :=
  Real.sinh s / (36 * Real.cosh s) * √(discR s)

private lemma hasDerivAt_gaussRBase (s : ℝ) :
    HasDerivAt gaussRBase
      ((-40 * Real.cosh s ^ 4 + 56 * Real.cosh s ^ 2 - 19) / (36 * Real.cosh s ^ 2)) s := by
  have hc : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
  have hnum :
      HasDerivAt (fun t : ℝ ↦ 20 * Real.sinh t * Real.cosh t ^ 2 + 19 * Real.sinh t)
        (20 * (Real.cosh s * Real.cosh s ^ 2 + Real.sinh s * (2 * Real.cosh s * Real.sinh s)) +
          19 * Real.cosh s) s :=
    ((((Real.hasDerivAt_sinh s).const_mul 20).fun_mul
      ((Real.hasDerivAt_cosh s).fun_pow 2)).add
      ((Real.hasDerivAt_sinh s).const_mul 19)).congr_deriv (by ring)
  have hdiv := hnum.fun_div ((Real.hasDerivAt_cosh s).const_mul 36) (mul_ne_zero (by norm_num) hc)
  refine ((hasDerivAt_id' s).sub hdiv).congr_deriv ?_
  have hcs : Real.sinh s ^ 2 = Real.cosh s ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq s]
  field_simp [hc]
  ring_nf
  rw [hcs]
  ring

private lemma hasDerivAt_discR (s : ℝ) :
    HasDerivAt discR
      (1600 * Real.cosh s ^ 3 * Real.sinh s - 1504 * Real.cosh s * Real.sinh s) s := by
  rw [funext discR_def]
  exact ((((Real.hasDerivAt_cosh s).fun_pow 4).const_mul 400).sub
    (((Real.hasDerivAt_cosh s).fun_pow 2).const_mul 752)).add
    (hasDerivAt_const s 361) |>.congr_deriv (by ring)

private lemma hasDerivAt_gaussRSqrtTerm (s : ℝ) :
    HasDerivAt gaussRSqrtTerm
      ((800 * Real.cosh s ^ 6 - 1152 * Real.cosh s ^ 4 + 361) /
        (36 * Real.cosh s ^ 2 * √(discR s))) s := by
  have hc : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
  have hsq_ne : √(discR s) ≠ 0 := (Real.sqrt_pos.mpr (discR_pos s)).ne'
  have hq :
      HasDerivAt (fun t : ℝ ↦ Real.sinh t / (36 * Real.cosh t))
        (1 / (36 * Real.cosh s ^ 2)) s := by
    refine ((Real.hasDerivAt_sinh s).fun_div ((Real.hasDerivAt_cosh s).const_mul 36)
      (mul_ne_zero (by norm_num) hc)).congr_deriv ?_
    have hcs := Real.cosh_sq_sub_sinh_sq s
    field_simp [hc]
    nlinarith [hcs]
  have hsqrt :
      HasDerivAt (fun t : ℝ ↦ √(discR t))
        ((1600 * Real.cosh s ^ 3 * Real.sinh s - 1504 * Real.cosh s * Real.sinh s) /
          (2 * √(discR s))) s :=
    (hasDerivAt_discR s).sqrt (discR_pos s).ne'
  refine (hq.fun_mul hsqrt).congr_deriv ?_
  have hcs : Real.sinh s ^ 2 = Real.cosh s ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq s]
  field_simp [hc, hsq_ne]
  rw [Real.sq_sqrt (discR_pos s).le, discR_def]
  ring_nf
  rw [hcs]
  ring

/-- Derivative of `gaussRPlus`. -/
theorem hasDerivAt_gaussRPlus (s : ℝ) :
    HasDerivAt gaussRPlus
      (((-40 * Real.cosh s ^ 4 + 56 * Real.cosh s ^ 2 - 19) * √(discR s) +
          (800 * Real.cosh s ^ 6 - 1152 * Real.cosh s ^ 4 + 361)) /
        (36 * Real.cosh s ^ 2 * √(discR s))) s := by
  rw [show gaussRPlus = fun t ↦ gaussRBase t + gaussRSqrtTerm t from
    funext fun t ↦ by simp [gaussRPlus_def, gaussRBase, gaussRSqrtTerm]]
  have hc : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
  have hsq_ne : √(discR s) ≠ 0 := (Real.sqrt_pos.mpr (discR_pos s)).ne'
  refine ((hasDerivAt_gaussRBase s).add (hasDerivAt_gaussRSqrtTerm s)).congr_deriv ?_
  field_simp [hc, hsq_ne]

/-- Derivative of `gaussRMinus`. -/
theorem hasDerivAt_gaussRMinus (s : ℝ) :
    HasDerivAt gaussRMinus
      (((-40 * Real.cosh s ^ 4 + 56 * Real.cosh s ^ 2 - 19) * √(discR s) -
          (800 * Real.cosh s ^ 6 - 1152 * Real.cosh s ^ 4 + 361)) /
        (36 * Real.cosh s ^ 2 * √(discR s))) s := by
  rw [show gaussRMinus = fun t ↦ gaussRBase t - gaussRSqrtTerm t from
    funext fun t ↦ by simp [gaussRMinus_def, gaussRBase, gaussRSqrtTerm]]
  have hc : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
  have hsq_ne : √(discR s) ≠ 0 := (Real.sqrt_pos.mpr (discR_pos s)).ne'
  refine ((hasDerivAt_gaussRBase s).sub (hasDerivAt_gaussRSqrtTerm s)).congr_deriv ?_
  field_simp [hc, hsq_ne]

private lemma gaussR_deriv_sq_id (s : ℝ) :
    (-40 * Real.cosh s ^ 4 + 56 * Real.cosh s ^ 2 - 19) ^ 2 * discR s -
        (800 * Real.cosh s ^ 6 - 1152 * Real.cosh s ^ 4 + 361) ^ 2 =
      -576 * Real.sinh s ^ 4 * Real.cosh s ^ 2 *
        (2000 * Real.cosh s ^ 4 - 3781 * Real.cosh s ^ 2 + 1805) := by
  have hcs : Real.sinh s ^ 2 = Real.cosh s ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq s]
  rw [discR_def, show Real.sinh s ^ 4 = (Real.sinh s ^ 2) ^ 2 by ring, hcs]
  ring

private lemma gaussR_deriv_sq_neg {s : ℝ} (hs : 0 < s) :
    (-40 * Real.cosh s ^ 4 + 56 * Real.cosh s ^ 2 - 19) ^ 2 * discR s -
        (800 * Real.cosh s ^ 6 - 1152 * Real.cosh s ^ 4 + 361) ^ 2 < 0 := by
  rw [gaussR_deriv_sq_id]
  have hsinh : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
  have hcosh : 0 < Real.cosh s := Real.cosh_pos s
  have hquad : 0 < 2000 * Real.cosh s ^ 4 - 3781 * Real.cosh s ^ 2 + 1805 := by
    have hid :
        2000 * Real.cosh s ^ 4 - 3781 * Real.cosh s ^ 2 + 1805 =
          2000 * (Real.cosh s ^ 2 - 3781 / 4000) ^ 2 + 144039 / 8000 := by
      ring
    rw [hid]
    nlinarith [sq_nonneg (Real.cosh s ^ 2 - 3781 / 4000)]
  have hfac : 0 < 576 * Real.sinh s ^ 4 * Real.cosh s ^ 2 := by positivity
  nlinarith

private lemma gaussR_deriv_num_ne_zero {s : ℝ} (hs : 0 < s) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    (-40 * Real.cosh s ^ 4 + 56 * Real.cosh s ^ 2 - 19) * √(discR s) +
      σ * (800 * Real.cosh s ^ 6 - 1152 * Real.cosh s ^ 4 + 361) ≠ 0 := by
  intro h0
  have h1 :
      (-40 * Real.cosh s ^ 4 + 56 * Real.cosh s ^ 2 - 19) * √(discR s) =
        -(σ * (800 * Real.cosh s ^ 6 - 1152 * Real.cosh s ^ 4 + 361)) := by
    linarith
  have h2 := congrArg (fun x : ℝ ↦ x ^ 2) h1
  rw [mul_pow, Real.sq_sqrt (discR_pos s).le, neg_sq, mul_pow, hσ, one_mul] at h2
  linarith [gaussR_deriv_sq_neg hs]

private lemma cosh_log_two : Real.cosh (Real.log 2) = 5 / 4 := by
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

private lemma sqrt_discR_log_two : √(discR (Real.log 2)) = 51 / 4 := by
  rw [discR_def, cosh_log_two]
  have h : (400 : ℝ) * (5 / 4) ^ 4 - 752 * (5 / 4) ^ 2 + 361 = (51 / 4) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

private lemma continuous_deriv_gaussR_pm (σ : ℝ) :
    Continuous (fun s : ℝ ↦
      ((-40 * Real.cosh s ^ 4 + 56 * Real.cosh s ^ 2 - 19) * √(discR s) +
          σ * (800 * Real.cosh s ^ 6 - 1152 * Real.cosh s ^ 4 + 361)) /
        (36 * Real.cosh s ^ 2 * √(discR s))) := by
  have hdisc : Continuous discR := by
    rw [funext discR_def]
    fun_prop
  refine Continuous.div (by fun_prop) (by fun_prop) fun s ↦ ?_
  have h1 : 0 < Real.cosh s := Real.cosh_pos s
  have h2 : 0 < √(discR s) := Real.sqrt_pos.mpr (discR_pos s)
  positivity

private lemma deriv_gaussR_pm_pos {f : ℝ → ℝ} (σ τ : ℝ) (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1)
    (hf : ∀ t : ℝ, deriv f t =
      ((-40 * Real.cosh t ^ 4 + 56 * Real.cosh t ^ 2 - 19) * √(discR t) +
          σ * (800 * Real.cosh t ^ 6 - 1152 * Real.cosh t ^ 4 + 361)) /
        (36 * Real.cosh t ^ 2 * √(discR t)))
    (hlog2 : 0 < τ * deriv f (Real.log 2)) {s : ℝ} (hs : 0 < s) : 0 < τ * deriv f s := by
  have ha_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcont : Continuous (fun t : ℝ ↦ τ * deriv f t) :=
    continuous_const.mul (by simpa only [funext hf] using continuous_deriv_gaussR_pm σ)
  by_contra hle
  push Not at hle
  have hmem : (0 : ℝ) ∈ Set.uIcc (τ * deriv f s) (τ * deriv f (Real.log 2)) :=
    Set.Icc_subset_uIcc ⟨hle, hlog2.le⟩
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_uIcc (a := s) (b := Real.log 2)
    hcont.continuousOn hmem
  have hc_pos : 0 < c := by
    rcases Set.mem_uIcc.mp hc_mem with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have hτ0 : τ ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hτ
    norm_num at hτ
  have h1 : 0 < Real.cosh c := Real.cosh_pos c
  have h2 : 0 < √(discR c) := Real.sqrt_pos.mpr (discR_pos c)
  have hden : 36 * Real.cosh c ^ 2 * √(discR c) ≠ 0 := by positivity
  have hc0 : deriv f c = 0 := (mul_eq_zero.mp hc_eq).resolve_left hτ0
  rw [hf] at hc0
  exact gaussR_deriv_num_ne_zero hc_pos σ hσ ((div_eq_zero_iff.mp hc0).resolve_right hden)

private lemma deriv_gaussRPlus_pos {s : ℝ} (hs : 0 < s) : 0 < deriv gaussRPlus s := by
  have h := deriv_gaussR_pm_pos (f := gaussRPlus) 1 1 (by norm_num) (by norm_num)
    (fun t ↦ by simpa only [one_mul] using (hasDerivAt_gaussRPlus t).deriv)
    (by
      rw [one_mul, (hasDerivAt_gaussRPlus (Real.log 2)).deriv, sqrt_discR_log_two, cosh_log_two]
      norm_num) hs
  simpa only [one_mul] using h

private lemma deriv_gaussRMinus_neg {s : ℝ} (hs : 0 < s) : deriv gaussRMinus s < 0 := by
  have h := deriv_gaussR_pm_pos (f := gaussRMinus) (-1) (-1) (by norm_num) (by norm_num)
    (fun t ↦ by
      rw [(hasDerivAt_gaussRMinus t).deriv]
      ring)
    (by
      rw [(hasDerivAt_gaussRMinus (Real.log 2)).deriv, sqrt_discR_log_two, cosh_log_two]
      norm_num) hs
  linarith

private lemma pos_of_hasDerivAt_pos {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (hf' : ∀ x : ℝ, 0 < x → 0 < f' x)
    {s : ℝ} (hs : 0 < s) : 0 < f s := by
  have hcont : Continuous f := Differentiable.continuous fun t ↦ (hf t).differentiableAt
  have hmono : StrictMonoOn f (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hcont.continuousOn fun x hx ↦ by
      rw [interior_Ici, Set.mem_Ioi] at hx
      rw [(hf x).deriv]
      exact hf' x hx
  simpa only [hf0] using hmono (Set.mem_Ici.mpr le_rfl) hs.le hs

/-- Strict positivity of `gaussRPlus s` for all `0 < s`. -/
theorem gaussRPlus_pos {s : ℝ} (hs : 0 < s) : 0 < gaussRPlus s :=
  pos_of_hasDerivAt_pos gaussRPlus_zero hasDerivAt_gaussRPlus
    (fun x hx ↦ by
      rw [← (hasDerivAt_gaussRPlus x).deriv]
      exact deriv_gaussRPlus_pos hx) hs

/-- Strict negativity of `gaussRMinus s` for all `0 < s`. -/
theorem gaussRMinus_neg {s : ℝ} (hs : 0 < s) : gaussRMinus s < 0 := by
  have hcont : Continuous gaussRMinus :=
    Differentiable.continuous fun t ↦ (hasDerivAt_gaussRMinus t).differentiableAt
  have hanti : StrictAntiOn gaussRMinus (Set.Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) hcont.continuousOn fun x hx ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hx
    exact deriv_gaussRMinus_neg hx
  simpa only [gaussRMinus_zero] using hanti (Set.mem_Ici.mpr le_rfl) hs.le hs

/-- Strict positivity of `gaussR s` on `(0, ∞)`. -/
theorem gaussR_pos {s : ℝ} (hs : 0 < s) : 0 < gaussR s := by
  rw [gaussR_eq_mul]
  have hc : 0 < Real.cosh s := Real.cosh_pos s
  have hp : 0 < gaussRPlus s := gaussRPlus_pos hs
  have hm : gaussRMinus s < 0 := gaussRMinus_neg hs
  have hprod : 0 < 18 * Real.cosh s * gaussRPlus s := by positivity
  nlinarith

end PositivityR

/-! ### 2. Positivity of `B_s(0)` (`LemmaBs0`) -/

section LemmaBs0

/-- Constant-in-`\mu` term `B_s(0)` of the cubic polynomial `B_s(\mu)`. -/
noncomputable def gaussBsZero (s : ℝ) : ℝ :=
  Real.sinh (5 * s) - 5 * Real.sinh (3 * s) + 10 * Real.sinh s +
    4 * s ^ 3 * Real.cosh s - 4 * s ^ 3 * Real.cosh (3 * s)

/-- Definitional unfolding of `gaussBsZero`. -/
theorem gaussBsZero_def (s : ℝ) :
    gaussBsZero s =
      Real.sinh (5 * s) - 5 * Real.sinh (3 * s) + 10 * Real.sinh s +
        4 * s ^ 3 * Real.cosh s - 4 * s ^ 3 * Real.cosh (3 * s) :=
  rfl

/-- Exact factorization of `gaussBsZero s`. -/
theorem gaussBsZero_eq (s : ℝ) :
    gaussBsZero s = 16 * Real.sinh s ^ 2 * (Real.sinh s ^ 3 - s ^ 3 * Real.cosh s) := by
  have h3 : Real.exp (3 * s) = Real.exp s ^ 3 := by
    simpa [mul_comm] using Real.exp_nat_mul s 3
  have h5 : Real.exp (5 * s) = Real.exp s ^ 5 := by
    simpa [mul_comm] using Real.exp_nat_mul s 5
  rw [gaussBsZero_def, Real.sinh_eq, Real.sinh_eq, Real.sinh_eq, Real.cosh_eq, Real.cosh_eq,
    Real.exp_neg, Real.exp_neg, Real.exp_neg, h3, h5]
  field_simp [Real.exp_ne_zero s]
  ring

private noncomputable def gaussBsRatio (s : ℝ) : ℝ :=
  Real.sinh s ^ 3 / Real.cosh s - s ^ 3

private noncomputable def gaussBsRatioD1 (s : ℝ) : ℝ :=
  (2 * Real.cosh s ^ 4 + (-3 * s ^ 2 - 1) * Real.cosh s ^ 2 - 1) / Real.cosh s ^ 2

private noncomputable def gaussBsRatioD2 (s : ℝ) : ℝ :=
  (4 * Real.sinh s * Real.cosh s ^ 4 - 6 * s * Real.cosh s ^ 3 + 2 * Real.sinh s) /
    Real.cosh s ^ 3

private lemma hasDerivAt_gaussBsRatio (s : ℝ) :
    HasDerivAt gaussBsRatio (gaussBsRatioD1 s) s := by
  have hc : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
  change HasDerivAt (fun t : ℝ ↦ Real.sinh t ^ 3 / Real.cosh t - t ^ 3) (gaussBsRatioD1 s) s
  rw [gaussBsRatioD1]
  have hnum := (Real.hasDerivAt_sinh s).fun_pow 3
  have hq := hnum.fun_div (Real.hasDerivAt_cosh s) hc
  refine (hq.sub (hasDerivAt_pow 3 s)).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, Real.sinh_eq, Real.cosh_eq, Real.exp_neg,
    inv_eq_one_div]
  field_simp [Real.exp_ne_zero s]
  ring

private lemma hasDerivAt_gaussBsRatioD1 (s : ℝ) :
    HasDerivAt gaussBsRatioD1 (gaussBsRatioD2 s) s := by
  have hc : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
  have heq : gaussBsRatioD1 = fun t : ℝ ↦
      2 * Real.cosh t ^ 2 - 3 * t ^ 2 - 1 - (Real.cosh t ^ 2)⁻¹ := by
    ext t
    have hct : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
    rw [gaussBsRatioD1]
    field_simp [hct]
    ring
  rw [heq, gaussBsRatioD2]
  have h1 := ((Real.hasDerivAt_cosh s).fun_pow 2).const_mul 2
  have h2 := (hasDerivAt_pow 2 s).const_mul 3
  have h3 := hasDerivAt_const s (1 : ℝ)
  have h4 := ((Real.hasDerivAt_cosh s).fun_pow 2).fun_inv (pow_ne_zero 2 hc)
  refine (((h1.sub h2).sub h3).sub h4).congr_deriv ?_
  field_simp [hc]
  ring

private lemma hasDerivAt_gaussBsRatioD2 (s : ℝ) :
    HasDerivAt gaussBsRatioD2
      (2 * Real.sinh s ^ 4 * (4 * Real.cosh s ^ 2 + 3) / Real.cosh s ^ 4) s := by
  have hc : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
  have heq : gaussBsRatioD2 = fun t : ℝ ↦
      4 * Real.sinh t * Real.cosh t - 6 * t + 2 * Real.sinh t / Real.cosh t ^ 3 := by
    ext t
    have hct : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
    rw [gaussBsRatioD2]
    field_simp [hct]
  rw [heq]
  have h1 := ((Real.hasDerivAt_sinh s).const_mul 4).fun_mul (Real.hasDerivAt_cosh s)
  have h2 := (hasDerivAt_id' s).const_mul 6
  have h3 := ((Real.hasDerivAt_sinh s).const_mul 2).fun_div
    ((Real.hasDerivAt_cosh s).fun_pow 3) (pow_ne_zero 3 hc)
  refine ((h1.sub h2).add h3).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, Real.sinh_eq, Real.cosh_eq, Real.exp_neg,
    inv_eq_one_div]
  field_simp [Real.exp_ne_zero s]
  ring

/-- Strict positivity of `gaussBsZero s` on `(0, ∞)`. -/
theorem gaussBsZero_pos {s : ℝ} (hs : 0 < s) : 0 < gaussBsZero s := by
  have hpos2 : ∀ x : ℝ, 0 < x → 0 < gaussBsRatioD2 x := fun x hx ↦
    pos_of_hasDerivAt_pos (by simp [gaussBsRatioD2]) hasDerivAt_gaussBsRatioD2
      (fun t ht ↦ by
        have hsinh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
        have hcosh : 0 < Real.cosh t := Real.cosh_pos t
        positivity) hx
  have hpos1 : ∀ x : ℝ, 0 < x → 0 < gaussBsRatioD1 x := fun x hx ↦
    pos_of_hasDerivAt_pos (by norm_num [gaussBsRatioD1]) hasDerivAt_gaussBsRatioD1 hpos2 hx
  have hpos0 : 0 < gaussBsRatio s :=
    pos_of_hasDerivAt_pos (by simp [gaussBsRatio]) hasDerivAt_gaussBsRatio hpos1 hs
  have hc : 0 < Real.cosh s := Real.cosh_pos s
  have hsinh : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
  have hsub : 0 < Real.sinh s ^ 3 - s ^ 3 * Real.cosh s :=
    sub_pos.mpr ((lt_div_iff₀ hc).mp (sub_pos.mp hpos0))
  rw [gaussBsZero_eq]
  positivity

end LemmaBs0

/-! ### 3. Positivity of `Q`, `\tilde{\Delta}`, `B_s`, `A_\beta`, and `\tilde{S}_\beta` (`SSS`) -/

section PositivityQDeltaBsTildeS

/-- Auxiliary hyperbolic function `Q(s)` satisfying `\tilde{\Delta}'(s) = \sinh(s) Q(s)`. -/
noncomputable def gaussQ (s : ℝ) : ℝ :=
  10 * s * Real.cosh s ^ 3 * Real.sinh s - 13 * Real.cosh s ^ 4 - 18 * s ^ 2 * Real.cosh s ^ 2 +
    32 * s * Real.sinh s * Real.cosh s + 5 * Real.cosh s ^ 2 - 3 * s ^ 2 + 8

/-- Definitional unfolding of `gaussQ`. -/
theorem gaussQ_def (s : ℝ) :
    gaussQ s =
      10 * s * Real.cosh s ^ 3 * Real.sinh s - 13 * Real.cosh s ^ 4 -
        18 * s ^ 2 * Real.cosh s ^ 2 + 32 * s * Real.sinh s * Real.cosh s +
        5 * Real.cosh s ^ 2 - 3 * s ^ 2 + 8 :=
  rfl

/-- Value of `gaussQ` at `0`. -/
@[simp]
theorem gaussQ_zero : gaussQ 0 = 0 := by norm_num [gaussQ_def]

/-- Derivative of `gaussQ`: `Q'(s) = 2 \sinh(s) R(s)`. -/
theorem hasDerivAt_gaussQ (s : ℝ) :
    HasDerivAt gaussQ (2 * Real.sinh s * gaussR s) s := by
  rw [funext gaussQ_def]
  have h1 := (((hasDerivAt_id' s).const_mul 10).fun_mul
    ((Real.hasDerivAt_cosh s).fun_pow 3)).fun_mul (Real.hasDerivAt_sinh s)
  have h2 := ((Real.hasDerivAt_cosh s).fun_pow 4).const_mul 13
  have h3 := ((hasDerivAt_pow 2 s).const_mul 18).fun_mul ((Real.hasDerivAt_cosh s).fun_pow 2)
  have h4 := (((hasDerivAt_id' s).const_mul 32).fun_mul (Real.hasDerivAt_sinh s)).fun_mul
    (Real.hasDerivAt_cosh s)
  have h5 := ((Real.hasDerivAt_cosh s).fun_pow 2).const_mul 5
  have h6 := (hasDerivAt_pow 2 s).const_mul 3
  have h7 := hasDerivAt_const s (8 : ℝ)
  refine ((((((h1.sub h2).sub h3).add h4).add h5).sub h6).add h7).congr_deriv ?_
  rw [gaussR_def]
  simp only [Nat.cast_ofNat, Nat.reduceSub, Real.sinh_eq, Real.cosh_eq, Real.exp_neg,
    inv_eq_one_div]
  field_simp [Real.exp_ne_zero s]
  ring

/-- Strict positivity of `gaussQ s` on `(0, ∞)`. -/
theorem gaussQ_pos {s : ℝ} (hs : 0 < s) : 0 < gaussQ s :=
  pos_of_hasDerivAt_pos gaussQ_zero hasDerivAt_gaussQ
    (fun _ hx ↦ mul_pos (mul_pos two_pos (Real.sinh_pos_iff.mpr hx)) (gaussR_pos hx)) hs

/-- Scaled negated discriminant factor `\tilde{\Delta}(s)` of `\mu \mapsto B_s'(\mu)`. -/
noncomputable def gaussTildeDelta (s : ℝ) : ℝ :=
  -3 * Real.cosh s ^ 5 + 2 * s * Real.sinh s * Real.cosh s ^ 4 - 6 * s ^ 2 * Real.cosh s ^ 3 +
    14 * s * Real.sinh s * Real.cosh s ^ 2 - 3 * Real.cosh s ^ 3 - 3 * s ^ 2 * Real.cosh s +
    2 * s * Real.sinh s + 6 * Real.cosh s

/-- Definitional unfolding of `gaussTildeDelta`. -/
theorem gaussTildeDelta_def (s : ℝ) :
    gaussTildeDelta s =
      -3 * Real.cosh s ^ 5 + 2 * s * Real.sinh s * Real.cosh s ^ 4 - 6 * s ^ 2 * Real.cosh s ^ 3 +
        14 * s * Real.sinh s * Real.cosh s ^ 2 - 3 * Real.cosh s ^ 3 - 3 * s ^ 2 * Real.cosh s +
        2 * s * Real.sinh s + 6 * Real.cosh s :=
  rfl

/-- Value of `gaussTildeDelta` at `0`. -/
@[simp]
theorem gaussTildeDelta_zero : gaussTildeDelta 0 = 0 := by norm_num [gaussTildeDelta_def]

/-- Derivative of `gaussTildeDelta`: `\tilde{\Delta}'(s) = \sinh(s) Q(s)`. -/
theorem hasDerivAt_gaussTildeDelta (s : ℝ) :
    HasDerivAt gaussTildeDelta (Real.sinh s * gaussQ s) s := by
  rw [funext gaussTildeDelta_def]
  have h1 := ((Real.hasDerivAt_cosh s).fun_pow 5).const_mul (-3)
  have h2 := (((hasDerivAt_id' s).const_mul 2).fun_mul (Real.hasDerivAt_sinh s)).fun_mul
    ((Real.hasDerivAt_cosh s).fun_pow 4)
  have h3 := ((hasDerivAt_pow 2 s).const_mul 6).fun_mul ((Real.hasDerivAt_cosh s).fun_pow 3)
  have h4 := (((hasDerivAt_id' s).const_mul 14).fun_mul (Real.hasDerivAt_sinh s)).fun_mul
    ((Real.hasDerivAt_cosh s).fun_pow 2)
  have h5 := ((Real.hasDerivAt_cosh s).fun_pow 3).const_mul 3
  have h6 := ((hasDerivAt_pow 2 s).const_mul 3).fun_mul (Real.hasDerivAt_cosh s)
  have h7 := ((hasDerivAt_id' s).const_mul 2).fun_mul (Real.hasDerivAt_sinh s)
  have h8 := (Real.hasDerivAt_cosh s).const_mul 6
  refine (((((((h1.add h2).sub h3).add h4).sub h5).sub h6).add h7).add h8).congr_deriv ?_
  rw [gaussQ_def]
  simp only [Nat.cast_ofNat, Nat.reduceSub, Real.sinh_eq, Real.cosh_eq, Real.exp_neg,
    inv_eq_one_div]
  field_simp [Real.exp_ne_zero s]
  ring

/-- Strict positivity of `gaussTildeDelta s` on `(0, ∞)`. -/
theorem gaussTildeDelta_pos {s : ℝ} (hs : 0 < s) : 0 < gaussTildeDelta s :=
  pos_of_hasDerivAt_pos gaussTildeDelta_zero hasDerivAt_gaussTildeDelta
    (fun _ hx ↦ mul_pos (Real.sinh_pos_iff.mpr hx) (gaussQ_pos hx)) hs

/-- Cubic polynomial `B_s(\mu)` representing `A_\beta(s)` in `\mu = \beta^2`. -/
noncomputable def gaussBs (s μ : ℝ) : ℝ :=
  4 * (Real.sinh (3 * s) - 3 * Real.sinh s) * μ ^ 3 +
    4 * (6 * Real.sinh (3 * s) + 18 * Real.sinh s - 33 * s * Real.cosh s -
      3 * s * Real.cosh (3 * s)) * μ ^ 2 +
    4 * (3 * (s ^ 2 + 1) * Real.sinh (3 * s) + 3 * (s ^ 2 - 3) * Real.sinh s +
      6 * s * Real.cosh s - 6 * s * Real.cosh (3 * s)) * μ +
    Real.sinh (5 * s) - 5 * Real.sinh (3 * s) + 10 * Real.sinh s +
    4 * s ^ 3 * Real.cosh s - 4 * s ^ 3 * Real.cosh (3 * s)

/-- Definitional unfolding of `gaussBs`. -/
theorem gaussBs_def (s μ : ℝ) :
    gaussBs s μ =
      4 * (Real.sinh (3 * s) - 3 * Real.sinh s) * μ ^ 3 +
        4 * (6 * Real.sinh (3 * s) + 18 * Real.sinh s - 33 * s * Real.cosh s -
          3 * s * Real.cosh (3 * s)) * μ ^ 2 +
        4 * (3 * (s ^ 2 + 1) * Real.sinh (3 * s) + 3 * (s ^ 2 - 3) * Real.sinh s +
          6 * s * Real.cosh s - 6 * s * Real.cosh (3 * s)) * μ +
        Real.sinh (5 * s) - 5 * Real.sinh (3 * s) + 10 * Real.sinh s +
        4 * s ^ 3 * Real.cosh s - 4 * s ^ 3 * Real.cosh (3 * s) :=
  rfl

/-- Evaluation of `gaussBs s` at `\mu = 0` gives `gaussBsZero s`. -/
@[simp]
theorem gaussBs_zero (s : ℝ) : gaussBs s 0 = gaussBsZero s := by
  simp [gaussBs_def, gaussBsZero_def]

/-- Derivative of `gaussBs s` with respect to `\mu`. -/
theorem hasDerivAt_gaussBs (s μ : ℝ) :
    HasDerivAt (gaussBs s)
      (12 * ((Real.sinh (3 * s) - 3 * Real.sinh s) * μ ^ 2 +
        2 * (2 * Real.sinh (3 * s) + 6 * Real.sinh s - 11 * s * Real.cosh s -
          s * Real.cosh (3 * s)) * μ +
        ((s ^ 2 + 1) * Real.sinh (3 * s) + (s ^ 2 - 3) * Real.sinh s +
          2 * s * Real.cosh s - 2 * s * Real.cosh (3 * s)))) μ := by
  have heq : gaussBs s = fun t : ℝ ↦
      4 * (Real.sinh (3 * s) - 3 * Real.sinh s) * t ^ 3 +
        4 * (6 * Real.sinh (3 * s) + 18 * Real.sinh s - 33 * s * Real.cosh s -
          3 * s * Real.cosh (3 * s)) * t ^ 2 +
        4 * (3 * (s ^ 2 + 1) * Real.sinh (3 * s) + 3 * (s ^ 2 - 3) * Real.sinh s +
          6 * s * Real.cosh s - 6 * s * Real.cosh (3 * s)) * t +
        (Real.sinh (5 * s) - 5 * Real.sinh (3 * s) + 10 * Real.sinh s +
          4 * s ^ 3 * Real.cosh s - 4 * s ^ 3 * Real.cosh (3 * s)) := by
    ext t
    rw [gaussBs_def]
    ring
  rw [heq]
  have h3 := (hasDerivAt_pow 3 μ).const_mul (4 * (Real.sinh (3 * s) - 3 * Real.sinh s))
  have h2 := (hasDerivAt_pow 2 μ).const_mul
    (4 * (6 * Real.sinh (3 * s) + 18 * Real.sinh s - 33 * s * Real.cosh s -
      3 * s * Real.cosh (3 * s)))
  have h1 := (hasDerivAt_id' μ).const_mul
    (4 * (3 * (s ^ 2 + 1) * Real.sinh (3 * s) + 3 * (s ^ 2 - 3) * Real.sinh s +
      6 * s * Real.cosh s - 6 * s * Real.cosh (3 * s)))
  have h0 := hasDerivAt_const μ
    (Real.sinh (5 * s) - 5 * Real.sinh (3 * s) + 10 * Real.sinh s +
      4 * s ^ 3 * Real.cosh s - 4 * s ^ 3 * Real.cosh (3 * s))
  refine (((h3.add h2).add h1).add h0).congr_deriv ?_
  ring

/-- Strict positivity of the `\mu`-derivative of `gaussBs s` whenever `0 < s`. -/
theorem deriv_gaussBs_pos {s : ℝ} (hs : 0 < s) (μ : ℝ) : 0 < deriv (gaussBs s) μ := by
  rw [(hasDerivAt_gaussBs s μ).deriv]
  set aa : ℝ := Real.sinh (3 * s) - 3 * Real.sinh s
  set bb : ℝ :=
    2 * Real.sinh (3 * s) + 6 * Real.sinh s - 11 * s * Real.cosh s - s * Real.cosh (3 * s)
  set cc : ℝ :=
    (s ^ 2 + 1) * Real.sinh (3 * s) + (s ^ 2 - 3) * Real.sinh s +
      2 * s * Real.cosh s - 2 * s * Real.cosh (3 * s)
  have h3 : Real.exp (3 * s) = Real.exp s ^ 3 := by
    simpa [mul_comm] using Real.exp_nat_mul s 3
  have haa_eq : aa = 4 * Real.sinh s ^ 3 := by
    dsimp [aa]
    rw [Real.sinh_eq, Real.sinh_eq, Real.exp_neg, Real.exp_neg, h3]
    field_simp [Real.exp_ne_zero s]
    ring
  have haa_pos : 0 < aa := by
    rw [haa_eq]
    have hsinh : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
    positivity
  have hdisc : aa * cc - bb ^ 2 = 16 * Real.cosh s * gaussTildeDelta s := by
    dsimp [aa, bb, cc]
    rw [gaussTildeDelta_def, Real.sinh_eq, Real.sinh_eq, Real.cosh_eq, Real.cosh_eq,
      Real.exp_neg, Real.exp_neg, h3]
    field_simp [Real.exp_ne_zero s]
    ring
  have hdisc_pos : 0 < aa * cc - bb ^ 2 := by
    rw [hdisc]
    have hc : 0 < Real.cosh s := Real.cosh_pos s
    have hd : 0 < gaussTildeDelta s := gaussTildeDelta_pos hs
    positivity
  have hquad_pos : 0 < aa * μ ^ 2 + 2 * bb * μ + cc := by
    have hmul : aa * (aa * μ ^ 2 + 2 * bb * μ + cc) = (aa * μ + bb) ^ 2 + (aa * cc - bb ^ 2) := by
      ring
    have hprod_pos : 0 < aa * (aa * μ ^ 2 + 2 * bb * μ + cc) := by
      rw [hmul]
      nlinarith [sq_nonneg (aa * μ + bb)]
    exact pos_of_mul_pos_right hprod_pos haa_pos.le
  positivity

/-- Strict positivity of `gaussBs s \mu` for `0 < s` and `0 ≤ \mu`. -/
theorem gaussBs_pos_of_nonneg {s μ : ℝ} (hs : 0 < s) (hμ : 0 ≤ μ) : 0 < gaussBs s μ := by
  have hmono : StrictMono (gaussBs s) := strictMono_of_deriv_pos fun t ↦ deriv_gaussBs_pos hs t
  have h0 : 0 < gaussBs s 0 := by simpa only [gaussBs_zero] using gaussBsZero_pos hs
  exact h0.trans_le (hmono.monotone hμ)

/-- Strict positivity of `gaussBs s \mu` for `0 < s` and `0 < \mu`. -/
theorem gaussBs_pos {s μ : ℝ} (hs : 0 < s) (hμ : 0 < μ) : 0 < gaussBs s μ :=
  gaussBs_pos_of_nonneg hs hμ.le

/-- Substituted function `A_\beta(s) = \tilde{S}_\beta(s / \beta)`. -/
noncomputable def gaussA (β s : ℝ) : ℝ :=
  Real.sinh (5 * s) +
    (4 * β ^ 6 + 24 * β ^ 4 + 12 * s ^ 2 * β ^ 2 + 12 * β ^ 2 - 5) * Real.sinh (3 * s) +
    (-12 * β ^ 6 + 72 * β ^ 4 + 12 * s ^ 2 * β ^ 2 - 36 * β ^ 2 + 10) * Real.sinh s -
    4 * (3 * β ^ 4 + 6 * β ^ 2 + s ^ 2) * s * Real.cosh (3 * s) +
    4 * (-33 * β ^ 4 + 6 * β ^ 2 + s ^ 2) * s * Real.cosh s

/-- Definitional unfolding of `gaussA`. -/
theorem gaussA_def (β s : ℝ) :
    gaussA β s =
      Real.sinh (5 * s) +
        (4 * β ^ 6 + 24 * β ^ 4 + 12 * s ^ 2 * β ^ 2 + 12 * β ^ 2 - 5) * Real.sinh (3 * s) +
        (-12 * β ^ 6 + 72 * β ^ 4 + 12 * s ^ 2 * β ^ 2 - 36 * β ^ 2 + 10) * Real.sinh s -
        4 * (3 * β ^ 4 + 6 * β ^ 2 + s ^ 2) * s * Real.cosh (3 * s) +
        4 * (-33 * β ^ 4 + 6 * β ^ 2 + s ^ 2) * s * Real.cosh s :=
  rfl

/-- Identification of `gaussA \beta s` with `gaussBs s (\beta^2)`. -/
theorem gaussA_eq_gaussBs (β s : ℝ) : gaussA β s = gaussBs s (β ^ 2) := by
  rw [gaussA_def, gaussBs_def]
  ring

/-- Strict positivity of `gaussA \beta s` whenever `0 < s`. -/
theorem gaussA_pos (β : ℝ) {s : ℝ} (hs : 0 < s) : 0 < gaussA β s := by
  rw [gaussA_eq_gaussBs]
  exact gaussBs_pos_of_nonneg hs (sq_nonneg β)

/-- Reduced hyperbolic function `\tilde{S}_\beta(\theta)` obtained after factoring the Gaussian
prefactor out of `S_\beta(\theta)`. -/
noncomputable def gaussTildeS (β θ : ℝ) : ℝ :=
  Real.sinh (5 * (β * θ)) +
    (4 * β ^ 6 + 4 * (3 * θ ^ 2 + 6) * β ^ 4 + 12 * β ^ 2 - 5) * Real.sinh (3 * (β * θ)) +
    (-12 * β ^ 6 + 4 * (3 * θ ^ 2 + 18) * β ^ 4 - 36 * β ^ 2 + 10) * Real.sinh (β * θ) -
    4 * (3 * β ^ 2 + θ ^ 2 + 6) * β ^ 3 * θ * Real.cosh (3 * (β * θ)) +
    4 * (-33 * β ^ 2 + θ ^ 2 + 6) * β ^ 3 * θ * Real.cosh (β * θ)

/-- Definitional unfolding of `gaussTildeS`. -/
theorem gaussTildeS_def (β θ : ℝ) :
    gaussTildeS β θ =
      Real.sinh (5 * (β * θ)) +
        (4 * β ^ 6 + 4 * (3 * θ ^ 2 + 6) * β ^ 4 + 12 * β ^ 2 - 5) * Real.sinh (3 * (β * θ)) +
        (-12 * β ^ 6 + 4 * (3 * θ ^ 2 + 18) * β ^ 4 - 36 * β ^ 2 + 10) * Real.sinh (β * θ) -
        4 * (3 * β ^ 2 + θ ^ 2 + 6) * β ^ 3 * θ * Real.cosh (3 * (β * θ)) +
        4 * (-33 * β ^ 2 + θ ^ 2 + 6) * β ^ 3 * θ * Real.cosh (β * θ) :=
  rfl

/-- Change-of-variables identity `\tilde{S}_\beta(\theta) = A_\beta(\beta \theta)`. -/
theorem gaussTildeS_eq_gaussA (β θ : ℝ) : gaussTildeS β θ = gaussA β (β * θ) := by
  rw [gaussTildeS_def, gaussA_def]
  ring

/-- Identity `\tilde{S}_\beta(\theta) = B_{\beta \theta}(\beta^2)`. -/
theorem gaussTildeS_eq_gaussBs (β θ : ℝ) : gaussTildeS β θ = gaussBs (β * θ) (β ^ 2) := by
  rw [gaussTildeS_eq_gaussA, gaussA_eq_gaussBs]

/-- Strict positivity of `gaussTildeS \beta \theta` for `0 < \beta` and `0 < \theta`. -/
theorem gaussTildeS_pos {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) : 0 < gaussTildeS β θ := by
  rw [gaussTildeS_eq_gaussA]
  exact gaussA_pos β (mul_pos hβ hθ)

end PositivityQDeltaBsTildeS

/-! ### 4. Positivity of `S_\beta(\theta)` on `(0, ∞)` (`SSS`) -/

section PositivityS

/-- Sixth-order polynomial expression in `(\theta, \beta, f_1, f_2)` defining `S_\beta(\theta)`
when evaluated at `f_1 = F'_{-\beta, \beta}(\theta)` and `f_2 = F''_{-\beta, \beta}(\theta)`. -/
noncomputable def gaussSPoly (θ β f1 f2 : ℝ) : ℝ :=
  9 * θ * f2 ^ 5 +
    (42 * θ ^ 2 - 9) * f1 * f2 ^ 4 -
    15 * (β ^ 2 - (79 / 15 : ℝ) * θ ^ 2 + 2) * θ * f1 ^ 2 * f2 ^ 3 +
    (75 * θ ^ 4 - (42 * β ^ 2 + 36) * θ ^ 2 - β ^ 4 + 12 * β ^ 2 - 3) * f1 ^ 3 * f2 ^ 2 +
    4 * (9 * θ ^ 4 - (10 * β ^ 2 + (9 / 2 : ℝ)) * θ ^ 2 + β ^ 4 +
      (9 / 2 : ℝ) * β ^ 2 - (3 / 2 : ℝ)) * θ * f1 ^ 4 * f2 +
    (7 * θ ^ 6 - (13 * β ^ 2 + 3) * θ ^ 4 + (5 * β ^ 4 + 6 * β ^ 2 - 3) * θ ^ 2 +
      (β ^ 2 - 1) ^ 3) * f1 ^ 5

/-- Definitional unfolding of `gaussSPoly`. -/
theorem gaussSPoly_def (θ β f1 f2 : ℝ) :
    gaussSPoly θ β f1 f2 =
      9 * θ * f2 ^ 5 +
        (42 * θ ^ 2 - 9) * f1 * f2 ^ 4 -
        15 * (β ^ 2 - (79 / 15 : ℝ) * θ ^ 2 + 2) * θ * f1 ^ 2 * f2 ^ 3 +
        (75 * θ ^ 4 - (42 * β ^ 2 + 36) * θ ^ 2 - β ^ 4 + 12 * β ^ 2 - 3) * f1 ^ 3 * f2 ^ 2 +
        4 * (9 * θ ^ 4 - (10 * β ^ 2 + (9 / 2 : ℝ)) * θ ^ 2 + β ^ 4 +
          (9 / 2 : ℝ) * β ^ 2 - (3 / 2 : ℝ)) * θ * f1 ^ 4 * f2 +
        (7 * θ ^ 6 - (13 * β ^ 2 + 3) * θ ^ 4 + (5 * β ^ 4 + 6 * β ^ 2 - 3) * θ ^ 2 +
          (β ^ 2 - 1) ^ 3) * f1 ^ 5 :=
  rfl

/-- Degree-5 homogeneity of `gaussSPoly` in `(f_1, f_2)`. -/
theorem gaussSPoly_homog (θ β c f1 f2 : ℝ) :
    gaussSPoly θ β (c * f1) (c * f2) = c ^ 5 * gaussSPoly θ β f1 f2 := by
  rw [gaussSPoly_def, gaussSPoly_def]
  ring

/-- Evaluation of `gaussSPoly` at `(-sinh(\beta \theta), \theta sinh(\beta \theta) -
\beta cosh(\beta \theta))` equals `(1 / 16) * \tilde{S}_\beta(\theta)`. -/
theorem gaussSPoly_sinh_cosh (β θ : ℝ) :
    gaussSPoly θ β (-Real.sinh (β * θ)) (θ * Real.sinh (β * θ) - β * Real.cosh (β * θ)) =
      (1 / 16 : ℝ) * gaussTildeS β θ := by
  have h3 : Real.exp (3 * (β * θ)) = Real.exp (β * θ) ^ 3 := by
    simpa [mul_comm] using Real.exp_nat_mul (β * θ) 3
  have h5 : Real.exp (5 * (β * θ)) = Real.exp (β * θ) ^ 5 := by
    simpa [mul_comm] using Real.exp_nat_mul (β * θ) 5
  rw [gaussSPoly_def, gaussTildeS_def]
  simp only [Real.sinh_eq, Real.cosh_eq, Real.exp_neg, h3, h5]
  field_simp [Real.exp_ne_zero (β * θ)]
  ring

/-- Closed-form hyperbolic formula for `F'_{-\beta, \beta}(\theta)`. -/
theorem deriv_gaussF_neg_self (β θ : ℝ) :
    deriv (gaussF (-β) β) θ =
      -(2 / √(2 * π)) * Real.exp (-θ ^ 2 / 2 - β ^ 2 / 2) * Real.sinh (β * θ) := by
  rw [(hasDerivAt_gaussF (-β) β θ).deriv, TauCeti.Probability.gaussianPDFReal_zero_one,
    TauCeti.Probability.gaussianPDFReal_zero_one, Real.sinh_eq]
  rw [show -((-β - θ) ^ 2 / 2) = (-θ ^ 2 / 2 - β ^ 2 / 2) + -(β * θ) by ring,
    show -((β - θ) ^ 2 / 2) = (-θ ^ 2 / 2 - β ^ 2 / 2) + β * θ by ring,
    Real.exp_add, Real.exp_add]
  ring

/-- Derivative of `F'_{-\beta, \beta}` with respect to `\theta`. -/
theorem hasDerivAt_deriv_gaussF_neg_self (β θ : ℝ) :
    HasDerivAt (deriv (gaussF (-β) β))
      ((2 / √(2 * π)) * Real.exp (-θ ^ 2 / 2 - β ^ 2 / 2) *
        (θ * Real.sinh (β * θ) - β * Real.cosh (β * θ))) θ := by
  rw [funext (deriv_gaussF_neg_self β)]
  have hexp :
      HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2 - β ^ 2 / 2))
        (-θ * Real.exp (-θ ^ 2 / 2 - β ^ 2 / 2)) θ := by
    have hpow : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2 - β ^ 2 / 2) (-θ) θ := by
      refine (((hasDerivAt_pow 2 θ).neg.div_const 2).sub_const (β ^ 2 / 2)).congr_deriv ?_
      ring
    exact (hpow.exp).congr_deriv (by ring)
  have hsinh :
      HasDerivAt (fun t : ℝ ↦ Real.sinh (β * t)) (β * Real.cosh (β * θ)) θ := by
    refine ((Real.hasDerivAt_sinh (β * θ)).comp θ ((hasDerivAt_id' θ).const_mul β)).congr_deriv ?_
    ring
  refine ((hexp.const_mul (-(2 / √(2 * π)))).fun_mul hsinh).congr_deriv ?_
  ring

/-- Closed-form hyperbolic formula for `F''_{-\beta, \beta}(\theta)`. -/
theorem deriv_deriv_gaussF_neg_self (β θ : ℝ) :
    deriv (deriv (gaussF (-β) β)) θ =
      (2 / √(2 * π)) * Real.exp (-θ ^ 2 / 2 - β ^ 2 / 2) *
        (θ * Real.sinh (β * θ) - β * Real.cosh (β * θ)) :=
  (hasDerivAt_deriv_gaussF_neg_self β θ).deriv

/-- Second iterated derivative formula `deriv^[2] (gaussF (-β) β) θ`. -/
theorem deriv_two_gaussF_neg_self (β θ : ℝ) :
    deriv^[2] (gaussF (-β) β) θ =
      (2 / √(2 * π)) * Real.exp (-θ ^ 2 / 2 - β ^ 2 / 2) *
        (θ * Real.sinh (β * θ) - β * Real.cosh (β * θ)) := by
  rw [Function.iterate_succ_apply', Function.iterate_one, deriv_deriv_gaussF_neg_self]

/-- Sufficient-condition function `S_\beta(\theta)` governing zeros of `T'_{\beta, \pm}`. -/
noncomputable def gaussS (β θ : ℝ) : ℝ :=
  gaussSPoly θ β (deriv (gaussF (-β) β) θ) (deriv (deriv (gaussF (-β) β)) θ)

/-- Definitional unfolding of `gaussS`. -/
theorem gaussS_def (β θ : ℝ) :
    gaussS β θ = gaussSPoly θ β (deriv (gaussF (-β) β) θ) (deriv (deriv (gaussF (-β) β)) θ) :=
  rfl

/-- Exact factorization of `gaussS \beta \theta` in terms of `gaussTildeS \beta \theta` with the
prefactor `2 / \sqrt{2 \pi} * \exp(-\theta^2/2 - \beta^2/2)`. -/
theorem gaussS_eq_tilde_two (β θ : ℝ) :
    gaussS β θ =
      (1 / 16 : ℝ) * (2 / √(2 * π) * Real.exp (-θ ^ 2 / 2 - β ^ 2 / 2)) ^ 5 *
        gaussTildeS β θ := by
  rw [gaussS_def, deriv_gaussF_neg_self, deriv_deriv_gaussF_neg_self]
  set c : ℝ := 2 / √(2 * π) * Real.exp (-θ ^ 2 / 2 - β ^ 2 / 2)
  rw [show -(2 / √(2 * π)) * Real.exp (-θ ^ 2 / 2 - β ^ 2 / 2) * Real.sinh (β * θ) =
      c * (-Real.sinh (β * θ)) by dsimp [c]; ring,
    show 2 / √(2 * π) * Real.exp (-θ ^ 2 / 2 - β ^ 2 / 2) *
        (θ * Real.sinh (β * θ) - β * Real.cosh (β * θ)) =
      c * (θ * Real.sinh (β * θ) - β * Real.cosh (β * θ)) from rfl,
    gaussSPoly_homog, gaussSPoly_sinh_cosh]
  ring

/-- Exact factorization of `gaussS \beta \theta` in terms of `gaussTildeS \beta \theta` with
prefactor `1 / \sqrt{2 \pi} * \exp(-\theta^2/2 - \beta^2/2)` and leading constant `2`. -/
theorem gaussS_eq_tilde (β θ : ℝ) :
    gaussS β θ =
      2 * (1 / √(2 * π) * Real.exp (-θ ^ 2 / 2 - β ^ 2 / 2)) ^ 5 * gaussTildeS β θ := by
  rw [gaussS_eq_tilde_two]
  ring

/-- Strict positivity of `gaussS \beta \theta` for all `0 < \beta` and `0 < \theta`. -/
theorem gaussS_pos {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) : 0 < gaussS β θ := by
  rw [gaussS_eq_tilde]
  have hpi : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  have hexp : 0 < Real.exp (-θ ^ 2 / 2 - β ^ 2 / 2) := Real.exp_pos _
  have htilde : 0 < gaussTildeS β θ := gaussTildeS_pos hβ hθ
  positivity

end PositivityS

end Papers.arxiv_2403_08628
