module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zakaria Derbazi, "An Optimal Selection
   Problem Associated with the Poisson Process", arXiv:2406.15616,
   https://arxiv.org/abs/2406.15616. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerParamDeriv
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Kummer Hypergeometric Function and Parameter-Quotient Monotonicity

This module formalizes Section 3 and the Appendix of Zakaria Derbazi,
*An Optimal Selection Problem Associated with the Poisson Process* (`arXiv:2406.15616v1`,
`CZ_20240918v1.tex` lines 145–260 and 745–772), developing the Kummer series, Euler integral
representations, logarithmic-derivative sign criteria, Gamma-ratio derivative signs, and
parameter-quotient derivative sign theorems for `Real.kummerM`.

## Main declarations

* `Papers.arxiv_2406_15616.kummerSeries_hasSum`,
  `Papers.arxiv_2406_15616.kummerM_eq_tsum_pochhammer`.
* `Papers.arxiv_2406_15616.kummerM_eq_euler_beta_integral`,
  `Papers.arxiv_2406_15616.kummerEulerKernel`,
  `Papers.arxiv_2406_15616.kummerEulerKernel_def`,
  `Papers.arxiv_2406_15616.kummerEulerKernel_eq_euler_integral`,
  `Papers.arxiv_2406_15616.integrableOn_kummerEulerKernel`,
  `Papers.arxiv_2406_15616.kummerM_eq_gamma_mul_kummerEulerKernel`,
  `Papers.arxiv_2406_15616.kummerEulerKernel_pos`,
  `Papers.arxiv_2406_15616.gamma_eq_euler_integral`.
* `Papers.arxiv_2406_15616.sign_deriv_log`,
  `Papers.arxiv_2406_15616.sign_deriv_mul_of_same_sign`,
  `Papers.arxiv_2406_15616.sign_deriv_div_of_opp_sign`,
  `Papers.arxiv_2406_15616.sign_deriv_log_on`,
  `Papers.arxiv_2406_15616.sign_deriv_mul_on_of_same_sign`,
  `Papers.arxiv_2406_15616.sign_deriv_div_on_of_opp_sign`.
* `Papers.arxiv_2406_15616.sign_deriv_gamma_ratio`,
  `Papers.arxiv_2406_15616.sign_deriv_gamma_affine_ratio`.
* `Papers.arxiv_2406_15616.kummerM_div_fst_eq_kernel`,
  `Papers.arxiv_2406_15616.deriv_log_kummerM_div_fst`,
  `Papers.arxiv_2406_15616.kummerM_div_snd_eq_kernel`,
  `Papers.arxiv_2406_15616.deriv_log_kummerM_div_snd`,
  `Papers.arxiv_2406_15616.sign_deriv_kummerM_ratio_fst`,
  `Papers.arxiv_2406_15616.sign_deriv_kummerM_ratio_snd`.
* `Papers.arxiv_2406_15616.deriv_log_gamma_sub_ratio_sign`,
  `Papers.arxiv_2406_15616.erratum_kummer_signn_fst_counterexample`.

## Source correspondence

* `CZ_20240918v1.tex` (`arXiv:2406.15616v1`):
  - `\eqref{Kummer}`: `kummerSeries_hasSum`, `kummerM_eq_tsum_pochhammer`.
  - `\eqref{kummer.integral2}`: `kummerM_eq_euler_beta_integral`.
  - `\eqref{HGF.gamma}`: `gamma_eq_euler_integral`.
  - `\label{lem.monotonicity.log}`: `sign_deriv_log`, `sign_deriv_mul_of_same_sign`,
    `sign_deriv_div_of_opp_sign` (and open-set variants `*_on*`).
  - `\label{lem.gamma.sign}`: `sign_deriv_gamma_ratio`, `sign_deriv_gamma_affine_ratio`.
  - `\eqref{proof.kummer.terms.check.Da}`: `kummerEulerKernel`, `kummerEulerKernel_def`,
    `kummerM_eq_gamma_mul_kummerEulerKernel`, `kummerM_div_fst_eq_kernel`,
    `deriv_log_kummerM_div_fst`.
  - `\label{kummer.signn}` part (i) (repaired sign): `sign_deriv_kummerM_ratio_fst`.
  - `\label{kummer.signn}` part (ii) & Appendix (`\eqref{proofkummer}`):
    `kummerM_div_snd_eq_kernel`, `deriv_log_kummerM_div_snd`, `sign_deriv_kummerM_ratio_snd`.

## Formalization Notes

* In `\label{kummer.signn}` part (i) (`arXiv:2406.15616v1`, `CZ_20240918v1.tex` lines 215 and
  238–256), the theorem statement reports `\mathrm{sgn}(c_1 - c_2)`, which is inverted relative
  to the true derivative sign `\mathrm{sgn}(c_2 - c_1)` (indeed, the closing sentence of the
  proof derives `\mathrm{sgn}(c_2 - c_1)`). Furthermore, in the integral proof of
  `\eqref{proof.kummer.terms.check.Da}` (line 238), differentiating
  `u \mapsto \log(\Gamma(c_2 - u) / \Gamma(c_1 - u))` introduces a chain-rule minus sign, giving
  `\mathrm{sgn}(c_1 - c_2)` rather than `\mathrm{sgn}(c_2 - c_1)`
  (`deriv_log_gamma_sub_ratio_sign`), so the two summands in `\eqref{proof.kummer.terms.check.Da}`
  have opposite signs rather than the same sign. Theorem `sign_deriv_kummerM_ratio_fst` proves
  the repaired sign `\mathrm{sgn}(c_2 - c_1)`, and `erratum_kummer_signn_fst_counterexample`
  exhibits the explicit counterexample `(a, c₁, c₂, x) = (1, 2, 3, 1)` to `\mathrm{sgn}(c_1 - c_2)`.
* In the Appendix proof of `\label{kummer.signn}` part (ii) (`CZ_20240918v1.tex` lines 748–771),
  the stated sign `\mathrm{sgn}(a_2 - a_1)` is valid (`sign_deriv_kummerM_ratio_snd`), while the
  intermediate display `\eqref{proofkummer}` and subsequent sign calculation contain typographical
  swaps (`M(a_1, c, x) / M(a_1, c, x)`, `\log D_c`, `\phi(a, c_1, x) / \phi(a, c_2, x)`, a
  reversed sign in `\phi_c`, and `c_1 - c_2` in place of `a_2 - a_1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2406_15616

open Filter MeasureTheory Set
open scoped Nat Topology

/-! ### Series and Integral Representations -/

private theorem add_natCast_ne_zero {c : ℝ} (hc : 0 < c) (j : ℕ) : c + j ≠ 0 := by
  linarith [Nat.cast_nonneg (α := ℝ) j]

/-- Kummer's hypergeometric series converges to `Real.kummerM a c x` for `0 < c` and
`a, x : ℝ`. -/
theorem kummerSeries_hasSum (a : ℝ) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    HasSum (fun j : ℕ ↦
      (ascPochhammer ℝ j).eval a / (ascPochhammer ℝ j).eval c * (x ^ j / (j ! : ℝ)))
      (Real.kummerM a c x) := by
  refine (Real.hasSum_kummerM a (add_natCast_ne_zero hc) x).congr_fun fun j ↦ ?_
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Power-series representation of `Real.kummerM a c x` for `0 < c` and `a, x : ℝ`. -/
theorem kummerM_eq_tsum_pochhammer (a : ℝ) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    Real.kummerM a c x =
      ∑' j : ℕ,
        (ascPochhammer ℝ j).eval a / (ascPochhammer ℝ j).eval c * (x ^ j / (j ! : ℝ)) :=
  (kummerSeries_hasSum a hc x).tsum_eq.symm

/-- Euler Beta integral representation of `Real.kummerM a c x` for `0 < a < c` and `x : ℝ`. -/
theorem kummerM_eq_euler_beta_integral {a c : ℝ} (ha : 0 < a) (hac : a < c) (x : ℝ) :
    Real.kummerM a c x =
      (Real.Gamma c / (Real.Gamma a * Real.Gamma (c - a))) *
        ∫ u in (0 : ℝ)..1, Real.exp (x * u) * u ^ (a - 1) * (1 - u) ^ (c - a - 1) :=
  Real.kummerM_eq_euler_integral ha hac x

/-- Unnormalized Euler integral kernel for `Real.kummerM a c x` over `(0, 1)`. -/
@[expose] def kummerEulerKernel (a c x : ℝ) : ℝ :=
  ∫ u in Set.Ioo (0 : ℝ) 1,
    Real.exp (x * u) * (u / (1 - u)) ^ (a - 1) * (1 - u) ^ (c - 2)

/-- Defining formula for `kummerEulerKernel`. -/
theorem kummerEulerKernel_def (a c x : ℝ) :
    kummerEulerKernel a c x =
      ∫ u in Set.Ioo (0 : ℝ) 1,
        Real.exp (x * u) * (u / (1 - u)) ^ (a - 1) * (1 - u) ^ (c - 2) :=
  rfl

private theorem kummerEulerKernel_integrand_eq {a c x u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    Real.exp (x * u) * (u / (1 - u)) ^ (a - 1) * (1 - u) ^ (c - 2) =
      Real.exp (x * u) * u ^ (a - 1) * (1 - u) ^ (c - a - 1) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  rw [Real.div_rpow hu.1.le h1u.le, div_eq_mul_inv, ← Real.rpow_neg h1u.le]
  have hpow : (1 - u) ^ (-(a - 1)) * (1 - u) ^ (c - 2) = (1 - u) ^ (c - a - 1) := by
    rw [← Real.rpow_add h1u]; congr 1; ring
  calc Real.exp (x * u) * (u ^ (a - 1) * (1 - u) ^ (-(a - 1))) * (1 - u) ^ (c - 2)
      = Real.exp (x * u) * u ^ (a - 1) * ((1 - u) ^ (-(a - 1)) * (1 - u) ^ (c - 2)) := by ring
    _ = Real.exp (x * u) * u ^ (a - 1) * (1 - u) ^ (c - a - 1) := by rw [hpow]

/-- Equivalence between `kummerEulerKernel a c x` on `(0, 1)` and the Euler Beta interval
integral on `0..1`. -/
theorem kummerEulerKernel_eq_euler_integral (a c x : ℝ) :
    kummerEulerKernel a c x =
      ∫ u in (0 : ℝ)..1, Real.exp (x * u) * u ^ (a - 1) * (1 - u) ^ (c - a - 1) := by
  rw [kummerEulerKernel_def, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ hu ↦ kummerEulerKernel_integrand_eq hu

/-- Integrability of the unnormalized Euler kernel integrand on `(0, 1)` for `0 < a < c` and
`x : ℝ`. -/
theorem integrableOn_kummerEulerKernel {a c : ℝ} (ha : 0 < a) (hac : a < c) (x : ℝ) :
    IntegrableOn (fun u ↦ Real.exp (x * u) * (u / (1 - u)) ^ (a - 1) * (1 - u) ^ (c - 2))
      (Set.Ioo (0 : ℝ) 1) := by
  have hw : IntervalIntegrable (fun u : ℝ ↦ u ^ (a - 1) * (1 - u) ^ (c - a - 1)) volume 0 1 :=
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha (sub_pos.mpr hac) ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩
  have hcont : ContinuousOn (fun u : ℝ ↦ Real.exp (x * u)) (Set.uIcc 0 1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hint : IntervalIntegrable
      (fun u : ℝ ↦ Real.exp (x * u) * u ^ (a - 1) * (1 - u) ^ (c - a - 1)) volume 0 1 := by
    simpa only [mul_assoc] using hw.continuousOn_mul hcont
  exact (hint.1.mono_set Ioo_subset_Ioc_self).congr_fun
    (fun _ hu ↦ (kummerEulerKernel_integrand_eq hu).symm) measurableSet_Ioo

/-- Unnormalized Euler-kernel factorization of `Real.kummerM a c x` for `0 < a < c` and
`x : ℝ`. -/
theorem kummerM_eq_gamma_mul_kummerEulerKernel {a c : ℝ} (ha : 0 < a) (hac : a < c) (x : ℝ) :
    Real.kummerM a c x =
      (Real.Gamma c / (Real.Gamma a * Real.Gamma (c - a))) * kummerEulerKernel a c x := by
  rw [kummerEulerKernel_eq_euler_integral, kummerM_eq_euler_beta_integral ha hac x]

/-- Strict positivity of `kummerEulerKernel a c x` for `0 < a < c` and `x : ℝ`. -/
theorem kummerEulerKernel_pos {a c : ℝ} (ha : 0 < a) (hac : a < c) (x : ℝ) :
    0 < kummerEulerKernel a c x := by
  have hpref : 0 < Real.Gamma c / (Real.Gamma a * Real.Gamma (c - a)) :=
    div_pos (Real.Gamma_pos_of_pos (ha.trans hac))
      (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos (sub_pos.mpr hac)))
  have hM : 0 < Real.kummerM a c x := Real.kummerM_pos ha hac x
  rw [kummerM_eq_gamma_mul_kummerEulerKernel ha hac x] at hM
  exact pos_of_mul_pos_right hM hpref.le

/-- Euler's integral of the second kind for `Real.Gamma x` when `0 < x`. -/
theorem gamma_eq_euler_integral {x : ℝ} (hx : 0 < x) :
    Real.Gamma x = ∫ u in Set.Ioi (0 : ℝ), u ^ (x - 1) * Real.exp (-u) := by
  rw [Real.Gamma_eq_integral hx]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _

/-! ### Logarithmic Derivative Sign Rules -/

/-- Logarithmic derivative preserves `Real.sign` at any point where `f` is differentiable and
strictly positive. -/
theorem sign_deriv_log {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) (hx : 0 < f x) :
    Real.sign (deriv (fun t ↦ Real.log (f t)) x) = Real.sign (deriv f x) :=
  Real.sign_deriv_log_comp hf hx

/-- Product derivative sign rule: for differentiable functions `f, g` strictly positive at `x`,
if `deriv f x` and `deriv g x` have equal `Real.sign`, then `deriv (f * g) x` shares that
`Real.sign`. -/
theorem sign_deriv_mul_of_same_sign {f g : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hfx : 0 < f x) (hgx : 0 < g x)
    (hsame : Real.sign (deriv f x) = Real.sign (deriv g x)) :
    Real.sign (deriv (fun t ↦ f t * g t) x) = Real.sign (deriv f x) :=
  Real.sign_deriv_mul_of_eq hf hg hfx hgx hsame

/-- Quotient derivative sign rule: for differentiable functions `f, g` strictly positive at `x`,
if `deriv f x` and `deriv g x` have opposite `Real.sign`, then `deriv (f / g) x` shares the
`Real.sign` of `deriv f x`. -/
theorem sign_deriv_div_of_opp_sign {f g : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hfx : 0 < f x) (hgx : 0 < g x)
    (hopp : Real.sign (deriv f x) = -Real.sign (deriv g x)) :
    Real.sign (deriv (fun t ↦ f t / g t) x) = Real.sign (deriv f x) :=
  Real.sign_deriv_div_of_eq_neg hf hg hfx hgx hopp

/-- Open-set version of `sign_deriv_log` for positive differentiable functions on an open set
`I ⊆ ℝ`. -/
theorem sign_deriv_log_on {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f I) (hpos : ∀ t ∈ I, 0 < f t) {x : ℝ} (hx : x ∈ I) :
    Real.sign (deriv (fun t ↦ Real.log (f t)) x) = Real.sign (deriv f x) :=
  sign_deriv_log (hf.differentiableAt (hI.mem_nhds hx)) (hpos x hx)

/-- Open-set version of `sign_deriv_mul_of_same_sign` for positive differentiable functions on an
open set `I ⊆ ℝ`. -/
theorem sign_deriv_mul_on_of_same_sign {I : Set ℝ} (hI : IsOpen I) {f g : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f I) (hg : DifferentiableOn ℝ g I)
    (hf_pos : ∀ t ∈ I, 0 < f t) (hg_pos : ∀ t ∈ I, 0 < g t) {x : ℝ} (hx : x ∈ I)
    (hsame : Real.sign (deriv f x) = Real.sign (deriv g x)) :
    Real.sign (deriv (fun t ↦ f t * g t) x) = Real.sign (deriv f x) :=
  sign_deriv_mul_of_same_sign (hf.differentiableAt (hI.mem_nhds hx))
    (hg.differentiableAt (hI.mem_nhds hx)) (hf_pos x hx) (hg_pos x hx) hsame

/-- Open-set version of `sign_deriv_div_of_opp_sign` for positive differentiable functions on an
open set `I ⊆ ℝ`. -/
theorem sign_deriv_div_on_of_opp_sign {I : Set ℝ} (hI : IsOpen I) {f g : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f I) (hg : DifferentiableOn ℝ g I)
    (hf_pos : ∀ t ∈ I, 0 < f t) (hg_pos : ∀ t ∈ I, 0 < g t) {x : ℝ} (hx : x ∈ I)
    (hopp : Real.sign (deriv f x) = -Real.sign (deriv g x)) :
    Real.sign (deriv (fun t ↦ f t / g t) x) = Real.sign (deriv f x) :=
  sign_deriv_div_of_opp_sign (hf.differentiableAt (hI.mem_nhds hx))
    (hg.differentiableAt (hI.mem_nhds hx)) (hf_pos x hx) (hg_pos x hx) hopp

/-! ### Gamma-Ratio Derivative Sign -/

/-- Sign of the derivative of `t ↦ Real.Gamma t / Real.Gamma (t + c)` at `x` when `0 < x` and
`0 < x + c`. -/
theorem sign_deriv_gamma_ratio {c x : ℝ} (hx : 0 < x) (hxc : 0 < x + c) :
    Real.sign (deriv (fun t ↦ Real.Gamma t / Real.Gamma (t + c)) x) = -Real.sign c :=
  Real.sign_deriv_Gamma_div_Gamma_add hx hxc

/-- Sign of the derivative of an affine Gamma ratio
`t ↦ Real.Gamma (a * t + x₁) / Real.Gamma (a * t + x₂)` when `0 < a * x + x₁` and
`0 < a * x + x₂`. -/
theorem sign_deriv_gamma_affine_ratio {a x₁ x₂ x : ℝ} (hx₁ : 0 < a * x + x₁)
    (hx₂ : 0 < a * x + x₂) :
    Real.sign (deriv (fun t ↦ Real.Gamma (a * t + x₁) / Real.Gamma (a * t + x₂)) x) =
      Real.sign a * Real.sign (x₁ - x₂) := by
  have hsum : 0 < (a * x + x₁) + (x₂ - x₁) := by linarith
  have hG := Real.hasDerivAt_Gamma_div_Gamma_add hx₁ hsum
  have haff : HasDerivAt (fun t : ℝ ↦ a * t + x₁) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const x₁
  have hcomp : HasDerivAt (fun t : ℝ ↦ Real.Gamma (a * t + x₁) / Real.Gamma (a * t + x₂))
      ((Real.Gamma (a * x + x₁) / Real.Gamma ((a * x + x₁) + (x₂ - x₁)) *
        (Real.digamma (a * x + x₁) - Real.digamma ((a * x + x₁) + (x₂ - x₁)))) * a) x :=
    (hG.comp x haff).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by dsimp; ring_nf)
  rw [hcomp.deriv, Real.sign_mul, ← Real.deriv_Gamma_div_Gamma_add hx₁ hsum,
    sign_deriv_gamma_ratio hx₁ hsum, ← Real.sign_neg, show -(x₂ - x₁) = x₁ - x₂ by ring, mul_comm]

/-! ### Quotient Factorizations and Parameter-Quotient Derivative Signs -/

private theorem gamma_differentiableAt_of_pos {y : ℝ} (hy : 0 < y) :
    DifferentiableAt ℝ Real.Gamma y :=
  Real.differentiableAt_Gamma fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]

private theorem differentiableAt_gamma_sub_ratio {c₁ c₂ a : ℝ} (hc₁ : a < c₁) (hc₂ : a < c₂) :
    DifferentiableAt ℝ (fun u ↦ Real.Gamma (c₂ - u) / Real.Gamma (c₁ - u)) a := by
  have hd₂ : DifferentiableAt ℝ (fun u : ℝ ↦ Real.Gamma (c₂ - u)) a :=
    DifferentiableAt.comp (g := Real.Gamma) a (gamma_differentiableAt_of_pos (sub_pos.mpr hc₂))
      (((hasDerivAt_const a c₂).sub (hasDerivAt_id a)).differentiableAt)
  have hd₁ : DifferentiableAt ℝ (fun u : ℝ ↦ Real.Gamma (c₁ - u)) a :=
    DifferentiableAt.comp (g := Real.Gamma) a (gamma_differentiableAt_of_pos (sub_pos.mpr hc₁))
      (((hasDerivAt_const a c₁).sub (hasDerivAt_id a)).differentiableAt)
  exact hd₂.div hd₁ (Real.Gamma_pos_of_pos (sub_pos.mpr hc₁)).ne'

private theorem differentiableAt_gamma_add_neg_ratio {a₁ a₂ c : ℝ} (ha₁ : a₁ < c) (ha₂ : a₂ < c) :
    DifferentiableAt ℝ (fun v ↦ Real.Gamma (v - a₂) / Real.Gamma (v - a₁)) c := by
  have hd₂ : DifferentiableAt ℝ (fun v : ℝ ↦ Real.Gamma (v - a₂)) c :=
    DifferentiableAt.comp (g := Real.Gamma) c (gamma_differentiableAt_of_pos (sub_pos.mpr ha₂))
      (((hasDerivAt_id c).sub_const a₂).differentiableAt)
  have hd₁ : DifferentiableAt ℝ (fun v : ℝ ↦ Real.Gamma (v - a₁)) c :=
    DifferentiableAt.comp (g := Real.Gamma) c (gamma_differentiableAt_of_pos (sub_pos.mpr ha₁))
      (((hasDerivAt_id c).sub_const a₁).differentiableAt)
  exact hd₂.div hd₁ (Real.Gamma_pos_of_pos (sub_pos.mpr ha₁)).ne'

private theorem differentiableAt_kummerEulerKernel_fst {a c : ℝ} (ha : 0 < a) (hac : a < c)
    (x : ℝ) :
    DifferentiableAt ℝ (fun u ↦ kummerEulerKernel u c x) a := by
  have hc : 0 < c := ha.trans hac
  let rhs : ℝ → ℝ := fun u ↦
    (Real.Gamma u * Real.Gamma (c - u) / Real.Gamma c) * Real.kummerM u c x
  have hev : (fun u ↦ kummerEulerKernel u c x) =ᶠ[𝓝 a] rhs := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨ha, hac⟩] with u hu
    have hM := kummerM_eq_gamma_mul_kummerEulerKernel hu.1 hu.2 x
    have hGa : Real.Gamma u ≠ 0 := (Real.Gamma_pos_of_pos hu.1).ne'
    have hGca : Real.Gamma (c - u) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hu.2)).ne'
    have hGc : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc).ne'
    dsimp only [rhs]; rw [hM]; field_simp [hGa, hGca, hGc]
  have hd_Gcu : DifferentiableAt ℝ (fun u : ℝ ↦ Real.Gamma (c - u)) a :=
    DifferentiableAt.comp (g := Real.Gamma) a (gamma_differentiableAt_of_pos (sub_pos.mpr hac))
      (((hasDerivAt_const a c).sub (hasDerivAt_id a)).differentiableAt)
  exact ((((gamma_differentiableAt_of_pos ha).mul hd_Gcu).div_const (Real.Gamma c)).mul
    (Real.hasDerivAt_kummerM_fst ha hc x).differentiableAt).congr_of_eventuallyEq hev

private theorem differentiableAt_kummerEulerKernel_snd {a c : ℝ} (ha : 0 < a) (hac : a < c)
    (x : ℝ) :
    DifferentiableAt ℝ (fun v ↦ kummerEulerKernel a v x) c := by
  let rhs : ℝ → ℝ := fun v ↦
    (Real.Gamma a * Real.Gamma (v - a) / Real.Gamma v) * Real.kummerM a v x
  have hev : (fun v ↦ kummerEulerKernel a v x) =ᶠ[𝓝 c] rhs := by
    filter_upwards [Ioi_mem_nhds hac] with v hv
    have hM := kummerM_eq_gamma_mul_kummerEulerKernel ha hv x
    have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hGva : Real.Gamma (v - a) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hv)).ne'
    have hGv : Real.Gamma v ≠ 0 := (Real.Gamma_pos_of_pos (ha.trans hv)).ne'
    dsimp only [rhs]; rw [hM]; field_simp [hGa, hGva, hGv]
  have hd_Gva : DifferentiableAt ℝ (fun v : ℝ ↦ Real.Gamma (v - a)) c :=
    DifferentiableAt.comp (g := Real.Gamma) c (gamma_differentiableAt_of_pos (sub_pos.mpr hac))
      (((hasDerivAt_id c).sub_const a).differentiableAt)
  exact (((hd_Gva.const_mul (Real.Gamma a)).div (gamma_differentiableAt_of_pos (ha.trans hac))
    (Real.Gamma_pos_of_pos (ha.trans hac)).ne').mul
    (Real.hasDerivAt_kummerM_snd a (ha.trans hac) x).differentiableAt).congr_of_eventuallyEq hev

/-- Quotient factorization of `Real.kummerM a c₁ x / Real.kummerM a c₂ x` via
`kummerEulerKernel` for `0 < a < c₁, c₂` and `x : ℝ`. -/
theorem kummerM_div_fst_eq_kernel {a c₁ c₂ : ℝ} (ha : 0 < a) (hac₁ : a < c₁) (hac₂ : a < c₂)
    (x : ℝ) :
    Real.kummerM a c₁ x / Real.kummerM a c₂ x =
      (Real.Gamma c₁ / Real.Gamma c₂) * (Real.Gamma (c₂ - a) / Real.Gamma (c₁ - a)) *
        (kummerEulerKernel a c₁ x / kummerEulerKernel a c₂ x) := by
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGc₁ : Real.Gamma c₁ ≠ 0 := (Real.Gamma_pos_of_pos (ha.trans hac₁)).ne'
  have hGc₂ : Real.Gamma c₂ ≠ 0 := (Real.Gamma_pos_of_pos (ha.trans hac₂)).ne'
  have hGc₁a : Real.Gamma (c₁ - a) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hac₁)).ne'
  have hGc₂a : Real.Gamma (c₂ - a) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hac₂)).ne'
  have hk₂ : kummerEulerKernel a c₂ x ≠ 0 := (kummerEulerKernel_pos ha hac₂ x).ne'
  rw [kummerM_eq_gamma_mul_kummerEulerKernel ha hac₁ x,
    kummerM_eq_gamma_mul_kummerEulerKernel ha hac₂ x]
  field_simp [hGa, hGc₁, hGc₂, hGc₁a, hGc₂a, hk₂]

/-- Logarithmic-derivative decomposition of `u ↦ Real.kummerM u c₁ x / Real.kummerM u c₂ x` at
`a` for `0 < a < c₁, c₂` and `x : ℝ`. -/
theorem deriv_log_kummerM_div_fst {a c₁ c₂ : ℝ} (ha : 0 < a) (hac₁ : a < c₁) (hac₂ : a < c₂)
    (x : ℝ) :
    deriv (fun u ↦ Real.log (Real.kummerM u c₁ x / Real.kummerM u c₂ x)) a =
      deriv (fun u ↦ Real.log (Real.Gamma (c₂ - u) / Real.Gamma (c₁ - u))) a +
        deriv (fun u ↦ Real.log (kummerEulerKernel u c₁ x / kummerEulerKernel u c₂ x)) a := by
  let C : ℝ := Real.Gamma c₁ / Real.Gamma c₂
  have hC_pos : 0 < C :=
    div_pos (Real.Gamma_pos_of_pos (ha.trans hac₁)) (Real.Gamma_pos_of_pos (ha.trans hac₂))
  have hev : (fun u ↦ Real.log (Real.kummerM u c₁ x / Real.kummerM u c₂ x)) =ᶠ[𝓝 a]
      fun u ↦ Real.log C + Real.log (Real.Gamma (c₂ - u) / Real.Gamma (c₁ - u)) +
        Real.log (kummerEulerKernel u c₁ x / kummerEulerKernel u c₂ x) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨ha, lt_min hac₁ hac₂⟩] with u hu
    have hu₁ : u < c₁ := hu.2.trans_le (min_le_left _ _)
    have hu₂ : u < c₂ := hu.2.trans_le (min_le_right _ _)
    have hGr : 0 < Real.Gamma (c₂ - u) / Real.Gamma (c₁ - u) :=
      div_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hu₂))
        (Real.Gamma_pos_of_pos (sub_pos.mpr hu₁))
    have hkr : 0 < kummerEulerKernel u c₁ x / kummerEulerKernel u c₂ x :=
      div_pos (kummerEulerKernel_pos hu.1 hu₁ x) (kummerEulerKernel_pos hu.1 hu₂ x)
    rw [kummerM_div_fst_eq_kernel hu.1 hu₁ hu₂ x,
      Real.log_mul (mul_pos hC_pos hGr).ne' hkr.ne', Real.log_mul hC_pos.ne' hGr.ne']
  have hd_G : DifferentiableAt ℝ
      (fun u ↦ Real.log (Real.Gamma (c₂ - u) / Real.Gamma (c₁ - u))) a :=
    (differentiableAt_gamma_sub_ratio hac₁ hac₂).log
      (div_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hac₂))
        (Real.Gamma_pos_of_pos (sub_pos.mpr hac₁))).ne'
  have hd_k : DifferentiableAt ℝ
      (fun u ↦ Real.log (kummerEulerKernel u c₁ x / kummerEulerKernel u c₂ x)) a :=
    ((differentiableAt_kummerEulerKernel_fst ha hac₁ x).div
      (differentiableAt_kummerEulerKernel_fst ha hac₂ x)
      (kummerEulerKernel_pos ha hac₂ x).ne').log
      (div_pos (kummerEulerKernel_pos ha hac₁ x) (kummerEulerKernel_pos ha hac₂ x)).ne'
  rw [hev.deriv_eq, deriv_fun_add (hd_G.const_add (Real.log C)) hd_k, deriv_const_add]

/-- Quotient factorization of `Real.kummerM a₁ c x / Real.kummerM a₂ c x` via
`kummerEulerKernel` for `0 < a₁, a₂ < c` and `x : ℝ`. -/
theorem kummerM_div_snd_eq_kernel {a₁ a₂ c : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hac₁ : a₁ < c)
    (hac₂ : a₂ < c) (x : ℝ) :
    Real.kummerM a₁ c x / Real.kummerM a₂ c x =
      (Real.Gamma a₂ / Real.Gamma a₁) * (Real.Gamma (c - a₂) / Real.Gamma (c - a₁)) *
        (kummerEulerKernel a₁ c x / kummerEulerKernel a₂ c x) := by
  have hGa₁ : Real.Gamma a₁ ≠ 0 := (Real.Gamma_pos_of_pos ha₁).ne'
  have hGa₂ : Real.Gamma a₂ ≠ 0 := (Real.Gamma_pos_of_pos ha₂).ne'
  have hGc : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos (ha₁.trans hac₁)).ne'
  have hGca₁ : Real.Gamma (c - a₁) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hac₁)).ne'
  have hGca₂ : Real.Gamma (c - a₂) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hac₂)).ne'
  have hk₂ : kummerEulerKernel a₂ c x ≠ 0 := (kummerEulerKernel_pos ha₂ hac₂ x).ne'
  rw [kummerM_eq_gamma_mul_kummerEulerKernel ha₁ hac₁ x,
    kummerM_eq_gamma_mul_kummerEulerKernel ha₂ hac₂ x]
  field_simp [hGa₁, hGa₂, hGc, hGca₁, hGca₂, hk₂]

/-- Logarithmic-derivative decomposition of `v ↦ Real.kummerM a₁ v x / Real.kummerM a₂ v x` at
`c` for `0 < a₁, a₂ < c` and `x : ℝ`. -/
theorem deriv_log_kummerM_div_snd {a₁ a₂ c : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hac₁ : a₁ < c)
    (hac₂ : a₂ < c) (x : ℝ) :
    deriv (fun v ↦ Real.log (Real.kummerM a₁ v x / Real.kummerM a₂ v x)) c =
      deriv (fun v ↦ Real.log (Real.Gamma (v - a₂) / Real.Gamma (v - a₁))) c +
        deriv (fun v ↦ Real.log (kummerEulerKernel a₁ v x / kummerEulerKernel a₂ v x)) c := by
  let C : ℝ := Real.Gamma a₂ / Real.Gamma a₁
  have hC_pos : 0 < C := div_pos (Real.Gamma_pos_of_pos ha₂) (Real.Gamma_pos_of_pos ha₁)
  have hev : (fun v ↦ Real.log (Real.kummerM a₁ v x / Real.kummerM a₂ v x)) =ᶠ[𝓝 c]
      fun v ↦ Real.log C + Real.log (Real.Gamma (v - a₂) / Real.Gamma (v - a₁)) +
        Real.log (kummerEulerKernel a₁ v x / kummerEulerKernel a₂ v x) := by
    filter_upwards [Ioi_mem_nhds (max_lt hac₁ hac₂)] with v hv
    have hv₁ : a₁ < v := (le_max_left _ _).trans_lt hv
    have hv₂ : a₂ < v := (le_max_right _ _).trans_lt hv
    have hGr : 0 < Real.Gamma (v - a₂) / Real.Gamma (v - a₁) :=
      div_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hv₂))
        (Real.Gamma_pos_of_pos (sub_pos.mpr hv₁))
    have hkr : 0 < kummerEulerKernel a₁ v x / kummerEulerKernel a₂ v x :=
      div_pos (kummerEulerKernel_pos ha₁ hv₁ x) (kummerEulerKernel_pos ha₂ hv₂ x)
    rw [kummerM_div_snd_eq_kernel ha₁ ha₂ hv₁ hv₂ x,
      Real.log_mul (mul_pos hC_pos hGr).ne' hkr.ne', Real.log_mul hC_pos.ne' hGr.ne']
  have hd_G : DifferentiableAt ℝ
      (fun v ↦ Real.log (Real.Gamma (v - a₂) / Real.Gamma (v - a₁))) c :=
    (differentiableAt_gamma_add_neg_ratio hac₁ hac₂).log
      (div_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hac₂))
        (Real.Gamma_pos_of_pos (sub_pos.mpr hac₁))).ne'
  have hd_k : DifferentiableAt ℝ
      (fun v ↦ Real.log (kummerEulerKernel a₁ v x / kummerEulerKernel a₂ v x)) c :=
    ((differentiableAt_kummerEulerKernel_snd ha₁ hac₁ x).div
      (differentiableAt_kummerEulerKernel_snd ha₂ hac₂ x)
      (kummerEulerKernel_pos ha₂ hac₂ x).ne').log
      (div_pos (kummerEulerKernel_pos ha₁ hac₁ x) (kummerEulerKernel_pos ha₂ hac₂ x)).ne'
  rw [hev.deriv_eq, deriv_fun_add (hd_G.const_add (Real.log C)) hd_k, deriv_const_add]

/-- First-parameter derivative sign for a quotient of Kummer functions:
for `0 < x`, `0 < a`, `a < c₁`, and `a < c₂`,
`Real.sign (deriv (fun u ↦ Real.kummerM u c₁ x / Real.kummerM u c₂ x) a) = Real.sign (c₂ - c₁)`.
-/
theorem sign_deriv_kummerM_ratio_fst {x a c₁ c₂ : ℝ} (hx : 0 < x) (ha : 0 < a) (hac₁ : a < c₁)
    (hac₂ : a < c₂) :
    Real.sign (deriv (fun u ↦ Real.kummerM u c₁ x / Real.kummerM u c₂ x) a) =
      Real.sign (c₂ - c₁) :=
  Real.sign_deriv_kummerM_div_fst hx ha (ha.trans hac₁) (ha.trans hac₂)

/-- Second-parameter derivative sign for a quotient of Kummer functions:
for `0 < x`, `0 < a₁`, `0 < a₂`, `a₁ < c`, and `a₂ < c`,
`Real.sign (deriv (fun v ↦ Real.kummerM a₁ v x / Real.kummerM a₂ v x) c) = Real.sign (a₂ - a₁)`.
-/
theorem sign_deriv_kummerM_ratio_snd {x a₁ a₂ c : ℝ} (hx : 0 < x) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hac₁ : a₁ < c) (hac₂ : a₂ < c) :
    Real.sign (deriv (fun v ↦ Real.kummerM a₁ v x / Real.kummerM a₂ v x) c) =
      Real.sign (a₂ - a₁) := by
  rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
  · rw [Real.sign_of_pos (Real.deriv_kummerM_div_snd_pos_of_lt hx ha₁ hlt (ha₁.trans hac₁)),
      Real.sign_of_pos (sub_pos.mpr hlt)]
  · exact Real.sign_deriv_kummerM_div_snd hx ha₁ ha₂ (ha₁.trans hac₁)
  · rw [Real.sign_of_neg (Real.deriv_kummerM_div_snd_neg_of_lt hx ha₂ hgt (ha₂.trans hac₂)),
      Real.sign_of_neg (sub_neg.mpr hgt)]

/-! ### Source Erratum Counterexample and Sign Verification -/

/-- Exact sign of the Gamma-ratio logarithmic derivative appearing in the integral factorization
of `u ↦ Real.kummerM u c₁ x / Real.kummerM u c₂ x`: for `a < c₁` and `a < c₂`,
`Real.sign (deriv (fun u ↦ Real.log (Real.Gamma (c₂ - u) / Real.Gamma (c₁ - u))) a) =`
`Real.sign (c₁ - c₂)`. -/
theorem deriv_log_gamma_sub_ratio_sign {a c₁ c₂ : ℝ} (hc₁ : a < c₁) (hc₂ : a < c₂) :
    Real.sign (deriv (fun u ↦ Real.log (Real.Gamma (c₂ - u) / Real.Gamma (c₁ - u))) a) =
      Real.sign (c₁ - c₂) := by
  have hpos : 0 < Real.Gamma (c₂ - a) / Real.Gamma (c₁ - a) :=
    div_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hc₂)) (Real.Gamma_pos_of_pos (sub_pos.mpr hc₁))
  rw [sign_deriv_log (differentiableAt_gamma_sub_ratio hc₁ hc₂) hpos]
  have haff := sign_deriv_gamma_affine_ratio (a := -1) (x₁ := c₂) (x₂ := c₁) (x := a)
    (by linarith) (by linarith)
  have heq : (fun u : ℝ ↦ Real.Gamma (-1 * u + c₂) / Real.Gamma (-1 * u + c₁)) =
      fun u : ℝ ↦ Real.Gamma (c₂ - u) / Real.Gamma (c₁ - u) := by
    ext u; ring_nf
  rw [heq, Real.sign_neg, Real.sign_one, neg_one_mul, ← Real.sign_neg, neg_sub] at haff
  exact haff

/-- Explicit counterexample refuting the inverted sign `Real.sign (c₁ - c₂)` stated for the
first-parameter Kummer quotient derivative in the source paper: at `(a, c₁, c₂, x) = (1, 2, 3, 1)`,
the derivative sign is `1`, whereas `Real.sign (2 - 3) = -1`. -/
theorem erratum_kummer_signn_fst_counterexample :
    ∃ (a c₁ c₂ x : ℝ), 0 < x ∧ 0 < a ∧ a < c₁ ∧ a < c₂ ∧
      Real.sign (deriv (fun u ↦ Real.kummerM u c₁ x / Real.kummerM u c₂ x) a) ≠
        Real.sign (c₁ - c₂) := by
  refine ⟨1, 2, 3, 1, one_pos, one_pos, by norm_num, by norm_num, ?_⟩
  rw [Real.sign_of_pos Real.deriv_kummerM_div_fst_one_two_three_pos,
    show (2 : ℝ) - 3 = -1 by norm_num, Real.sign_neg, Real.sign_one]
  norm_num

end Papers.arxiv_2406_15616

end

end
