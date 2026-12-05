module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Sobolewski, "On the behavior of
   binary block-counting functions under addition", arXiv:2412.15851 (v1),
   https://arxiv.org/abs/2412.15851. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2412_15851.BlockContraction
public import Papers.arxiv_2412_15851.Density

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Characteristic Functions, Matrix Recurrences, Fourier Inversion, and Exponential Decay

Characteristic-function analysis for Bartosz Sobolewski, *On the behavior of binary
block-counting functions under addition* (`arXiv:2412.15851v1`), under standard Lean axioms:
characteristic functions `charFun`, `condCharFun`, `charFunVec`, and `charLambdaVec`; Fourier
inversion for `blockDiffDensity`; parity matrix recurrences, unique characterization of
`charFunVec w 1 θ`, paired block recurrence, and dyadic-shift equalization; first and second
derivative moment identities at `θ = 0`; and the exponential upper bound `norm_charFun_le_exp`
with explicit constant `charFunDecayConst`, together with formal counterexamples for Proposition C.

## Main declarations

- `Papers.«arxiv-2412.15851».charFun`, `Papers.«arxiv-2412.15851».condCharFun`,
  `Papers.«arxiv-2412.15851».charFunVec`, `Papers.«arxiv-2412.15851».charLambdaVec`
- `Papers.«arxiv-2412.15851».charFun_fourier_inversion_complex`,
  `Papers.«arxiv-2412.15851».blockDiffDensity_eq_fourier_integral`
- `Papers.«arxiv-2412.15851».condCharFun_recurrence`,
  `Papers.«arxiv-2412.15851».charFunVec_two_mul`,
  `Papers.«arxiv-2412.15851».charFunVec_two_mul_add_one`,
  `Papers.«arxiv-2412.15851».charFunVec_one_eq_unique`,
  `Papers.«arxiv-2412.15851».charLambdaVec_eq_charBlockD_mulVec`,
  `Papers.«arxiv-2412.15851».charFunVec_two_pow_mul`,
  `Papers.«arxiv-2412.15851».condCharFun_two_pow_mul`
- `Papers.«arxiv-2412.15851».hasDerivAt_condCharFun`,
  `Papers.«arxiv-2412.15851».deriv_condCharFun_zero`,
  `Papers.«arxiv-2412.15851».deriv_deriv_condCharFun_zero`,
  `Papers.«arxiv-2412.15851».deriv_deriv_charFun_zero`
- `Papers.«arxiv-2412.15851».charFunDecayConst`,
  `Papers.«arxiv-2412.15851».vecInfNorm_charLambdaVec_le`,
  `Papers.«arxiv-2412.15851».norm_charFun_le_exp`,
  `Papers.«arxiv-2412.15851».counterexample_prop_char_fun_bound_periodicity`,
  `Papers.«arxiv-2412.15851».counterexample_prop_char_fun_bound_constant`

## Source correspondence

`Block_counting.tex` (`arXiv:2412.15851v1`):
- Section 3 (`\label{prop:char_fun_bound}`, `\eqref{eq:delta_int}`, lines 325–368): `charFun`,
  `charFunDecayConst`, `norm_charFun_le_exp`, `charFun_fourier_inversion_complex`,
  `blockDiffDensity_eq_fourier_integral`.
- Section 4 (`\label{prop:symmetry}`, `\eqref{eq:gamma_rec}`, `\label{prop:char_fun_rec}`,
  `\label{lem:char_fun_eq}`, lines 615, 846–959, 1142–1151): `charFun_bitCompl`, `condCharFun`,
  `charFunVec`, `condCharFun_recurrence`, `charFunVec_two_mul`, `charFunVec_two_mul_add_one`,
  `charFunVec_one_eq_unique`, `charFunVec_two_pow_mul`, `condCharFun_two_pow_mul`.
- Sections 5–6 (`\label{sec:first}`, `\label{sec:second}`, lines 1158, 1542):
  `hasDerivAt_condCharFun`, `deriv_condCharFun_zero`, `deriv_deriv_condCharFun_zero`,
  `deriv_deriv_charFun_zero`.
- Section 8 (`\eqref{eq:norm_ineq2}`, lines 2415–2625): `charLambdaVec`,
  `charLambdaVec_eq_charBlockD_mulVec`, `vecInfNorm_charLambdaVec_le`, `norm_charFun_le_exp`.

## Formalization notes

In `Block_counting.tex` (`arXiv:2412.15851v1`), Proposition C
(`\label{prop:char_fun_bound}`, lines 348–357) contains two statement discrepancies relative to
its Section 8 proof:
1. By `2π`-periodicity with `charFun w t 0 = 1`, `‖charFun w t θ‖ ≤ exp(-L N^{01}(t) θ^2)` requires
   `θ ∈ [-π, π]` (as used on lines 397 and 2385); at `θ = 2π` the left-hand side is `1` while the
   right-hand side is `< 1` for every `L > 0` (`counterexample_prop_char_fun_bound_periodicity`).
2. Line 354 states `L = π^2 / (2^(ℓ+2) (ℓ+3))` instead of `L = 1 / (2^(ℓ+2) π^2 (ℓ+3))` proved on
   line 2436 (`charFunDecayConst`, `norm_charFun_le_exp`); on `[-π, π]`, `w = [true, true, true]`,
   `t = 1365` (`N^{01}(1365) = 6`), and `θ = π` give `charFun w 1365 π = 1241 / 24576 >
   exp(-(π^2 / 192) · 6 · π^2)` (`counterexample_prop_char_fun_bound_constant`).
-/

@[expose] public section

namespace Papers.arxiv_2412_15851

open MeasureTheory
open scoped Matrix

/-! ### 1. Characteristic functions `γ^w_t(θ)`, `γ^w_{t, j}(θ)`, `Γ^w_t(θ)`, and `Λ^w_t(θ)` -/

/-- Characteristic function `γ^w_t(θ) = ∑_{k ∈ ℤ} δ^w_t(k) e(k θ)` of `blockDiffDensity w t`. -/
noncomputable def charFun (w : List Bool) (t : ℕ) (θ : ℝ) : ℂ :=
  ∑' k : ℤ, (blockDiffDensity w t k : ℂ) * expI ((k : ℝ) * θ)
theorem charFun_def (w : List Bool) (t : ℕ) (θ : ℝ) :
    charFun w t θ = ∑' k : ℤ, (blockDiffDensity w t k : ℂ) * expI ((k : ℝ) * θ) := rfl

/-- Residue-conditioned characteristic function `γ^w_{t, j}(θ) = ∑_{k ∈ ℤ} δ^w_{t, j}(k) e(k θ)`. -/
noncomputable def condCharFun (w : List Bool) (t j : ℕ) (θ : ℝ) : ℂ :=
  ∑' k : ℤ, (condBlockDiffDensity w t j k : ℂ) * expI ((k : ℝ) * θ)
theorem condCharFun_def (w : List Bool) (t j : ℕ) (θ : ℝ) :
    condCharFun w t j θ = ∑' k : ℤ, (condBlockDiffDensity w t j k : ℂ) * expI ((k : ℝ) * θ) := rfl

/-- State vector `Γ^w_t(θ) = [γ^w_{t, 0}(θ), …, γ^w_{t, 2^(|w|-1)-1}(θ)]^T`. -/
noncomputable def charFunVec (w : List Bool) (t : ℕ) (θ : ℝ) : StateIdx w → ℂ :=
  fun j ↦ condCharFun w t j.1 θ
theorem charFunVec_def (w : List Bool) (t : ℕ) (θ : ℝ) :
    charFunVec w t θ = fun j ↦ condCharFun w t j.1 θ := rfl
@[simp, grind =] theorem charFunVec_apply (w : List Bool) (t : ℕ) (θ : ℝ) (j : StateIdx w) :
    charFunVec w t θ j = condCharFun w t j.1 θ := rfl

/-- Paired block vector `Λ^w_t(θ) = [Γ^w_t(θ); Γ^w_{t+1}(θ)]` on `PairIdx w`. -/
noncomputable def charLambdaVec (w : List Bool) (t : ℕ) (θ : ℝ) : PairIdx w → ℂ :=
  Sum.elim (charFunVec w t θ) (charFunVec w (t + 1) θ)
theorem charLambdaVec_def (w : List Bool) (t : ℕ) (θ : ℝ) :
    charLambdaVec w t θ = Sum.elim (charFunVec w t θ) (charFunVec w (t + 1) θ) := rfl

private lemma norm_ofReal_mul_expI_of_nonneg {x : ℝ} (hx : 0 ≤ x) (φ : ℝ) :
    ‖(x : ℂ) * expI φ‖ = x := by
  rw [norm_mul, norm_expI, mul_one, Complex.norm_real, Real.norm_of_nonneg hx]
private lemma summable_ofReal_mul_expI {p : ℤ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp : Summable p)
    (θ : ℝ) : Summable (fun k : ℤ ↦ (p k : ℂ) * expI ((k : ℝ) * θ)) :=
  (hp.congr fun k ↦ (norm_ofReal_mul_expI_of_nonneg (hp0 k) _).symm).of_norm
private lemma continuous_expI_linear (c : ℝ) : Continuous (fun θ : ℝ ↦ expI (c * θ)) := by
  simp_rw [expI_def]; fun_prop
private lemma continuous_tsum_ofReal_mul_expI {p : ℤ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp : Summable p) :
    Continuous (fun θ : ℝ ↦ ∑' k : ℤ, (p k : ℂ) * expI ((k : ℝ) * θ)) :=
  continuous_tsum (fun k ↦ continuous_const.mul (continuous_expI_linear (k : ℝ))) hp
    fun k _ ↦ (norm_ofReal_mul_expI_of_nonneg (hp0 k) _).le
private lemma tsum_ofReal_mul_expI_zero {p : ℤ → ℝ} (hp : HasSum p 1) :
    (∑' k : ℤ, (p k : ℂ) * expI ((k : ℝ) * 0)) = 1 := by
  simp only [mul_zero, expI_zero, mul_one]
  exact ((Complex.ofRealCLM.hasSum hp).congr_fun fun _ ↦ rfl).tsum_eq.trans Complex.ofReal_one
private lemma tsum_ofReal_mul_expI_add_two_pi (p : ℤ → ℝ) (θ : ℝ) :
    (∑' k : ℤ, (p k : ℂ) * expI ((k : ℝ) * (θ + 2 * Real.pi))) =
      ∑' k : ℤ, (p k : ℂ) * expI ((k : ℝ) * θ) :=
  tsum_congr fun k ↦ by rw [mul_add, expI_add, expI_int_mul_two_pi, mul_one]
private lemma norm_tsum_ofReal_mul_expI_le_one {p : ℤ → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hp : HasSum p 1) (θ : ℝ) : ‖∑' k : ℤ, (p k : ℂ) * expI ((k : ℝ) * θ)‖ ≤ 1 := by
  refine (norm_tsum_le_tsum_norm (summable_ofReal_mul_expI hp0 hp.summable θ).norm).trans ?_
  simp_rw [norm_ofReal_mul_expI_of_nonneg (hp0 _)]; exact hp.tsum_eq.le

/-- Summability of the Fourier series defining `charFun w t θ` when `2 ≤ |w|`. -/
theorem summable_charFun_term {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) (θ : ℝ) :
    Summable (fun k : ℤ ↦ (blockDiffDensity w t k : ℂ) * expI ((k : ℝ) * θ)) :=
  summable_ofReal_mul_expI (blockDiffDensity_nonneg w t) (summable_blockDiffDensity hw t) θ
/-- Summability of the Fourier series defining `condCharFun w t j θ` when `2 ≤ |w|`. -/
theorem summable_condCharFun_term {w : List Bool} (hw : 2 ≤ w.length) (t j : ℕ) (θ : ℝ) :
    Summable (fun k : ℤ ↦ (condBlockDiffDensity w t j k : ℂ) * expI ((k : ℝ) * θ)) :=
  summable_ofReal_mul_expI (condBlockDiffDensity_nonneg w t j)
    (summable_condBlockDiffDensity hw t j) θ
/-- Continuity of `θ ↦ charFun w t θ` when `2 ≤ |w|`. -/
theorem continuous_charFun {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    Continuous (charFun w t) :=
  continuous_tsum_ofReal_mul_expI (blockDiffDensity_nonneg w t) (summable_blockDiffDensity hw t)
/-- Continuity of `θ ↦ condCharFun w t j θ` when `2 ≤ |w|`. -/
theorem continuous_condCharFun {w : List Bool} (hw : 2 ≤ w.length) (t j : ℕ) :
    Continuous (condCharFun w t j) :=
  continuous_tsum_ofReal_mul_expI (condBlockDiffDensity_nonneg w t j)
    (summable_condBlockDiffDensity hw t j)
/-- Normalization `γ^w_t(0) = 1` when `2 ≤ |w|`. -/
theorem charFun_zero_angle {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) : charFun w t 0 = 1 :=
  tsum_ofReal_mul_expI_zero (hasSum_blockDiffDensity hw t)
/-- Normalization `γ^w_{t, j}(0) = 1` when `2 ≤ |w|`. -/
theorem condCharFun_zero_angle {w : List Bool} (hw : 2 ≤ w.length) (t j : ℕ) :
    condCharFun w t j 0 = 1 := tsum_ofReal_mul_expI_zero (hasSum_condBlockDiffDensity hw t j)
/-- `2π`-periodicity of `charFun w t` in `θ`. -/
theorem charFun_add_two_pi (w : List Bool) (t : ℕ) (θ : ℝ) :
    charFun w t (θ + 2 * Real.pi) = charFun w t θ :=
  tsum_ofReal_mul_expI_add_two_pi (blockDiffDensity w t) θ
/-- `2π`-periodicity of `condCharFun w t j` in `θ`. -/
theorem condCharFun_add_two_pi (w : List Bool) (t j : ℕ) (θ : ℝ) :
    condCharFun w t j (θ + 2 * Real.pi) = condCharFun w t j θ :=
  tsum_ofReal_mul_expI_add_two_pi (condBlockDiffDensity w t j) θ
/-- Pointwise unit-disk bound `‖γ^w_t(θ)‖ ≤ 1` when `2 ≤ |w|`. -/
theorem norm_charFun_le_one {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) (θ : ℝ) :
    ‖charFun w t θ‖ ≤ 1 :=
  norm_tsum_ofReal_mul_expI_le_one (blockDiffDensity_nonneg w t) (hasSum_blockDiffDensity hw t) θ
/-- Pointwise unit-disk bound `‖γ^w_{t, j}(θ)‖ ≤ 1` when `2 ≤ |w|`. -/
theorem norm_condCharFun_le_one {w : List Bool} (hw : 2 ≤ w.length) (t j : ℕ) (θ : ℝ) :
    ‖condCharFun w t j θ‖ ≤ 1 :=
  norm_tsum_ofReal_mul_expI_le_one (condBlockDiffDensity_nonneg w t j)
    (hasSum_condBlockDiffDensity hw t j) θ
/-- Supremum-norm bound `‖Γ^w_t(θ)‖_∞ ≤ 1` when `2 ≤ |w|`. -/
theorem vecInfNorm_charFunVec_le_one {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) (θ : ℝ) :
    vecInfNorm (charFunVec w t θ) ≤ 1 :=
  (vecInfNorm_le_iff zero_le_one).mpr fun j ↦ norm_condCharFun_le_one hw t j.1 θ
/-- Periodicity of `condCharFun w t j θ` in the residue index `j` modulo `2 ^ (|w| - 1)`. -/
theorem condCharFun_periodic_j (w : List Bool) (t j : ℕ) (θ : ℝ) :
    condCharFun w t (j + 2 ^ (w.length - 1)) θ = condCharFun w t j θ := by
  simp_rw [condCharFun_def, condBlockDiffDensity_periodic_j]

/-- Averaging `condCharFun w t j θ` over `0 ≤ j < 2 ^ (|w| - 1)` recovers `charFun w t θ`. -/
theorem charFun_eq_sum_condCharFun {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) (θ : ℝ) :
    charFun w t θ = (1 / (2 : ℂ) ^ (w.length - 1)) *
      ∑ j ∈ Finset.range (2 ^ (w.length - 1)), condCharFun w t j θ := by
  refine (((hasSum_sum fun j (_ : j ∈ Finset.range (2 ^ (w.length - 1))) ↦
    (summable_condCharFun_term hw t j θ).hasSum).mul_left _).congr_fun fun k ↦ ?_).tsum_eq
  rw [← Finset.sum_mul, blockDiffDensity_eq_sum_condBlockDiffDensity hw t k]; push_cast; ring

/-- Averaging the components of `charFunVec w t θ` over `StateIdx w` recovers `charFun w t θ`. -/
theorem charFun_eq_sum_charFunVec {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) (θ : ℝ) :
    charFun w t θ = (1 / (2 : ℂ) ^ (w.length - 1)) * ∑ j : StateIdx w, charFunVec w t θ j := by
  rw [charFun_eq_sum_condCharFun hw t θ, ← Fin.sum_univ_eq_sum_range (fun j ↦ condCharFun w t j θ)]
  rfl

/-- Bitwise-complement reflection symmetry `γ^{\overline{w}}_t(θ) = γ^w_t(-θ)` (`2 ≤ |w|`). -/
theorem charFun_bitCompl {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) (θ : ℝ) :
    charFun (List.bitCompl w) t θ = charFun w t (-θ) := by
  rw [charFun_def, charFun_def]; simp_rw [blockDiffDensity_bitCompl hw t]
  rw [← (Equiv.neg ℤ).tsum_eq]; exact tsum_congr fun k ↦ by simp [Equiv.neg_apply, neg_neg, mul_neg]

/-! ### 2. Fourier inversion formula for `blockDiffDensity` -/

private lemma hasDerivAt_expI_linear (c θ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ expI (c * x)) (Complex.I * (c : ℂ) * expI (c * θ)) θ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ ((c * x : ℝ) : ℂ)) (c : ℂ) θ := by
    simpa using ((hasDerivAt_id θ).const_mul c).ofReal_comp
  simpa only [← expI_def, mul_comm (expI (c * θ))] using (h1.const_mul Complex.I).cexp

private lemma integral_expI_int_mul (n : ℤ) :
    (∫ θ in -Real.pi..Real.pi, expI ((n : ℝ) * θ)) =
      if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hn
  · subst hn; simp [intervalIntegral.integral_const, two_mul]
  · set c : ℂ := Complex.I * (n : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun x : ℝ ↦ expI ((n : ℝ) * x) / c) (expI ((n : ℝ) * θ)) θ := fun θ _ ↦ by
      simpa [c, mul_div_cancel_left₀ _ hc] using (hasDerivAt_expI_linear (n : ℝ) θ).div_const c
    have hint : IntervalIntegrable (fun x : ℝ ↦ expI ((n : ℝ) * x)) volume (-Real.pi) Real.pi :=
      (continuous_expI_linear (n : ℝ)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      show (n : ℝ) * Real.pi = (n : ℝ) * -Real.pi + (n : ℝ) * (2 * Real.pi) by ring,
      expI_add, expI_int_mul_two_pi, mul_one, sub_self]

/-- Interval integrability of `θ ↦ charFun w t θ * expI (-(k : ℝ) * θ)` on any `[a, b]`. -/
theorem intervalIntegrable_charFun_mul_expI {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) (k : ℤ)
    (a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ charFun w t θ * expI (-(k : ℝ) * θ)) volume a b :=
  ((continuous_charFun hw t).mul (continuous_expI_linear (-(k : ℝ)))).intervalIntegrable a b

/-- Complex Fourier inversion formula `(2π)⁻¹ ∫_{-π}^π γ^w_t(θ) e(-k θ) dθ = δ^w_t(k)`. -/
theorem charFun_fourier_inversion_complex {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) (k : ℤ) :
    (1 / (2 * Real.pi) : ℂ) * (∫ θ in -Real.pi..Real.pi, charFun w t θ * expI (-(k : ℝ) * θ)) =
      (blockDiffDensity w t k : ℂ) := by
  let F : ℤ → ℝ → ℂ := fun m θ ↦ (blockDiffDensity w t m : ℂ) * expI (((m - k : ℤ) : ℝ) * θ)
  have hF_cont : ∀ m : ℤ, Continuous (F m) := fun m ↦
    continuous_const.mul (continuous_expI_linear ((m - k : ℤ) : ℝ))
  have hpt : ∀ θ : ℝ, HasSum (fun m : ℤ ↦ F m θ) (charFun w t θ * expI (-(k : ℝ) * θ)) := fun θ ↦
    (((summable_charFun_term hw t θ).hasSum).mul_right (expI (-(k : ℝ) * θ))).congr_fun fun m ↦ by
      dsimp [F]; rw [mul_assoc, ← expI_add]; congr 2; push_cast; ring
  have hdom : HasSum (fun m : ℤ ↦ ∫ θ in -Real.pi..Real.pi, F m θ)
      (∫ θ in -Real.pi..Real.pi, charFun w t θ * expI (-(k : ℝ) * θ)) :=
    intervalIntegral.hasSum_integral_of_dominated_convergence (fun m _ ↦ blockDiffDensity w t m)
      (fun m ↦ (hF_cont m).aestronglyMeasurable)
      (fun m ↦ Filter.Eventually.of_forall fun θ _ ↦
        (norm_ofReal_mul_expI_of_nonneg (blockDiffDensity_nonneg w t m) _).le)
      (Filter.Eventually.of_forall fun _ _ ↦ summable_blockDiffDensity hw t)
      intervalIntegrable_const (Filter.Eventually.of_forall fun θ _ ↦ hpt θ)
  have hterm : ∀ m : ℤ, (∫ θ in -Real.pi..Real.pi, F m θ) =
      if m = k then (blockDiffDensity w t k : ℂ) * (2 * Real.pi : ℂ) else 0 := fun m ↦ by
    dsimp [F]; rw [intervalIntegral.integral_const_mul, integral_expI_int_mul (m - k)]
    by_cases hmk : m = k <;> simp [sub_eq_zero, hmk]
  have hint_eq : (∫ θ in -Real.pi..Real.pi, charFun w t θ * expI (-(k : ℝ) * θ)) =
      (blockDiffDensity w t k : ℂ) * (2 * Real.pi : ℂ) :=
    (hdom.congr_fun fun m ↦ (hterm m).symm).unique (hasSum_ite_eq k _)
  have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [hint_eq]; field_simp [hpi_ne]

/-- Real-part Fourier inversion formula `δ^w_t(k) = (2π)⁻¹ Re ∫_{-π}^π γ^w_t(θ) e(-k θ) dθ`. -/
theorem blockDiffDensity_eq_fourier_integral {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) (k : ℤ) :
    blockDiffDensity w t k =
      (1 / (2 * Real.pi)) * (∫ θ in -Real.pi..Real.pi, charFun w t θ * expI (-(k : ℝ) * θ)).re := by
  have hre := congrArg Complex.re (charFun_fourier_inversion_complex hw t k)
  have hcast : (1 / (2 * Real.pi) : ℂ) = (((1 / (2 * Real.pi)) : ℝ) : ℂ) := by push_cast; rfl
  rwa [hcast, Complex.re_ofReal_mul, Complex.ofReal_re, eq_comm] at hre

/-! ### 3. Matrix recurrences for `charFunVec` and equalization at dyadic shifts -/

private lemma tsum_condBlockDiffDensity_shift {w : List Bool} (hw : 2 ≤ w.length) (t j : ℕ)
    (φ : ℤ) (θ : ℝ) :
    Summable (fun k : ℤ ↦ (condBlockDiffDensity w t j (k - φ) : ℂ) * expI ((k : ℝ) * θ)) ∧
      (∑' k : ℤ, (condBlockDiffDensity w t j (k - φ) : ℂ) * expI ((k : ℝ) * θ)) =
        expI ((φ : ℝ) * θ) * condCharFun w t j θ := by
  have hfun : ∀ m : ℤ,
      (condBlockDiffDensity w t j (m + φ - φ) : ℂ) * expI (((m + φ : ℤ) : ℝ) * θ) =
        expI ((φ : ℝ) * θ) * ((condBlockDiffDensity w t j m : ℂ) * expI ((m : ℝ) * θ)) := fun m ↦ by
    rw [add_sub_cancel_right, show ((m + φ : ℤ) : ℝ) * θ = (φ : ℝ) * θ + (m : ℝ) * θ by
      push_cast; ring, expI_add]; ring
  have hs : Summable (fun k : ℤ ↦
      (condBlockDiffDensity w t j (k - φ) : ℂ) * expI ((k : ℝ) * θ)) := by
    rw [← (Equiv.addRight φ).summable_iff]
    exact ((summable_condCharFun_term hw t j θ).mul_left (expI ((φ : ℝ) * θ))).congr fun m ↦
      (hfun m).symm
  refine ⟨hs, ?_⟩
  rw [← (Equiv.addRight φ).tsum_eq]
  simp_rw [show ∀ m : ℤ, Equiv.addRight φ m = m + φ from fun _ ↦ rfl, hfun, tsum_mul_left,
    ← condCharFun_def]

/-- Scalar parity recurrence for `condCharFun w t j θ` (`2 ≤ |w|`). -/
theorem condCharFun_recurrence {w : List Bool} (hw : 2 ≤ w.length) (t j : ℕ) (θ : ℝ) :
    condCharFun w t j θ =
      (1 / 2 : ℂ) * expI ((stepPhi w t j : ℝ) * θ) *
          condCharFun w (t / 2 + (t * j) % 2) (j / 2) θ +
        (1 / 2 : ℂ) * expI ((stepPhi w t (2 ^ (w.length - 1) + j) : ℝ) * θ) *
          condCharFun w (t / 2 + (t * j) % 2) (j / 2 + 2 ^ (w.length - 2)) θ := by
  set t' := t / 2 + (t * j) % 2
  obtain ⟨hs₀, ht₀⟩ := tsum_condBlockDiffDensity_shift hw t' (j / 2) (stepPhi w t j) θ
  obtain ⟨hs₁, ht₁⟩ := tsum_condBlockDiffDensity_shift hw t' (j / 2 + 2 ^ (w.length - 2))
    (stepPhi w t (2 ^ (w.length - 1) + j)) θ
  rw [condCharFun_def]
  have hterm : ∀ k : ℤ, (condBlockDiffDensity w t j k : ℂ) * expI ((k : ℝ) * θ) =
      (1 / 2 : ℂ) * ((condBlockDiffDensity w t' (j / 2) (k - stepPhi w t j) : ℂ) *
        expI ((k : ℝ) * θ)) +
      (1 / 2 : ℂ) * ((condBlockDiffDensity w t' (j / 2 + 2 ^ (w.length - 2))
        (k - stepPhi w t (2 ^ (w.length - 1) + j)) : ℂ) * expI ((k : ℝ) * θ)) := fun k ↦ by
    rw [condBlockDiffDensity_recurrence hw t j k]; push_cast; ring
  simp_rw [hterm]
  rw [(hs₀.mul_left (1 / 2 : ℂ)).tsum_add (hs₁.mul_left (1 / 2 : ℂ)), tsum_mul_left,
    tsum_mul_left, ht₀, ht₁]; ring

/-- Initial condition `Γ^w_0(θ) = 1` for the state vector of characteristic functions. -/
theorem charFunVec_zero (w : List Bool) (θ : ℝ) : charFunVec w 0 θ = 1 := by
  ext j; rw [charFunVec_apply, Pi.one_apply, condCharFun_def]
  have hterm : ∀ k : ℤ, (condBlockDiffDensity w 0 j.1 k : ℂ) * expI ((k : ℝ) * θ) =
      if k = 0 then 1 else 0 := fun k ↦ by
    rw [condBlockDiffDensity_zero]; split_ifs with hk <;> simp [hk]
  simp_rw [hterm, tsum_ite_eq]

/-- Initial condition `γ^w_0(θ) = 1` at shift `t = 0`. -/
theorem charFun_zero (w : List Bool) (hw : 2 ≤ w.length) (θ : ℝ) : charFun w 0 θ = 1 := by
  rw [charFun_eq_sum_charFunVec hw 0 θ, charFunVec_zero]
  simp [Finset.card_univ, Fintype.card_fin]

/-- Even-index matrix recurrence `Γ^w_{2t}(θ) = A_{2t}(θ) Γ^w_t(θ)` (`2 ≤ |w|`). -/
theorem charFunVec_two_mul {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) (θ : ℝ) :
    charFunVec w (2 * t) θ = charMatA w (2 * t) θ *ᵥ charFunVec w t θ := by
  ext j; rw [charFunVec_apply, charMatA_mulVec_apply hw (2 * t) θ (charFunVec w t θ) j,
    charFunVec_apply, charFunVec_apply, condCharFun_recurrence hw (2 * t) j.1 θ]
  have hdiv : (2 * t) / 2 + (2 * t * j.1) % 2 = t := by
    rw [Nat.mul_div_right _ zero_lt_two, mul_assoc, Nat.mul_mod_right, add_zero]
  rw [hdiv, Nat.add_comm (2 ^ (w.length - 1)) j.1]

/-- Odd-index matrix recurrence `Γ^w_{2t+1}(θ) = B_{2t+1}(θ) Γ^w_t(θ) + C_{2t+1}(θ) Γ^w_{t+1}(θ)`
when `2 ≤ |w|`. -/
theorem charFunVec_two_mul_add_one {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) (θ : ℝ) :
    charFunVec w (2 * t + 1) θ =
      charMatB w (2 * t + 1) θ *ᵥ charFunVec w t θ +
        charMatC w (2 * t + 1) θ *ᵥ charFunVec w (t + 1) θ := by
  ext j; rw [Pi.add_apply, charMatB_mulVec_apply, charMatC_mulVec_apply, charFunVec_apply,
    condCharFun_recurrence hw (2 * t + 1) j.1 θ, Nat.add_comm (2 ^ (w.length - 1)) j.1]
  rcases Nat.mod_two_eq_zero_or_one j.1 with hj | hj
  · have hdiv : (2 * t + 1) / 2 + ((2 * t + 1) * j.1) % 2 = t := by rw [Nat.mul_mod, hj]; omega
    simp [hj, hdiv, charMatA_mulVec_apply hw]
  · have hdiv : (2 * t + 1) / 2 + ((2 * t + 1) * j.1) % 2 = t + 1 := by
      rw [Nat.mul_mod, hj]; omega
    simp [hj, hdiv, charMatA_mulVec_apply hw]

/-- `Γ^w_1(θ)` is the unique solution `v` of `(1 - C_1(θ)) *ᵥ v = B_1(θ) *ᵥ 1` (`2 ≤ |w|`). -/
theorem charFunVec_one_eq_unique {w : List Bool} (hw : 2 ≤ w.length) (θ : ℝ)
    (v : StateIdx w → ℂ) :
    (1 - charMatC w 1 θ) *ᵥ v = charMatB w 1 θ *ᵥ 1 ↔ v = charFunVec w 1 θ := by
  have hsol : (1 - charMatC w 1 θ) *ᵥ charFunVec w 1 θ = charMatB w 1 θ *ᵥ 1 := by
    have h1 := charFunVec_two_mul_add_one hw 0 θ
    simp only [mul_zero, zero_add, charFunVec_zero] at h1
    rwa [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add]
  refine ⟨fun hv ↦ ?_, fun hv ↦ hv ▸ hsol⟩
  let u := (isUnit_one_sub_charMatC_one hw θ).unit
  have heq : (u : Matrix (StateIdx w) (StateIdx w) ℂ) *ᵥ v =
      (u : Matrix (StateIdx w) (StateIdx w) ℂ) *ᵥ charFunVec w 1 θ := hv.trans hsol.symm
  have hinv := congrArg ((↑u⁻¹ : Matrix (StateIdx w) (StateIdx w) ℂ) *ᵥ ·) heq
  simpa [Matrix.mulVec_mulVec, u.inv_val] using hinv

/-- Paired block recurrence `Λ^w_s(θ) = D_s(θ) Λ^w_{⌊s/2⌋}(θ)` (`2 ≤ |w|`). -/
theorem charLambdaVec_eq_charBlockD_mulVec {w : List Bool} (hw : 2 ≤ w.length) (s : ℕ) (θ : ℝ) :
    charLambdaVec w s θ = charBlockD w s θ *ᵥ charLambdaVec w (s / 2) θ := by
  set m := s / 2
  rcases Nat.mod_two_eq_zero_or_one s with hs | hs
  · rw [show s = 2 * m by omega]; ext i; cases i with
    | inl j =>
      rw [charLambdaVec_def, Sum.elim_inl, charBlockD_two_mul, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type]
      simpa [charLambdaVec_def, Matrix.mulVec, dotProduct] using
        congrFun (charFunVec_two_mul hw m θ) j
    | inr j =>
      rw [charLambdaVec_def, Sum.elim_inr, charBlockD_two_mul, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type]
      simpa [charLambdaVec_def, Matrix.mulVec, dotProduct] using
        congrFun (charFunVec_two_mul_add_one hw m θ) j
  · rw [show s = 2 * m + 1 by omega]; ext i; cases i with
    | inl j =>
      rw [charLambdaVec_def, Sum.elim_inl, charBlockD_two_mul_add_one, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type]
      simpa [charLambdaVec_def, Matrix.mulVec, dotProduct] using
        congrFun (charFunVec_two_mul_add_one hw m θ) j
    | inr j =>
      rw [charLambdaVec_def, Sum.elim_inr, show 2 * m + 1 + 1 = 2 * (m + 1) by ring,
        charBlockD_two_mul_add_one, show 2 * m + 2 = 2 * (m + 1) by ring, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type]
      simpa [charLambdaVec_def, Matrix.mulVec, dotProduct] using
        congrFun (charFunVec_two_mul hw (m + 1) θ) j

private lemma map_ofReal_mul {m : Type*} [Fintype m] (M N : Matrix m m ℝ) :
    M.map Complex.ofReal * N.map Complex.ofReal = (M * N).map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma charFunVec_two_pow_add_mul {w : List Bool} (hw : 2 ≤ w.length) (t r : ℕ) (θ : ℝ) :
    charFunVec w (2 ^ (w.length - 1 + r) * t) θ =
      ((realMatA w ^ r).map Complex.ofReal) *ᵥ charFunVec w (2 ^ (w.length - 1) * t) θ := by
  induction r with
  | zero =>
    have h1 : (1 : Matrix (StateIdx w) (StateIdx w) ℝ).map Complex.ofReal = 1 := by
      ext i j; simp [Matrix.one_apply, apply_ite Complex.ofReal]
    simp [h1]
  | succ r ih =>
    have hmul : 2 ^ (w.length - 1 + (r + 1)) * t = 2 * (2 ^ (w.length - 1 + r) * t) := by
      rw [show w.length - 1 + (r + 1) = (w.length - 1 + r) + 1 by omega, pow_succ']; ring
    have hdvd : 2 ^ w.length ∣ 2 * (2 ^ (w.length - 1 + r) * t) := by
      rw [← hmul]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) t
    rw [hmul, charFunVec_two_mul hw, charMatA_of_dvd hdvd θ, ih, Matrix.mulVec_mulVec,
      map_ofReal_mul, ← pow_succ']

/-- For `2 * |w| - 2 ≤ k` (`2 ≤ |w|`), every component of `charFunVec w (2^k * t) θ` equals
`charFun w (2^k * t) θ`. -/
theorem charFunVec_two_pow_mul {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) {k : ℕ}
    (hk : 2 * w.length - 2 ≤ k) (θ : ℝ) (j : StateIdx w) :
    charFunVec w (2 ^ k * t) θ j = charFun w (2 ^ k * t) θ := by
  set m := w.length - 1; set h := k - m
  have hkm : k = m + h := by omega
  have hhm : m ≤ h := by omega
  have hconst : ∀ i₁ i₂ : StateIdx w,
      charFunVec w (2 ^ k * t) θ i₁ = charFunVec w (2 ^ k * t) θ i₂ := fun i₁ i₂ ↦ by
    rw [hkm, charFunVec_two_pow_add_mul hw t h θ, Matrix.mulVec, Matrix.mulVec, dotProduct,
      dotProduct]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [realMatA_pow_apply hw hhm]
  rw [charFun_eq_sum_charFunVec hw (2 ^ k * t) θ, Finset.sum_congr rfl fun i _ ↦ hconst i j,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; field_simp [pow_ne_zero (w.length - 1) (two_ne_zero : (2 : ℂ) ≠ 0)]

/-- For `2 * |w| - 2 ≤ k` and `j < 2 ^ (|w| - 1)` (`2 ≤ |w|`),
`condCharFun w (2^k * t) j θ = charFun w (2^k * t) θ`. -/
theorem condCharFun_two_pow_mul {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) {k : ℕ}
    (hk : 2 * w.length - 2 ≤ k) {j : ℕ} (hj : j < 2 ^ (w.length - 1)) (θ : ℝ) :
    condCharFun w (2 ^ k * t) j θ = charFun w (2 ^ k * t) θ :=
  charFunVec_two_pow_mul hw t hk θ ⟨j, hj⟩

/-! ### 4. Termwise differentiation and moment-generating identities at `θ = 0` -/

private lemma norm_deriv_term {p : ℤ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (k : ℤ) (θ : ℝ) :
    ‖(p k : ℂ) * (Complex.I * (k : ℂ) * expI ((k : ℝ) * θ))‖ = |(k : ℝ)| ^ 1 * p k := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp0 k), Complex.norm_I,
    one_mul, norm_expI, mul_one, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs,
    pow_one, mul_comm]

private lemma hasDerivAt_tsum_ofReal_mul_expI {p : ℤ → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hp : Summable p) (hp1 : Summable (fun k : ℤ ↦ |(k : ℝ)| ^ 1 * p k)) (θ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∑' k : ℤ, (p k : ℂ) * expI ((k : ℝ) * x))
      (∑' k : ℤ, (p k : ℂ) * (Complex.I * (k : ℂ) * expI ((k : ℝ) * θ))) θ :=
  hasDerivAt_tsum hp1
    (fun k x ↦ by simpa using (hasDerivAt_expI_linear (k : ℝ) x).const_mul (p k : ℂ))
    (fun k x ↦ (norm_deriv_term hp0 k x).le) (summable_ofReal_mul_expI hp0 hp 0) θ

private lemma deriv_deriv_tsum_ofReal_mul_expI_zero {p : ℤ → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hp : Summable p) (hp1 : Summable (fun k : ℤ ↦ |(k : ℝ)| ^ 1 * p k))
    (hp2 : Summable (fun k : ℤ ↦ |(k : ℝ)| ^ 2 * p k))
    (hp2_signed : Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * p k)) :
    deriv (deriv (fun x : ℝ ↦ ∑' k : ℤ, (p k : ℂ) * expI ((k : ℝ) * x))) 0 =
      -((∑' k : ℤ, (k : ℝ) ^ 2 * p k : ℝ) : ℂ) := by
  let F : ℝ → ℂ := fun x ↦ ∑' k : ℤ, (p k : ℂ) * expI ((k : ℝ) * x)
  let G : ℝ → ℂ := fun x ↦ ∑' k : ℤ, (p k : ℂ) * (Complex.I * (k : ℂ) * expI ((k : ℝ) * x))
  have hFG : deriv F = G := funext fun x ↦ (hasDerivAt_tsum_ofReal_mul_expI hp0 hp hp1 x).deriv
  let g' : ℤ → ℝ → ℂ := fun k x ↦
    ((p k : ℂ) * (Complex.I * (k : ℂ))) * (Complex.I * (k : ℂ) * expI ((k : ℝ) * x))
  have hg_sum0 : Summable (fun k : ℤ ↦
      (p k : ℂ) * (Complex.I * (k : ℂ) * expI ((k : ℝ) * 0))) :=
    (hp1.congr fun k ↦ (norm_deriv_term hp0 k 0).symm).of_norm
  have hG_deriv : HasDerivAt G (∑' k : ℤ, g' k 0) 0 := by
    refine hasDerivAt_tsum hp2 (fun k x ↦ by
      simpa [g', mul_assoc] using
        (hasDerivAt_expI_linear (k : ℝ) x).const_mul ((p k : ℂ) * (Complex.I * (k : ℂ))))
      (fun k x ↦ ?_) hg_sum0 0
    simp only [g', norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp0 k), Complex.norm_I,
      norm_expI, ← Complex.ofReal_intCast, Real.norm_eq_abs]; exact le_of_eq (by ring)
  rw [show deriv (deriv F) 0 = deriv G 0 by rw [hFG], hG_deriv.deriv]
  have hterm0 : ∀ k : ℤ, g' k 0 = -(((k : ℝ) ^ 2 * p k : ℝ) : ℂ) := fun k ↦ by
    dsimp [g']; simp only [mul_zero, expI_zero, mul_one, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_intCast]
    calc (p k : ℂ) * (Complex.I * (k : ℂ)) * (Complex.I * (k : ℂ))
        = (Complex.I * Complex.I) * ((k : ℂ) ^ 2 * (p k : ℂ)) := by ring
      _ = -((k : ℂ) ^ 2 * (p k : ℂ)) := by rw [Complex.I_mul_I]; ring
  simp_rw [hterm0, tsum_neg]; congr 1
  exact ((Complex.ofRealCLM.hasSum hp2_signed.hasSum).congr_fun fun _ ↦ rfl).tsum_eq

/-- Term-by-term derivative of `condCharFun w t j` at any `θ : ℝ` (`2 ≤ |w|`). -/
theorem hasDerivAt_condCharFun {w : List Bool} (hw : 2 ≤ w.length) (t j : ℕ) (θ : ℝ) :
    HasDerivAt (condCharFun w t j)
      (∑' k : ℤ, (condBlockDiffDensity w t j k : ℂ) * (Complex.I * (k : ℂ) * expI ((k : ℝ) * θ)))
      θ :=
  hasDerivAt_tsum_ofReal_mul_expI (condBlockDiffDensity_nonneg w t j)
    (summable_condBlockDiffDensity hw t j) (summable_abs_pow_mul_condBlockDiffDensity hw t j 1) θ

/-- First derivative at `θ = 0`: `(γ^w_{t, j})'(0) = i ∑_{k ∈ ℤ} k δ^w_{t, j}(k)` (`2 ≤ |w|`). -/
theorem deriv_condCharFun_zero {w : List Bool} (hw : 2 ≤ w.length) (t j : ℕ) :
    deriv (condCharFun w t j) 0 =
      Complex.I * ((∑' k : ℤ, (k : ℝ) * condBlockDiffDensity w t j k : ℝ) : ℂ) := by
  rw [(hasDerivAt_condCharFun hw t j 0).deriv]
  have hterm : ∀ k : ℤ,
      (condBlockDiffDensity w t j k : ℂ) * (Complex.I * (k : ℂ) * expI ((k : ℝ) * 0)) =
        Complex.I * (((k : ℝ) * condBlockDiffDensity w t j k : ℝ) : ℂ) := fun k ↦ by
    simp only [mul_zero, expI_zero, mul_one, Complex.ofReal_mul, Complex.ofReal_intCast]; ring
  simp_rw [hterm, tsum_mul_left]; congr 1
  have hs : Summable (fun k : ℤ ↦ (k : ℝ) * condBlockDiffDensity w t j k) := by
    simpa only [pow_one] using summable_pow_mul_condBlockDiffDensity hw t j 1
  exact ((Complex.ofRealCLM.hasSum hs.hasSum).congr_fun fun _ ↦ rfl).tsum_eq

/-- Second derivative at `θ = 0`: `(γ^w_{t, j})''(0) = -∑_{k ∈ ℤ} k^2 δ^w_{t, j}(k)` (`2 ≤ |w|`). -/
theorem deriv_deriv_condCharFun_zero {w : List Bool} (hw : 2 ≤ w.length) (t j : ℕ) :
    deriv (deriv (condCharFun w t j)) 0 =
      -((∑' k : ℤ, (k : ℝ) ^ 2 * condBlockDiffDensity w t j k : ℝ) : ℂ) :=
  deriv_deriv_tsum_ofReal_mul_expI_zero (condBlockDiffDensity_nonneg w t j)
    (summable_condBlockDiffDensity hw t j) (summable_abs_pow_mul_condBlockDiffDensity hw t j 1)
    (summable_abs_pow_mul_condBlockDiffDensity hw t j 2)
    (summable_pow_mul_condBlockDiffDensity hw t j 2)

/-- Second derivative at `θ = 0`: `(γ^w_t)''(0) = -∑_{k ∈ ℤ} k^2 δ^w_t(k)` (`2 ≤ |w|`). -/
theorem deriv_deriv_charFun_zero {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    deriv (deriv (charFun w t)) 0 =
      -((∑' k : ℤ, (k : ℝ) ^ 2 * blockDiffDensity w t k : ℝ) : ℂ) :=
  deriv_deriv_tsum_ofReal_mul_expI_zero (blockDiffDensity_nonneg w t)
    (summable_blockDiffDensity hw t) (summable_abs_pow_mul_blockDiffDensity hw t 1)
    (summable_abs_pow_mul_blockDiffDensity hw t 2) (summable_pow_mul_blockDiffDensity hw t 2)

/-! ### 5. Exponential decay on `[-π, π]` and Proposition C counterexamples -/

/-- Explicit exponential-decay constant `L = 1 / (2^(|w|+2) π^2 (|w|+3))` for `charFun w t`. -/
noncomputable def charFunDecayConst (w : List Bool) : ℝ :=
  1 / ((2 : ℝ) ^ (w.length + 2) * Real.pi ^ 2 * (w.length + 3 : ℝ))
theorem charFunDecayConst_def (w : List Bool) :
    charFunDecayConst w = 1 / ((2 : ℝ) ^ (w.length + 2) * Real.pi ^ 2 * (w.length + 3 : ℝ)) := rfl
/-- Strict positivity `0 < charFunDecayConst w` for every binary word `w`. -/
theorem charFunDecayConst_pos (w : List Bool) : 0 < charFunDecayConst w := by
  rw [charFunDecayConst_def]; have := Real.pi_pos; positivity

/-- Block-vector norm contraction `‖Λ^w_t(θ)‖_∞ ≤ (1 - θ^2 / (2^(|w|+2) π^2))^(N^{01}(t)/(|w|+3))`
on `[-π, π]` whenever `2 ≤ |w|` and `|w| + 3 ≤ N^{01}(t)`. -/
theorem vecInfNorm_charLambdaVec_le {w : List Bool} (hw : 2 ≤ w.length) {t : ℕ}
    (ht : w.length + 3 ≤ blockCount [false, true] t) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    vecInfNorm (charLambdaVec w t θ) ≤
      (1 - θ ^ 2 / ((2 : ℝ) ^ (w.length + 2) * Real.pi ^ 2)) ^
        ((blockCount [false, true] t : ℝ) / (w.length + 3 : ℝ)) := by
  obtain ⟨m, htm, hnorm⟩ := exists_charLambdaProd_norm_le hw ht hθ
  have hv0 : vecInfNorm (charLambdaVec w 0 θ) ≤ 1 := by
    refine (vecInfNorm_le_iff zero_le_one).mpr fun i ↦ ?_
    cases i with
    | inl j => exact (norm_le_vecInfNorm _ j).trans (vecInfNorm_charFunVec_le_one hw 0 θ)
    | inr j => exact (norm_le_vecInfNorm _ j).trans (vecInfNorm_charFunVec_le_one hw 1 θ)
  rw [vec_eq_charLambdaProd_mulVec_zero (fun s ↦ charLambdaVec_eq_charBlockD_mulVec hw s θ) htm]
  exact (vecInfNorm_mulVec_le _ _).trans
    ((mul_le_mul_of_nonneg_left hv0 (matInfNorm_nonneg _)).trans (by linarith))

/-- Exponential decay bound `‖γ^w_t(θ)‖ ≤ exp(-charFunDecayConst w · N^{01}(t) · θ^2)` for all
`θ ∈ [-π, π]` whenever `2 ≤ |w|` and `|w| + 3 ≤ N^{01}(t)`. -/
theorem norm_charFun_le_exp {w : List Bool} (hw : 2 ≤ w.length) {t : ℕ}
    (ht : w.length + 3 ≤ blockCount [false, true] t) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    ‖charFun w t θ‖ ≤
      Real.exp (-charFunDecayConst w * (blockCount [false, true] t : ℝ) * θ ^ 2) := by
  have hchar_le : ‖charFun w t θ‖ ≤ vecInfNorm (charLambdaVec w t θ) := by
    rw [charFun_eq_sum_charFunVec hw t θ, norm_mul, norm_div, norm_one, norm_pow,
      Complex.norm_ofNat]
    have hsum : ‖∑ j : StateIdx w, charFunVec w t θ j‖ ≤
        ∑ _j : StateIdx w, vecInfNorm (charLambdaVec w t θ) :=
      (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦
        norm_le_vecInfNorm (charLambdaVec w t θ) (Sum.inl j)
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    have hne : (2 : ℝ) ^ (w.length - 1) ≠ 0 := by positivity
    field_simp [hne]
  set x : ℝ := θ ^ 2 / ((2 : ℝ) ^ (w.length + 2) * Real.pi ^ 2)
  set α : ℝ := (blockCount [false, true] t : ℝ) / (w.length + 3 : ℝ)
  have hx1 : 0 ≤ 1 - x := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hθ2 : θ ^ 2 ≤ Real.pi ^ 2 := by nlinarith [sq_abs θ, abs_nonneg θ, abs_le.mpr hθ]
    have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ (w.length + 2) := by
      exact_mod_cast (Nat.pow_le_pow_right (by omega) (by omega) : 2 ^ 4 ≤ 2 ^ (w.length + 2))
    have hdiv : x ≤ 1 / 16 := by
      dsimp [x]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  calc ‖charFun w t θ‖
      ≤ vecInfNorm (charLambdaVec w t θ) := hchar_le
    _ ≤ (1 - x) ^ α := vecInfNorm_charLambdaVec_le hw ht hθ
    _ ≤ (Real.exp (-x)) ^ α := Real.rpow_le_rpow hx1 (Real.one_sub_le_exp_neg x) (by positivity)
    _ = Real.exp (-x * α) := (Real.exp_mul (-x) α).symm
    _ = Real.exp (-charFunDecayConst w * (blockCount [false, true] t : ℝ) * θ ^ 2) := by
        congr 1; dsimp [x, α]; rw [charFunDecayConst_def]
        have := Real.pi_pos; field_simp

/-- At `θ = 2π`, `2π`-periodicity gives `‖γ^w_t(2π)‖ = 1 > exp(-L N^{01}(t) (2π)^2)` for every
`L > 0`, showing that the interval restriction `θ ∈ [-π, π]` cannot be omitted. -/
theorem counterexample_prop_char_fun_bound_periodicity {w : List Bool} (hw : 2 ≤ w.length) {t : ℕ}
    (ht : w.length + 3 ≤ blockCount [false, true] t) {L : ℝ} (hL : 0 < L) :
    ¬ (‖charFun w t (2 * Real.pi)‖ ≤
      Real.exp (-L * (blockCount [false, true] t : ℝ) * (2 * Real.pi) ^ 2)) := by
  have hval : charFun w t (2 * Real.pi) = 1 := by
    simpa using (charFun_add_two_pi w t 0).trans (charFun_zero_angle hw t)
  rw [hval, norm_one, not_le]
  have hN : (0 : ℝ) < (blockCount [false, true] t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos : (0 : ℝ) < L * (blockCount [false, true] t : ℝ) * (2 * Real.pi) ^ 2 := by
    have := Real.pi_pos; positivity
  exact Real.exp_lt_one_iff.mpr (by linarith)

/-- Exact occurrence count `N^{01}(1365) = 6` for `1365 = [10101010101]_2`. -/
theorem blockCount_zero_one_1365 : blockCount [false, true] 1365 = 6 := by decide

private abbrev ones3 : List Bool := [true, true, true]
private def iSign3 (t n : ℕ) : ℤ := if ((n + t) % 8 == 7) == (n % 8 == 7) then 1 else -1
private lemma coe_iSign3 (t n : ℕ) :
    ((iSign3 t n : ℤ) : ℂ) = expI ((stepPhi ones3 t n : ℝ) * Real.pi) := by
  have hpi1 : expI Real.pi = -1 := by simpa using expI_int_mul_pi 1
  have hpi_neg1 : expI (-Real.pi) = -1 := by simpa using expI_int_mul_pi (-1)
  rw [stepPhi_eq_indicator_sub, show 2 ^ ones3.length = 8 by decide,
    show binWordVal ones3 = 7 by decide]
  unfold iSign3
  by_cases h1 : (n + t) % 8 = 7 <;> by_cases h2 : n % 8 = 7 <;> simp [h1, h2, hpi1, hpi_neg1]

private structure Vec4Int where
  (v0 v1 v2 v3 : ℤ)
  deriving DecidableEq
private noncomputable def vec4ToComplex (d : ℕ) (v : Vec4Int) : StateIdx ones3 → ℂ := fun j ↦
  match j.1 with
  | 0 => (v.v0 : ℂ) / (d : ℂ) | 1 => (v.v1 : ℂ) / (d : ℂ)
  | 2 => (v.v2 : ℂ) / (d : ℂ) | _ => (v.v3 : ℂ) / (d : ℂ)
private def iStepA3 (t : ℕ) (v : Vec4Int) : Vec4Int :=
  ⟨iSign3 t 0 * v.v0 + iSign3 t 4 * v.v2, iSign3 t 1 * v.v0 + iSign3 t 5 * v.v2,
   iSign3 t 2 * v.v1 + iSign3 t 6 * v.v3, iSign3 t 3 * v.v1 + iSign3 t 7 * v.v3⟩
private def iStepBC3 (t : ℕ) (u v : Vec4Int) : Vec4Int :=
  ⟨iSign3 t 0 * u.v0 + iSign3 t 4 * u.v2, iSign3 t 1 * v.v0 + iSign3 t 5 * v.v2,
   iSign3 t 2 * u.v1 + iSign3 t 6 * u.v3, iSign3 t 3 * v.v1 + iSign3 t 7 * v.v3⟩

private lemma vec4ToComplex_iStepA3 (t d : ℕ) (v : Vec4Int) :
    vec4ToComplex (2 * d) (iStepA3 t v) = charMatA ones3 t Real.pi *ᵥ vec4ToComplex d v := by
  funext j; rw [charMatA_mulVec_apply (by decide : 2 ≤ ones3.length)]
  fin_cases j
  all_goals dsimp [vec4ToComplex, iStepA3]
  all_goals simp only [Int.cast_add, Int.cast_mul, coe_iSign3, Nat.cast_mul, Nat.cast_ofNat]
  all_goals ring

private lemma vec4ToComplex_iStepBC3 (t d : ℕ) (u v : Vec4Int) :
    vec4ToComplex (2 * d) (iStepBC3 t u v) =
      charMatB ones3 t Real.pi *ᵥ vec4ToComplex d u +
        charMatC ones3 t Real.pi *ᵥ vec4ToComplex d v := by
  funext j; rw [Pi.add_apply, charMatB_mulVec_apply, charMatC_mulVec_apply]
  fin_cases j
  · simpa [vec4ToComplex, iStepBC3, iStepA3] using congrFun (vec4ToComplex_iStepA3 t d u) 0
  · simpa [vec4ToComplex, iStepBC3, iStepA3] using congrFun (vec4ToComplex_iStepA3 t d v) 1
  · simpa [vec4ToComplex, iStepBC3, iStepA3] using congrFun (vec4ToComplex_iStepA3 t d u) 2
  · simpa [vec4ToComplex, iStepBC3, iStepA3, show (⟨3, by decide⟩ : Fin 4).1 = 3 from rfl] using
      congrFun (vec4ToComplex_iStepA3 t d v) ⟨3, by decide⟩

private def iVecZero3 : Vec4Int := ⟨6, 6, 6, 6⟩
private def iVecOne3 : Vec4Int := ⟨6, 3, 0, 1⟩
private lemma vec4ToComplex_iVecZero3 :
    vec4ToComplex 6 iVecZero3 = charFunVec ones3 0 Real.pi := by
  rw [charFunVec_zero]; funext j; fin_cases j <;> norm_num [vec4ToComplex, iVecZero3]

private lemma vec4ToComplex_iVecOne3 :
    vec4ToComplex 6 iVecOne3 = charFunVec ones3 1 Real.pi := by
  refine (charFunVec_one_eq_unique (by decide : 2 ≤ ones3.length) Real.pi _).mp ?_
  have h1 : (1 : StateIdx ones3 → ℂ) = vec4ToComplex 6 iVecZero3 := by
    rw [vec4ToComplex_iVecZero3, charFunVec_zero]
  have hfix : vec4ToComplex 6 iVecOne3 = vec4ToComplex 12 (iStepBC3 1 iVecZero3 iVecOne3) := by
    rw [show iStepBC3 1 iVecZero3 iVecOne3 = ⟨12, 6, 0, 2⟩ by decide]
    funext j; fin_cases j <;> norm_num [vec4ToComplex, iVecOne3]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add, h1,
    ← vec4ToComplex_iStepBC3 1 6 iVecZero3 iVecOne3]
  exact hfix

private structure State3 where
  (s d : ℕ)
  (u v : Vec4Int)
private def stepState3 (st : State3) (b : Bool) : State3 :=
  if b then ⟨2 * st.s + 1, 2 * st.d, iStepBC3 (2 * st.s + 1) st.u st.v,
    iStepA3 (2 * st.s + 2) st.v⟩
  else ⟨2 * st.s, 2 * st.d, iStepA3 (2 * st.s) st.u, iStepBC3 (2 * st.s + 1) st.u st.v⟩

private lemma stepState3_inv (bs : List Bool) (st : State3)
    (hu : vec4ToComplex st.d st.u = charFunVec ones3 st.s Real.pi)
    (hv : vec4ToComplex st.d st.v = charFunVec ones3 (st.s + 1) Real.pi) :
    let res := bs.foldl stepState3 st
    vec4ToComplex res.d res.u = charFunVec ones3 res.s Real.pi ∧
      vec4ToComplex res.d res.v = charFunVec ones3 (res.s + 1) Real.pi := by
  induction bs generalizing st with
  | nil => exact ⟨hu, hv⟩
  | cons b bs ih =>
    have hw3 : 2 ≤ ones3.length := by decide
    cases b
    · refine ih (stepState3 st false) ?_ ?_ <;> dsimp [stepState3]
      · rw [vec4ToComplex_iStepA3, hu, ← charFunVec_two_mul hw3 st.s Real.pi]
      · rw [vec4ToComplex_iStepBC3, hu, hv, ← charFunVec_two_mul_add_one hw3 st.s Real.pi]
    · refine ih (stepState3 st true) ?_ ?_ <;> dsimp [stepState3]
      · rw [vec4ToComplex_iStepBC3, hu, hv, ← charFunVec_two_mul_add_one hw3 st.s Real.pi]
      · rw [vec4ToComplex_iStepA3, hv, show 2 * st.s + 2 = 2 * (st.s + 1) by ring,
          ← charFunVec_two_mul hw3 (st.s + 1) Real.pi]

/-- Exact evaluation `γ^{111}_{1365}(π) = 1241 / 24576`. -/
theorem charFun_ones3_1365_pi :
    charFun [true, true, true] 1365 Real.pi = (1241 / 24576 : ℂ) := by
  let st0 : State3 := ⟨0, 6, iVecZero3, iVecOne3⟩
  let res : State3 := (canonicalBin 1365).foldl stepState3 st0
  have hinv := stepState3_inv (canonicalBin 1365) st0 vec4ToComplex_iVecZero3
    vec4ToComplex_iVecOne3
  have hs : res.s = 1365 := by decide
  have hd : res.d = 12288 := by decide
  have hsum_int : res.u.v0 + res.u.v1 + res.u.v2 + res.u.v3 = 2482 := by decide
  change charFun ones3 1365 Real.pi = (1241 / 24576 : ℂ)
  rw [← hs, charFun_eq_sum_charFunVec (by decide : 2 ≤ ones3.length), ← hinv.1]
  have hsum4 : (∑ j : StateIdx ones3, vec4ToComplex res.d res.u j) =
      (((res.u.v0 + res.u.v1 + res.u.v2 + res.u.v3 : ℤ) : ℂ) / (res.d : ℂ)) := by
    change (∑ j : Fin 4, vec4ToComplex res.d res.u j) = _
    rw [Fin.sum_univ_four]; dsimp [vec4ToComplex]; push_cast; ring
  rw [hsum4, hsum_int, hd]; norm_num [ones3]

/-- On `[-π, π]`, `w = [true, true, true]`, `t = 1365`, and `θ = π` satisfy
`|w| + 3 ≤ N^{01}(1365)` while refuting the constant `L = π^2 / (2^(|w|+2) (|w|+3))`. -/
theorem counterexample_prop_char_fun_bound_constant :
    ([true, true, true] : List Bool).length + 3 ≤ blockCount [false, true] 1365 ∧
      Real.pi ∈ Set.Icc (-Real.pi) Real.pi ∧
      ¬ (‖charFun [true, true, true] 1365 Real.pi‖ ≤
        Real.exp (-(Real.pi ^ 2 /
          ((2 : ℝ) ^ (([true, true, true] : List Bool).length + 2) *
            (([true, true, true] : List Bool).length + 3 : ℝ))) *
          (blockCount [false, true] 1365 : ℝ) * Real.pi ^ 2)) := by
  refine ⟨by rw [blockCount_zero_one_1365]; decide, ⟨by linarith [Real.pi_pos], le_rfl⟩, ?_⟩
  rw [charFun_ones3_1365_pi, blockCount_zero_one_1365, not_le,
    show ‖(1241 / 24576 : ℂ)‖ = (1241 / 24576 : ℝ) by norm_num]
  have hexp_arg : -(Real.pi ^ 2 /
      ((2 : ℝ) ^ (([true, true, true] : List Bool).length + 2) *
        (([true, true, true] : List Bool).length + 3 : ℝ))) * (6 : ℕ) * Real.pi ^ 2 =
      -(Real.pi ^ 4 / 32) := by simp only [List.length_cons, List.length_nil]; norm_num; ring
  rw [hexp_arg]
  have hpi4 : 3 < Real.pi ^ 4 / 32 := by
    have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hsq : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
    nlinarith
  have hl : Real.exp (-(Real.pi ^ 4 / 32)) < Real.exp (-3) := Real.exp_lt_exp.mpr (by linarith)
  have hexp3_ge : (5557 / 280 : ℝ) ≤ Real.exp 3 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 8
    have hval : (∑ i ∈ Finset.range 8, (3 : ℝ) ^ i / (i.factorial : ℝ)) = 5557 / 280 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hexp_neg3_le : Real.exp (-3) ≤ 280 / 5557 := by
    rw [Real.exp_neg, show (280 / 5557 : ℝ) = (5557 / 280 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) hexp3_ge
  linarith

end Papers.arxiv_2412_15851
