module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sebastian Allmeier and Nicolas Gast,
"Accuracy of the Graphon Mean Field Approximation for Interacting Particle Systems",
arXiv:2405.08623 (v1), https://arxiv.org/abs/2405.08623v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2405_08623/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.TaylorIntegral

/-!
# Taylor Expansion with Oscillation-Integral Remainder for Real Banach Spaces

Formalization of the `C^n` Taylor formula with oscillation-integral remainder on real Banach
spaces and the first-order Taylor remainder calculus used in the generator expansion and
mean-field accuracy estimates of Allmeier and Gast (`arXiv:2405.08623v1`).

For `n ≥ 1` and `f : E → F` of class `C^n` along `[x₀, x₀ + l]` with complete codomain `F`,
subtracting `D^n f(x₀)(l, …, l)` inside the `(n - 1)`-st integral remainder yields
`f (x₀ + l) = ∑ k ∈ range (n + 1), (k!)⁻¹ • D^k f(x₀)(l^k) + taylorOscillationRemainder n f x₀ l`
without requiring `(n + 1)`-fold differentiability. At `n = 1`, this specializes to
`taylorFirstOrderRemainder f x₀ l`, admitting a `C²` second-derivative integral representation,
Lipschitz-derivative and bounded-Hessian norm bounds, continuous linear map commutation, and an
explicit cubic benchmark evaluation.

## Main declarations

* `taylorOscillationRemainder`, `taylorOscillationRemainder_def`,
  `taylorOscillationRemainder_zero_right`, `taylorOscillationRemainder_const`,
  `taylorOscillationRemainder_const_smul`, `taylorOscillationRemainder_neg`,
  `taylorOscillationRemainder_add`, `taylorOscillationRemainder_sub`.
* `taylorFirstOrderRemainder`, `taylorFirstOrderRemainder_def`,
  `taylorOscillationRemainder_one_eq`, `taylorFirstOrderRemainder_zero_right`,
  `taylorFirstOrderRemainder_const`, `taylorFirstOrderRemainder_const_smul`,
  `taylorFirstOrderRemainder_add`, `taylorFirstOrderRemainder_sub`.
* `taylor_with_remainder_of_contDiffAt_segment`, `taylor_with_remainder_for_banach_spaces`,
  `taylor_first_order_of_contDiffAt_segment`, `taylor_first_order_of_contDiffOn`,
  `taylor_first_order_for_banach_spaces`,
  `taylorFirstOrderRemainder_eq_integral_iteratedFDeriv_two`.
* `norm_taylorOscillationRemainder_le`, `norm_taylorOscillationRemainder_le_of_opNorm_le`,
  `norm_taylorFirstOrderRemainder_le_of_lipschitzOnWith`,
  `norm_taylorFirstOrderRemainder_le_of_iteratedFDeriv_two_le`,
  `norm_taylorFirstOrderRemainder_le_of_opNorm_iteratedFDeriv_two_le`,
  `map_taylorOscillationRemainder`, `map_taylorFirstOrderRemainder`,
  `taylorFirstOrderRemainder_pow_three_one_one`.

## Source correspondence

* `arXiv:2405.08623v1`, Appendix A.5:
  - `\label{eq:tayloer_remainder_definition}`: `taylorOscillationRemainder`,
    `taylorFirstOrderRemainder`, `taylorOscillationRemainder_one_eq`.
  - `\label{thrm:taylor_with_remainder_for_banach_spaces}` and
    `\label{eq:taylor_expansion_definition}`: `taylor_with_remainder_of_contDiffAt_segment`,
    `taylor_with_remainder_for_banach_spaces`, `taylor_first_order_of_contDiffAt_segment`,
    `taylor_first_order_of_contDiffOn`, `taylor_first_order_for_banach_spaces`,
    `taylorFirstOrderRemainder_eq_integral_iteratedFDeriv_two`.
* `arXiv:2405.08623v1`, Appendix A.1 and Appendix A.2:
  `norm_taylorFirstOrderRemainder_le_of_lipschitzOnWith` and
  `map_taylorFirstOrderRemainder`.

## Formalization Notes

* Formalization notes on `arXiv:2405.08623v1`:
  - In `\label{thrm:taylor_with_remainder_for_banach_spaces}` and
    `\label{eq:tayloer_remainder_definition}`, the factor `1 / (n - 1)!` requires `1 ≤ n`, made
    explicit as `(hn : 1 ≤ n)`.
  - At `n = 1`, `\label{eq:tayloer_remainder_definition}` has weight `(1 - θ) ^ (1 - 1) = 1`,
    giving `R₁(f, x₀, l) = ∫ θ in 0..1, (Df(x₀ + θ • l) - Df(x₀)) l` (`taylorFirstOrderRemainder`),
    whereas under `C²` regularity integration by parts gives
    `∫ θ in 0..1, (1 - θ) • D²f(x₀ + θ • l)(l, l)`
    (`taylorFirstOrderRemainder_eq_integral_iteratedFDeriv_two`). In Appendix A.1 and Appendix A.2
    (`\label{lemma:nu_derivative}` and `\label{lemma:remainder_bound}`), the displayed `R₁`
    formula writes an extra `(1 - δ)` factor before the first-derivative difference (and `τ - δ`
    for `τ` in one display); using `taylorFirstOrderRemainder` matches
    `\label{eq:tayloer_remainder_definition}` at `n = 1` and yields the sharp `(L / 2) * ‖l‖ ^ 2`
    Lipschitz bound.
-/

public section

open ContinuousLinearMap ContinuousMultilinearMap
open scoped NNReal

namespace Papers.arxiv_2405_08623

/-! ### 1. `C^n` oscillation-integral Taylor remainder and first-order specialization -/

section RemainderAPI

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma iteratedFDeriv_const_smul_real (n : ℕ) (c : ℝ) (f : E → F) :
    iteratedFDeriv ℝ n (fun x ↦ c • f x) = c • iteratedFDeriv ℝ n f := by
  induction n with
  | zero => ext x m; simp
  | succ n ih =>
    ext x m; rw [iteratedFDeriv_succ_apply_left, ih]
    change fderiv ℝ (c • iteratedFDeriv ℝ n f) x (m 0) (Fin.tail m) =
      (c • iteratedFDeriv ℝ (n + 1) f) x m
    rw [fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_apply, Pi.smul_apply, smul_apply,
      iteratedFDeriv_succ_apply_left]

private lemma continuousOn_oscillation_integrand {n : ℕ} {f : E → F} {x₀ l : E}
    (hf : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ n f (x₀ + θ • l)) :
    ContinuousOn (fun θ : ℝ ↦ (1 - θ) ^ (n - 1) •
      (iteratedFDeriv ℝ n f (x₀ + θ • l) (fun _ ↦ l) - iteratedFDeriv ℝ n f x₀ (fun _ ↦ l)))
      (Set.uIcc (0 : ℝ) 1) := by
  rw [Set.uIcc_of_le zero_le_one]; intro θ hθ
  have hcont : ContinuousAt (iteratedFDeriv ℝ n f) (x₀ + θ • l) :=
    ((hf θ hθ).iteratedFDeriv_right (i := n) (m := 0) (by simp)).continuousAt
  exact (((continuousAt_const.sub continuousAt_id).pow (n - 1)).smul
    (((hcont.comp (x := θ) (by fun_prop)).eval_const _).sub continuousAt_const)).continuousWithinAt

/-- Oscillation-integral Taylor remainder of order `n` for `f : E → F` at `x₀` along `l`:
`((n - 1)! : ℝ)⁻¹ • ∫ θ in 0..1, (1 - θ) ^ (n - 1) • (D^n f(x₀ + θ • l)(l^n) - D^n f(x₀)(l^n))`. -/
noncomputable def taylorOscillationRemainder (n : ℕ) (f : E → F) (x₀ l : E) : F :=
  (((n - 1).factorial : ℝ))⁻¹ • ∫ θ in (0 : ℝ)..1, (1 - θ) ^ (n - 1) •
    (iteratedFDeriv ℝ n f (x₀ + θ • l) (fun _ ↦ l) - iteratedFDeriv ℝ n f x₀ (fun _ ↦ l))

/-- Definitional unfolding of `taylorOscillationRemainder`. -/
theorem taylorOscillationRemainder_def (n : ℕ) (f : E → F) (x₀ l : E) :
    taylorOscillationRemainder n f x₀ l =
      (((n - 1).factorial : ℝ))⁻¹ • ∫ θ in (0 : ℝ)..1, (1 - θ) ^ (n - 1) •
        (iteratedFDeriv ℝ n f (x₀ + θ • l) (fun _ ↦ l) - iteratedFDeriv ℝ n f x₀ (fun _ ↦ l)) := by
  rw [taylorOscillationRemainder]

@[simp, grind =]
theorem taylorOscillationRemainder_zero_right (n : ℕ) (f : E → F) (x₀ : E) :
    taylorOscillationRemainder n f x₀ 0 = 0 := by simp [taylorOscillationRemainder_def]

@[simp]
theorem taylorOscillationRemainder_const (n : ℕ) (c : F) (x₀ l : E) :
    taylorOscillationRemainder n (fun _ : E ↦ c) x₀ l = 0 := by
  rcases n with _ | n
  · simp [taylorOscillationRemainder_def]
  · simp [taylorOscillationRemainder_def, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]

/-- Scalar homogeneity of `taylorOscillationRemainder` in `f`. -/
theorem taylorOscillationRemainder_const_smul (n : ℕ) (c : ℝ) (f : E → F) (x₀ l : E) :
    taylorOscillationRemainder n (fun x ↦ c • f x) x₀ l =
      c • taylorOscillationRemainder n f x₀ l := by
  rw [taylorOscillationRemainder_def, taylorOscillationRemainder_def,
    iteratedFDeriv_const_smul_real]
  simp only [Pi.smul_apply, smul_apply, ← smul_sub]; simp_rw [smul_comm (_ ^ (n - 1)) c]
  rw [intervalIntegral.integral_smul, smul_comm (((n - 1).factorial : ℝ))⁻¹ c]

/-- Negation linearity of `taylorOscillationRemainder` in `f`. -/
theorem taylorOscillationRemainder_neg (n : ℕ) (f : E → F) (x₀ l : E) :
    taylorOscillationRemainder n (fun x ↦ -f x) x₀ l = -taylorOscillationRemainder n f x₀ l := by
  simpa using taylorOscillationRemainder_const_smul n (-1) f x₀ l

/-- Additivity of `taylorOscillationRemainder` for `C^n` maps along
`[x₀, x₀ + l]`. -/
theorem taylorOscillationRemainder_add {n : ℕ} {f g : E → F} {x₀ l : E}
    (hf : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ n f (x₀ + θ • l))
    (hg : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ n g (x₀ + θ • l)) :
    taylorOscillationRemainder n (fun x ↦ f x + g x) x₀ l =
      taylorOscillationRemainder n f x₀ l + taylorOscillationRemainder n g x₀ l := by
  have hfx₀ : ContDiffAt ℝ n f x₀ := by simpa using hf 0 ⟨le_rfl, zero_le_one⟩
  have hgx₀ : ContDiffAt ℝ n g x₀ := by simpa using hg 0 ⟨le_rfl, zero_le_one⟩
  rw [taylorOscillationRemainder_def, taylorOscillationRemainder_def,
    taylorOscillationRemainder_def, ← smul_add, ← intervalIntegral.integral_add
      (continuousOn_oscillation_integrand hf).intervalIntegrable
      (continuousOn_oscillation_integrand hg).intervalIntegrable]
  congr 1; refine intervalIntegral.integral_congr ?_
  rw [Set.uIcc_of_le zero_le_one]; intro θ hθ; dsimp only
  change (1 - θ) ^ (n - 1) • (iteratedFDeriv ℝ n (f + g) (x₀ + θ • l) (fun _ ↦ l) -
    iteratedFDeriv ℝ n (f + g) x₀ (fun _ ↦ l)) = _
  rw [iteratedFDeriv_add_apply (hf θ hθ) (hg θ hθ), iteratedFDeriv_add_apply hfx₀ hgx₀,
    add_apply, add_apply, add_sub_add_comm, smul_add]

/-- Subtractivity of `taylorOscillationRemainder` for `C^n` maps along
`[x₀, x₀ + l]`. -/
theorem taylorOscillationRemainder_sub {n : ℕ} {f g : E → F} {x₀ l : E}
    (hf : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ n f (x₀ + θ • l))
    (hg : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ n g (x₀ + θ • l)) :
    taylorOscillationRemainder n (fun x ↦ f x - g x) x₀ l =
      taylorOscillationRemainder n f x₀ l - taylorOscillationRemainder n g x₀ l := by
  simp only [sub_eq_add_neg]
  rw [taylorOscillationRemainder_add hf fun θ hθ ↦ (hg θ hθ).neg, taylorOscillationRemainder_neg]

/-- First-order oscillation-integral Taylor remainder of `f : E → F` at `x₀` along `l`:
`∫ θ in 0..1, (fderiv ℝ f (x₀ + θ • l) - fderiv ℝ f x₀) l`. -/
noncomputable def taylorFirstOrderRemainder (f : E → F) (x₀ l : E) : F :=
  ∫ θ in (0 : ℝ)..1, (fderiv ℝ f (x₀ + θ • l) - fderiv ℝ f x₀) l

/-- Definitional unfolding of `taylorFirstOrderRemainder`. -/
theorem taylorFirstOrderRemainder_def (f : E → F) (x₀ l : E) :
    taylorFirstOrderRemainder f x₀ l =
      ∫ θ in (0 : ℝ)..1, (fderiv ℝ f (x₀ + θ • l) - fderiv ℝ f x₀) l := by
  rw [taylorFirstOrderRemainder]

/-- Agreement between `taylorOscillationRemainder 1` and `taylorFirstOrderRemainder`. -/
theorem taylorOscillationRemainder_one_eq (f : E → F) (x₀ l : E) :
    taylorOscillationRemainder 1 f x₀ l = taylorFirstOrderRemainder f x₀ l := by
  simp [taylorOscillationRemainder_def, taylorFirstOrderRemainder_def]

@[simp, grind =]
theorem taylorFirstOrderRemainder_zero_right (f : E → F) (x₀ : E) :
    taylorFirstOrderRemainder f x₀ 0 = 0 := by
  rw [← taylorOscillationRemainder_one_eq, taylorOscillationRemainder_zero_right]

@[simp]
theorem taylorFirstOrderRemainder_const (c : F) (x₀ l : E) :
    taylorFirstOrderRemainder (fun _ : E ↦ c) x₀ l = 0 := by
  rw [← taylorOscillationRemainder_one_eq, taylorOscillationRemainder_const]

/-- Scalar homogeneity of `taylorFirstOrderRemainder` in `f`. -/
theorem taylorFirstOrderRemainder_const_smul (c : ℝ) (f : E → F) (x₀ l : E) :
    taylorFirstOrderRemainder (fun x ↦ c • f x) x₀ l = c • taylorFirstOrderRemainder f x₀ l := by
  rw [← taylorOscillationRemainder_one_eq, ← taylorOscillationRemainder_one_eq,
    taylorOscillationRemainder_const_smul]

/-- Additivity of `taylorFirstOrderRemainder` for `C¹` maps along
`[x₀, x₀ + l]`. -/
theorem taylorFirstOrderRemainder_add {f g : E → F} {x₀ l : E}
    (hf : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 1 f (x₀ + θ • l))
    (hg : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 1 g (x₀ + θ • l)) :
    taylorFirstOrderRemainder (fun x ↦ f x + g x) x₀ l =
      taylorFirstOrderRemainder f x₀ l + taylorFirstOrderRemainder g x₀ l := by
  simp_rw [← taylorOscillationRemainder_one_eq]; exact taylorOscillationRemainder_add hf hg

/-- Subtractivity of `taylorFirstOrderRemainder` for `C¹` maps along
`[x₀, x₀ + l]`. -/
theorem taylorFirstOrderRemainder_sub {f g : E → F} {x₀ l : E}
    (hf : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 1 f (x₀ + θ • l))
    (hg : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 1 g (x₀ + θ • l)) :
    taylorFirstOrderRemainder (fun x ↦ f x - g x) x₀ l =
      taylorFirstOrderRemainder f x₀ l - taylorFirstOrderRemainder g x₀ l := by
  simp_rw [← taylorOscillationRemainder_one_eq]; exact taylorOscillationRemainder_sub hf hg

end RemainderAPI

/-! ### 2. Taylor expansion with oscillation remainder for Banach spaces -/

section TaylorExpansion

private lemma integral_one_sub_pow_unit (m : ℕ) :
    ∫ θ in (0 : ℝ)..1, (1 - θ) ^ m = ((m + 1 : ℝ))⁻¹ := by
  have hm : (m + 1 : ℝ) ≠ 0 := by positivity
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ -(((m + 1 : ℝ))⁻¹ * (1 - s) ^ (m + 1))) ((1 - θ) ^ m) θ := by
    intro θ _
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) θ := by
      simpa using (hasDerivAt_id θ).const_sub 1
    have hpow : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (m + 1)) (-(↑(m + 1) * (1 - θ) ^ m)) θ := by
      simpa [mul_neg, mul_one] using hsub.fun_pow (m + 1)
    convert (hpow.const_mul ((m + 1 : ℝ))⁻¹).neg using 1; push_cast; field_simp [hm]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun θ : ℝ ↦ (1 - θ) ^ m).intervalIntegrable 0 1)]; simp

private lemma add_smul_mem_of_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {x₀ : E} (hx₀ : x₀ ∈ U) {r : ℝ} (hr : 0 < r)
    (hball : ∀ l ∈ Metric.ball (0 : E) r, x₀ + l ∈ U) {l : E}
    (hl : l ∈ Metric.ball (0 : E) r) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    x₀ + θ • l ∈ U := by
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
  · simpa using hx₀
  · refine hball (θ • l) ?_
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hθ_pos.le]
    have hl_norm : ‖l‖ < r := by simpa using hl
    exact (mul_lt_mul_of_pos_left hl_norm hθ_pos).trans_le
      ((mul_le_mul_of_nonneg_right hθ.2 hr.le).trans_eq (one_mul r))

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Taylor expansion with oscillation remainder along a segment**: if `1 ≤ n` and `f : E → F` is
`C^n` along `x₀ + θ • l` (`θ ∈ [0, 1]`) with complete `F`, then `f (x₀ + l)` equals its degree-`n`
Taylor polynomial at `x₀` plus `taylorOscillationRemainder n f x₀ l`. -/
theorem taylor_with_remainder_of_contDiffAt_segment {n : ℕ} (hn : 1 ≤ n) {f : E → F} {x₀ l : E}
    (hf : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ n f (x₀ + θ • l)) :
    f (x₀ + l) =
      ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ))⁻¹ • iteratedFDeriv ℝ k f x₀ (fun _ ↦ l) +
      taylorOscillationRemainder n f x₀ l := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [map_add_eq_sum_add_integral_iteratedFDeriv (n := m) hf, Finset.sum_range_succ (n := m + 1),
    add_assoc]
  congr 1
  have hcont : ContinuousOn
      (fun θ : ℝ ↦ (1 - θ) ^ m • iteratedFDeriv ℝ (m + 1) f (x₀ + θ • l) (fun _ ↦ l))
      (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]; intro θ hθ
    have hc : ContinuousAt (iteratedFDeriv ℝ (m + 1) f) (x₀ + θ • l) :=
      ((hf θ hθ).iteratedFDeriv_right (i := m + 1) (m := 0) (by simp)).continuousAt
    exact (((continuousAt_const.sub continuousAt_id).pow m).smul
      ((hc.comp (x := θ) (by fun_prop)).eval_const _)).continuousWithinAt
  let v₀ : F := iteratedFDeriv ℝ (m + 1) f x₀ (fun _ ↦ l)
  have hconst_int : IntervalIntegrable (fun θ : ℝ ↦ (1 - θ) ^ m • v₀) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun θ : ℝ ↦ (1 - θ) ^ m • v₀).intervalIntegrable 0 1
  have hconst_val : (m.factorial : ℝ)⁻¹ • ∫ θ in (0 : ℝ)..1, (1 - θ) ^ m • v₀ =
      (((m + 1).factorial : ℝ))⁻¹ • v₀ := by
    rw [intervalIntegral.integral_smul_const, integral_one_sub_pow_unit, smul_smul]
    congr 1; rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]; push_cast; ring
  rw [taylorOscillationRemainder_def]; simp only [Nat.add_sub_cancel, smul_sub]
  rw [intervalIntegral.integral_sub hcont.intervalIntegrable hconst_int, smul_sub, hconst_val,
    add_sub_cancel]

/-- **Taylor expansion with oscillation remainder on an open ball in a Banach space**: given an
open set `U ⊆ E`, `x₀ ∈ U`, `r > 0` with `x₀ + B(0, r) ⊆ U`, `1 ≤ n`, and `f : E → F` of class
`C^n` on `U` into complete `F`, every `l ∈ B(0, r)` satisfies the `n`-th order Taylor formula. -/
theorem taylor_with_remainder_for_banach_spaces {U : Set E} (hU_open : IsOpen U) {x₀ : E}
    (hx₀ : x₀ ∈ U) {r : ℝ} (hr : 0 < r) (hball : ∀ l ∈ Metric.ball (0 : E) r, x₀ + l ∈ U)
    {n : ℕ} (hn : 1 ≤ n) {f : E → F} (hf : ContDiffOn ℝ n f U) {l : E}
    (hl : l ∈ Metric.ball (0 : E) r) :
    f (x₀ + l) =
      ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ))⁻¹ • iteratedFDeriv ℝ k f x₀ (fun _ ↦ l) +
      taylorOscillationRemainder n f x₀ l :=
  taylor_with_remainder_of_contDiffAt_segment hn fun _ hθ ↦
    hf.contDiffAt (hU_open.mem_nhds (add_smul_mem_of_ball hx₀ hr hball hl hθ))

/-- **First-order Taylor expansion along a segment** for `f : E → F` of class `C¹` on
`[x₀, x₀ + l]`. -/
theorem taylor_first_order_of_contDiffAt_segment {f : E → F} {x₀ l : E}
    (hf : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 1 f (x₀ + θ • l)) :
    f (x₀ + l) = f x₀ + fderiv ℝ f x₀ l + taylorFirstOrderRemainder f x₀ l := by
  simpa [Finset.sum_range_succ, taylorOscillationRemainder_one_eq] using
    taylor_with_remainder_of_contDiffAt_segment (le_refl 1) hf

/-- **First-order Taylor expansion on an open set** `U` containing `x₀ + θ • l` (`θ ∈ [0, 1]`). -/
theorem taylor_first_order_of_contDiffOn {U : Set E} (hU_open : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ 1 f U) {x₀ l : E} (hseg : ∀ θ ∈ Set.Icc (0 : ℝ) 1, x₀ + θ • l ∈ U) :
    f (x₀ + l) = f x₀ + fderiv ℝ f x₀ l + taylorFirstOrderRemainder f x₀ l :=
  taylor_first_order_of_contDiffAt_segment fun θ hθ ↦ hf.contDiffAt (hU_open.mem_nhds (hseg θ hθ))

/-- **First-order Taylor expansion on an open ball**: `n = 1` case of
`taylor_with_remainder_for_banach_spaces`. -/
theorem taylor_first_order_for_banach_spaces {U : Set E} (hU_open : IsOpen U) {x₀ : E}
    (hx₀ : x₀ ∈ U) {r : ℝ} (hr : 0 < r) (hball : ∀ l ∈ Metric.ball (0 : E) r, x₀ + l ∈ U)
    {f : E → F} (hf : ContDiffOn ℝ 1 f U) {l : E} (hl : l ∈ Metric.ball (0 : E) r) :
    f (x₀ + l) = f x₀ + fderiv ℝ f x₀ l + taylorFirstOrderRemainder f x₀ l :=
  taylor_first_order_of_contDiffOn hU_open hf fun _ hθ ↦ add_smul_mem_of_ball hx₀ hr hball hl hθ

/-- **Second-derivative integral representation of `taylorFirstOrderRemainder`** for `C²` maps
along `[x₀, x₀ + l]`. -/
theorem taylorFirstOrderRemainder_eq_integral_iteratedFDeriv_two {f : E → F} {x₀ l : E}
    (hf : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x₀ + θ • l)) :
    taylorFirstOrderRemainder f x₀ l =
      ∫ θ in (0 : ℝ)..1, (1 - θ) • iteratedFDeriv ℝ 2 f (x₀ + θ • l) (fun _ ↦ l) := by
  have h1 := taylor_first_order_of_contDiffAt_segment fun θ hθ ↦ (hf θ hθ).of_le one_le_two
  have h2 : f (x₀ + l) = f x₀ + fderiv ℝ f x₀ l +
      ∫ θ in (0 : ℝ)..1, (1 - θ) • iteratedFDeriv ℝ 2 f (x₀ + θ • l) (fun _ ↦ l) := by
    simpa [Finset.sum_range_succ] using map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) hf
  exact add_left_cancel (h1.symm.trans h2)

end TaylorExpansion

/-! ### 3. Remainder norm bounds, continuous linear map commutation, and cubic benchmark -/

section BoundsAndCommutation

private lemma integral_id_unit : ∫ θ in (0 : ℝ)..1, θ = 1 / 2 := by
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) θ θ := fun θ _ ↦ by
    convert (hasDerivAt_pow 2 θ).div_const 2 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun θ : ℝ ↦ θ).intervalIntegrable 0 1)]; norm_num

section NormBoundsNoComplete

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Directional oscillation bound**: if `‖D^n f(x₀ + θ • l)(l^n) - D^n f(x₀)(l^n)‖ ≤ M` on
`[0, 1]`, then `‖taylorOscillationRemainder n f x₀ l‖ ≤ M / n!`. -/
theorem norm_taylorOscillationRemainder_le {n : ℕ} {f : E → F} {x₀ l : E} {M : ℝ}
    (hM : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ n f (x₀ + θ • l) (fun _ ↦ l) -
        iteratedFDeriv ℝ n f x₀ (fun _ ↦ l)‖ ≤ M) :
    ‖taylorOscillationRemainder n f x₀ l‖ ≤ M / (n.factorial : ℝ) := by
  rw [taylorOscillationRemainder_def, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hle : ∀ θ ∈ Set.Ioc (0 : ℝ) 1,
      ‖(1 - θ) ^ (n - 1) • (iteratedFDeriv ℝ n f (x₀ + θ • l) (fun _ ↦ l) -
        iteratedFDeriv ℝ n f x₀ (fun _ ↦ l))‖ ≤ (1 - θ) ^ (n - 1) * M := fun θ hθ ↦ by
    have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg h1θ _)]
    exact mul_le_mul_of_nonneg_left (hM θ ⟨hθ.1.le, hθ.2⟩) (pow_nonneg h1θ _)
  have hint : IntervalIntegrable (fun θ : ℝ ↦ (1 - θ) ^ (n - 1) * M) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun θ : ℝ ↦ (1 - θ) ^ (n - 1) * M).intervalIntegrable 0 1
  have h_int_le := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall hle) hint
  refine (mul_le_mul_of_nonneg_left h_int_le (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
  rw [intervalIntegral.integral_mul_const]
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel, integral_one_sub_pow_unit m]
    rw [Nat.factorial_succ, Nat.cast_mul, div_eq_mul_inv, mul_inv]; push_cast; ring

/-- **Operator-norm oscillation bound**: if `‖D^n f(x₀ + θ • l) - D^n f(x₀)‖ ≤ M` on `[0, 1]`,
then `‖taylorOscillationRemainder n f x₀ l‖ ≤ (M / n!) * ‖l‖ ^ n`. -/
theorem norm_taylorOscillationRemainder_le_of_opNorm_le {n : ℕ} {f : E → F} {x₀ l : E} {M : ℝ}
    (hM : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ n f (x₀ + θ • l) - iteratedFDeriv ℝ n f x₀‖ ≤ M) :
    ‖taylorOscillationRemainder n f x₀ l‖ ≤ M / (n.factorial : ℝ) * ‖l‖ ^ n := by
  have hdir : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ n f (x₀ + θ • l) (fun _ ↦ l) -
        iteratedFDeriv ℝ n f x₀ (fun _ ↦ l)‖ ≤ M * ‖l‖ ^ n := fun θ hθ ↦ by
    let D := iteratedFDeriv ℝ n f (x₀ + θ • l) - iteratedFDeriv ℝ n f x₀
    change ‖D (fun _ ↦ l)‖ ≤ M * ‖l‖ ^ n
    calc ‖D (fun _ ↦ l)‖ ≤ ‖D‖ * ∏ _ : Fin n, ‖l‖ := D.le_opNorm (fun _ ↦ l)
      _ = ‖D‖ * ‖l‖ ^ n := by simp
      _ ≤ M * ‖l‖ ^ n := mul_le_mul_of_nonneg_right (hM θ hθ) (pow_nonneg (norm_nonneg l) n)
  exact (norm_taylorOscillationRemainder_le hdir).trans_eq (mul_div_right_comm M (‖l‖ ^ n) _)

/-- **Quadratic remainder bound under Lipschitz first derivative**: if `fderiv ℝ f` is
`L`-Lipschitz on `s` containing `[x₀, x₀ + l]`, then
`‖taylorFirstOrderRemainder f x₀ l‖ ≤ (L / 2) * ‖l‖ ^ 2`. -/
theorem norm_taylorFirstOrderRemainder_le_of_lipschitzOnWith {f : E → F} {s : Set E} {L : ℝ≥0}
    (hL : LipschitzOnWith L (fderiv ℝ f) s) {x₀ l : E}
    (hseg : ∀ θ ∈ Set.Icc (0 : ℝ) 1, x₀ + θ • l ∈ s) :
    ‖taylorFirstOrderRemainder f x₀ l‖ ≤ (L : ℝ) / 2 * ‖l‖ ^ 2 := by
  rw [taylorFirstOrderRemainder_def]
  have hx₀ : x₀ ∈ s := by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩
  have hle : ∀ θ ∈ Set.Ioc (0 : ℝ) 1,
      ‖(fderiv ℝ f (x₀ + θ • l) - fderiv ℝ f x₀) l‖ ≤ θ * ((L : ℝ) * ‖l‖ ^ 2) := fun θ hθ ↦ by
    have hdist := hL.dist_le_mul (x₀ + θ • l) (hseg θ ⟨hθ.1.le, hθ.2⟩) x₀ hx₀
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hθ.1.le] at hdist
    calc ‖(fderiv ℝ f (x₀ + θ • l) - fderiv ℝ f x₀) l‖
        ≤ ‖fderiv ℝ f (x₀ + θ • l) - fderiv ℝ f x₀‖ * ‖l‖ :=
          (fderiv ℝ f (x₀ + θ • l) - fderiv ℝ f x₀).le_opNorm l
      _ ≤ ((L : ℝ) * (θ * ‖l‖)) * ‖l‖ := mul_le_mul_of_nonneg_right hdist (norm_nonneg l)
      _ = θ * ((L : ℝ) * ‖l‖ ^ 2) := by ring
  have hint : IntervalIntegrable (fun θ : ℝ ↦ θ * ((L : ℝ) * ‖l‖ ^ 2)) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun θ : ℝ ↦ θ * ((L : ℝ) * ‖l‖ ^ 2)).intervalIntegrable 0 1
  calc ‖∫ θ in (0 : ℝ)..1, (fderiv ℝ f (x₀ + θ • l) - fderiv ℝ f x₀) l‖
      ≤ ∫ θ in (0 : ℝ)..1, θ * ((L : ℝ) * ‖l‖ ^ 2) :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Filter.Eventually.of_forall hle)
          hint
    _ = (L : ℝ) / 2 * ‖l‖ ^ 2 := by rw [intervalIntegral.integral_mul_const, integral_id_unit]; ring

end NormBoundsNoComplete

section CompleteSpaceBoundsAndCommutation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Second-derivative directional bound** for `C²` maps: if `‖D²f(x₀ + θ • l)(l, l)‖ ≤ M` on
`[0, 1]`, then `‖taylorFirstOrderRemainder f x₀ l‖ ≤ M / 2`. -/
theorem norm_taylorFirstOrderRemainder_le_of_iteratedFDeriv_two_le {f : E → F} {x₀ l : E}
    (hf : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x₀ + θ • l)) {M : ℝ}
    (hM : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 2 f (x₀ + θ • l) (fun _ ↦ l)‖ ≤ M) :
    ‖taylorFirstOrderRemainder f x₀ l‖ ≤ M / 2 := by
  rw [taylorFirstOrderRemainder_eq_integral_iteratedFDeriv_two hf]
  have hle : ∀ θ ∈ Set.Ioc (0 : ℝ) 1,
      ‖(1 - θ) • iteratedFDeriv ℝ 2 f (x₀ + θ • l) (fun _ ↦ l)‖ ≤ (1 - θ) * M := fun θ hθ ↦ by
    have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
    rw [norm_smul, Real.norm_of_nonneg h1θ]
    exact mul_le_mul_of_nonneg_left (hM θ ⟨hθ.1.le, hθ.2⟩) h1θ
  have hint : IntervalIntegrable (fun θ : ℝ ↦ (1 - θ) * M) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun θ : ℝ ↦ (1 - θ) * M).intervalIntegrable 0 1
  calc ‖∫ θ in (0 : ℝ)..1, (1 - θ) • iteratedFDeriv ℝ 2 f (x₀ + θ • l) (fun _ ↦ l)‖
      ≤ ∫ θ in (0 : ℝ)..1, (1 - θ) * M :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Filter.Eventually.of_forall hle)
          hint
    _ = M / 2 := by
        have h1 : ∫ θ in (0 : ℝ)..1, (1 - θ) = (2 : ℝ)⁻¹ := by
          simpa [one_add_one_eq_two] using integral_one_sub_pow_unit 1
        rw [intervalIntegral.integral_mul_const, h1]; ring

/-- **Second-derivative operator-norm bound** for `C²` maps: if `‖D²f(x₀ + θ • l)‖ ≤ M` on `[0, 1]`,
then `‖taylorFirstOrderRemainder f x₀ l‖ ≤ (M / 2) * ‖l‖ ^ 2`. -/
theorem norm_taylorFirstOrderRemainder_le_of_opNorm_iteratedFDeriv_two_le {f : E → F} {x₀ l : E}
    (hf : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x₀ + θ • l)) {M : ℝ}
    (hM : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 2 f (x₀ + θ • l)‖ ≤ M) :
    ‖taylorFirstOrderRemainder f x₀ l‖ ≤ M / 2 * ‖l‖ ^ 2 := by
  have hdir : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 2 f (x₀ + θ • l) (fun _ ↦ l)‖ ≤ M * ‖l‖ ^ 2 := fun θ hθ ↦ by
    calc ‖iteratedFDeriv ℝ 2 f (x₀ + θ • l) (fun _ ↦ l)‖
        ≤ ‖iteratedFDeriv ℝ 2 f (x₀ + θ • l)‖ * ∏ _ : Fin 2, ‖l‖ :=
          (iteratedFDeriv ℝ 2 f (x₀ + θ • l)).le_opNorm (fun _ ↦ l)
      _ = ‖iteratedFDeriv ℝ 2 f (x₀ + θ • l)‖ * ‖l‖ ^ 2 := by simp
      _ ≤ M * ‖l‖ ^ 2 := mul_le_mul_of_nonneg_right (hM θ hθ) (sq_nonneg ‖l‖)
  exact (norm_taylorFirstOrderRemainder_le_of_iteratedFDeriv_two_le hf hdir).trans_eq
    (mul_div_right_comm M (‖l‖ ^ 2) 2)

/-- **Commutation of continuous linear maps with `taylorOscillationRemainder`**. -/
theorem map_taylorOscillationRemainder {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (L : F →L[ℝ] G) {n : ℕ} {f : E → F} {x₀ l : E}
    (hf : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ n f (x₀ + θ • l)) :
    L (taylorOscillationRemainder n f x₀ l) = taylorOscillationRemainder n (L ∘ f) x₀ l := by
  have hfx₀ : ContDiffAt ℝ n f x₀ := by simpa using hf 0 ⟨le_rfl, zero_le_one⟩
  rw [taylorOscillationRemainder_def, taylorOscillationRemainder_def, map_smul,
    ← L.intervalIntegral_comp_comm (continuousOn_oscillation_integrand hf).intervalIntegrable]
  congr 1; refine intervalIntegral.integral_congr ?_
  rw [Set.uIcc_of_le zero_le_one]; intro θ hθ; dsimp only
  rw [map_smul, map_sub, L.iteratedFDeriv_comp_left (hf θ hθ) le_rfl,
    L.iteratedFDeriv_comp_left hfx₀ le_rfl]; rfl

/-- **Commutation of continuous linear maps with `taylorFirstOrderRemainder`**. -/
theorem map_taylorFirstOrderRemainder {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (L : F →L[ℝ] G) {f : E → F} {x₀ l : E}
    (hf : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 1 f (x₀ + θ • l)) :
    L (taylorFirstOrderRemainder f x₀ l) = taylorFirstOrderRemainder (L ∘ f) x₀ l := by
  rw [← taylorOscillationRemainder_one_eq, ← taylorOscillationRemainder_one_eq]
  exact map_taylorOscillationRemainder L hf

end CompleteSpaceBoundsAndCommutation

/-- **Concrete cubic benchmark**: `taylorFirstOrderRemainder (x ↦ x ^ 3) 1 1 = 4`. -/
theorem taylorFirstOrderRemainder_pow_three_one_one :
    taylorFirstOrderRemainder (fun x : ℝ ↦ x ^ 3) 1 1 = 4 := by
  have hexp := taylor_first_order_of_contDiffAt_segment (f := fun x : ℝ ↦ x ^ 3) (x₀ := 1) (l := 1)
    fun _ _ ↦ (by fun_prop : ContDiff ℝ 1 fun x : ℝ ↦ x ^ 3).contDiffAt
  have hfderiv : fderiv ℝ (fun x : ℝ ↦ x ^ 3) 1 1 = 3 := by
    rw [(hasDerivAt_pow 3 (1 : ℝ)).hasFDerivAt.fderiv]; simp
  rw [hfderiv] at hexp; norm_num at hexp; linarith

end BoundsAndCommutation

end Papers.arxiv_2405_08623
