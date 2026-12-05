module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Chayti, Nikita Doikov, Martin
   Jaggi, "Improving Stochastic Cubic Newton with Momentum", arXiv:2410.19644,
   https://arxiv.org/abs/2410.19644. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.MatrixMoments
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Papers.arxiv_2410_19644.Defs

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Gradient and Hessian Momentum Error Bounds for Stochastic Cubic Newton

Non-asymptotic moment bounds for the Implicit-Transport (IT) gradient momentum estimator, the
Heavy-Ball (HB) Hessian momentum estimator, and mini-batch subsampled estimators from Chayti,
Doikov, and Jaggi, *Improving Stochastic Cubic Newton with Momentum* (`arXiv:2410.19644`), together
with reusable geometric-series, discrete-Jensen, and martingale-moment helpers. All proofs rely
exclusively on standard Lean axioms.

## Main declarations

* Geometric-series & convex-sum helpers: `geom_sum_one_sub_le_inv`, `geom_sum_one_sub_sq_le_inv`,
  `geom_sum_one_sub_rpow_three_halves_le_inv`, `geom_sum_Ico_one_sub_rpow_three_halves_le`,
  `geom_sum_Ico_one_sub_pow_three_le`, `rpow_three_halves_weighted_geom_sum_le`,
  `pow_three_weighted_geom_sum_le`, `sum_geom_rev_le`, `sum_geom_shifted_le`,
  `add_three_rpow_three_halves_le`, `add_four_rpow_three_halves_le`, `add_three_pow_three_le`.
* Martingale, Jensen & subsampling helpers: `integrable_norm_rpow_three_halves_of_memLp`,
  `integral_norm_rpow_three_halves_le_of_memLp`,
  `integral_norm_weighted_martingale_sum_rpow_three_halves_le`,
  `sq_le_norm_sq_smul_one_of_isSymm`, `condExp_sq_le_smul_one_of_condExp_norm_sq_le`,
  `subsampled_grad_rpow_three_halves_le`, `subsampled_hess_cube_le`.
* IT gradient momentum bounds: `it_grad_error_rec`, `it_grad_error_unroll`,
  `integrable_norm_it_grad_error_rpow`, `it_grad_momentum_step_bound`, `it_grad_momentum_bound`.
* HB Hessian momentum bounds: `hb_hess_error_rec`, `hb_hess_error_unroll`,
  `integrable_norm_hb_hess_error_cube`, `hb_hess_momentum_step_bound`, `hb_hess_momentum_bound`,
  `hb_hess_eq_oracle_of_beta_one`, `hb_hess_momentum_bound_beta_one`.

## Source correspondence

From `arXiv:2410.19644`:
* Section 2.1 (`\eqref{subsamplingChoice}`): `subsampled_grad_rpow_three_halves_le`,
  `subsampled_hess_cube_le`.
* Section 3.1 & Appendix C.2: `it_grad_error_rec`, `it_grad_error_unroll`,
  `it_grad_momentum_step_bound`, `it_grad_momentum_bound`.
* Section 3.1 & Appendix C.2: `hb_hess_error_rec`, `hb_hess_error_unroll`,
  `hb_hess_momentum_step_bound`, `hb_hess_momentum_bound`.

## Formalization Notes

See `README.md#formalization-notes`. In particular, the third-moment Hessian momentum bound
uses the predictable quadratic variation and dimension factor `hessDimFactor d = max 3 (2 log d)`
and retains the full convexity factor `9 * 16 = 144` and `9 * (512 / 9) = 512` in `hessEffCubeVar`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_19644

open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### 1. Shared Geometric-Sum and Convex-Inequality Helpers -/

section AlgebraicHelpers

private lemma geom_sum_mul_one_sub (x : ℝ) (t : ℕ) :
    (∑ i ∈ Finset.range t, x ^ i) * (1 - x) = 1 - x ^ t := by
  induction t with
  | zero => simp
  | succ t ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

private lemma sum_range_rev (f : ℕ → ℕ → ℝ) (t : ℕ) :
    ∑ k ∈ Finset.range t, f (t - 1 - k) k = ∑ i ∈ Finset.range t, f i (t - 1 - i) := by
  rw [← Finset.sum_range_reflect (fun k ↦ f (t - 1 - k) k) t]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h : t - 1 - (t - 1 - i) = i := by have := Finset.mem_range.mp hi; omega
  rw [h]

private lemma norm_add_three_le {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  linarith [norm_add_le (a + b) c, norm_add_le a b]

/-- Finite geometric sum bound `∑_{i < t} (1 - α) ^ i ≤ 1 / α` for `α ∈ (0, 1]`. -/
theorem geom_sum_one_sub_le_inv {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (t : ℕ) :
    ∑ i ∈ Finset.range t, (1 - α) ^ i ≤ 1 / α := by
  rw [le_div_iff₀ hα0]
  linarith [geom_sum_mul_one_sub (1 - α) t, pow_nonneg (sub_nonneg.mpr hα1) t]

/-- Squared-ratio geometric sum bound `∑_{i < t} (1 - α) ^ (2 * i) ≤ 1 / α` for `α ∈ (0, 1]`. -/
theorem geom_sum_one_sub_sq_le_inv {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (t : ℕ) :
    ∑ i ∈ Finset.range t, (1 - α) ^ (2 * i) ≤ 1 / α :=
  (Finset.sum_le_sum fun i _ ↦
    pow_le_pow_of_le_one (sub_nonneg.mpr hα1) (by linarith) (by omega)).trans
    (geom_sum_one_sub_le_inv hα0 hα1 t)

private lemma one_sub_rpow_three_halves_le_pow {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (i : ℕ) :
    (1 - α) ^ ((3 : ℝ) * (i : ℝ) / 2) ≤ (1 - α) ^ i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · norm_num
  · rcases eq_or_lt_of_le hα1 with rfl | hα_lt
    · rw [sub_self, Real.zero_rpow (by positivity), zero_pow hi.ne']
    · rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hα_lt) (by linarith) (by linarith)

/-- Geometric sum bound `∑_{i < t} (1 - α) ^ (3 * i / 2) ≤ 1 / α` for `α ∈ (0, 1]`. -/
theorem geom_sum_one_sub_rpow_three_halves_le_inv {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (t : ℕ) :
    ∑ i ∈ Finset.range t, (1 - α) ^ ((3 : ℝ) * (i : ℝ) / 2) ≤ 1 / α :=
  (Finset.sum_le_sum fun i _ ↦ one_sub_rpow_three_halves_le_pow hα0 hα1 i).trans
    (geom_sum_one_sub_le_inv hα0 hα1 t)

/-- Tail geometric sum bound `∑_{1 ≤ t < T} (1 - α) ^ (3 * t / 2) ≤ (1 - α) / α` for
`α ∈ (0, 1]`. -/
theorem geom_sum_Ico_one_sub_rpow_three_halves_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (T : ℕ) :
    ∑ t ∈ Finset.Ico 1 T, (1 - α) ^ ((3 : ℝ) * (t : ℝ) / 2) ≤ (1 - α) / α := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [div_nonneg (sub_nonneg.mpr hα1) hα0.le]
  · calc ∑ t ∈ Finset.Ico 1 T, (1 - α) ^ ((3 : ℝ) * (t : ℝ) / 2)
        ≤ ∑ t ∈ Finset.Ico 1 T, (1 - α) ^ t :=
          Finset.sum_le_sum fun t _ ↦ one_sub_rpow_three_halves_le_pow hα0 hα1 t
      _ = (1 - α) * ∑ j ∈ Finset.range (T - 1), (1 - α) ^ j := by
          rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm 1 j, pow_succ']
      _ ≤ (1 - α) * (1 / α) :=
          mul_le_mul_of_nonneg_left (geom_sum_one_sub_le_inv hα0 hα1 (T - 1)) (sub_nonneg.mpr hα1)
      _ = (1 - α) / α := mul_one_div _ _

/-- Tail geometric sum bound `∑_{1 ≤ t < T} (1 - β) ^ (3 * t) ≤ (1 - β) / β` for `β ∈ (0, 1]`. -/
theorem geom_sum_Ico_one_sub_pow_three_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (T : ℕ) :
    ∑ t ∈ Finset.Ico 1 T, (1 - β) ^ (3 * t) ≤ (1 - β) / β := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [div_nonneg (sub_nonneg.mpr hβ1) hβ0.le]
  · calc ∑ t ∈ Finset.Ico 1 T, (1 - β) ^ (3 * t)
        ≤ ∑ t ∈ Finset.Ico 1 T, (1 - β) ^ t := Finset.sum_le_sum fun t _ ↦
          pow_le_pow_of_le_one (sub_nonneg.mpr hβ1) (by linarith) (by omega)
      _ = (1 - β) * ∑ j ∈ Finset.range (T - 1), (1 - β) ^ j := by
          rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm 1 j, pow_succ']
      _ ≤ (1 - β) * (1 / β) :=
          mul_le_mul_of_nonneg_left (geom_sum_one_sub_le_inv hβ0 hβ1 (T - 1)) (sub_nonneg.mpr hβ1)
      _ = (1 - β) / β := mul_one_div _ _

private lemma rpow_three_halves_weighted_sum_le {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, w i * a i) ^ ((3 : ℝ) / 2) ≤
      (∑ i ∈ s, w i) ^ ((1 : ℝ) / 2) * ∑ i ∈ s, w i * (a i) ^ ((3 : ℝ) / 2) := by
  set W : ℝ := ∑ i ∈ s, w i
  have hW_nn : 0 ≤ W := Finset.sum_nonneg hw
  rcases eq_or_lt_of_le hW_nn with hW0 | hW_pos
  · have hw0 : ∀ i ∈ s, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw).mp hW0.symm
    rw [Finset.sum_eq_zero fun i hi ↦ by rw [hw0 i hi, zero_mul], Real.zero_rpow (by norm_num)]
    exact mul_nonneg (Real.rpow_nonneg hW_nn _)
      (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (Real.rpow_nonneg (ha i hi) _))
  · have hjensen := (convexOn_rpow (by norm_num : (1 : ℝ) ≤ 3 / 2)).map_sum_le
      (fun i hi ↦ div_nonneg (hw i hi) hW_pos.le)
      (by rw [← Finset.sum_div, div_self hW_pos.ne']) (fun i hi ↦ Set.mem_Ici.mpr (ha i hi))
    simp only [smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div] at hjensen
    rw [Real.div_rpow (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (ha i hi)) hW_pos.le,
      div_le_iff₀ (Real.rpow_pos_of_pos hW_pos _)] at hjensen
    refine hjensen.trans_eq ?_
    have hW_pow : W ^ ((3 : ℝ) / 2) / W = W ^ ((1 : ℝ) / 2) := by
      nth_rw 2 [← Real.rpow_one W]; rw [← Real.rpow_sub hW_pos]; norm_num
    rw [div_mul_eq_mul_div, mul_div_assoc, hW_pow, mul_comm]

private lemma pow_three_weighted_sum_le {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, w i * a i) ^ (3 : ℕ) ≤
      (∑ i ∈ s, w i) ^ (2 : ℕ) * ∑ i ∈ s, w i * (a i) ^ (3 : ℕ) := by
  set W : ℝ := ∑ i ∈ s, w i
  have hW_nn : 0 ≤ W := Finset.sum_nonneg hw
  rcases eq_or_lt_of_le hW_nn with hW0 | hW_pos
  · have hw0 : ∀ i ∈ s, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw).mp hW0.symm
    rw [Finset.sum_eq_zero fun i hi ↦ by rw [hw0 i hi, zero_mul], zero_pow (by norm_num)]
    exact mul_nonneg (pow_nonneg hW_nn 2)
      (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (pow_nonneg (ha i hi) 3))
  · have hjensen := (convexOn_pow 3).map_sum_le
      (fun i hi ↦ div_nonneg (hw i hi) hW_pos.le)
      (by rw [← Finset.sum_div, div_self hW_pos.ne']) (fun i hi ↦ Set.mem_Ici.mpr (ha i hi))
    simp only [smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div] at hjensen
    rw [div_pow, div_le_iff₀ (pow_pos hW_pos 3)] at hjensen
    refine hjensen.trans_eq ?_
    have hW_ne : W ≠ 0 := hW_pos.ne'
    field_simp

/-- Weighted geometric Jensen bound for power `3 / 2`:
`(∑_{i < t} (1 - α)^i a_i)^(3 / 2) ≤ (1 / α)^(1 / 2) ∑_{i < t} (1 - α)^i a_i^(3 / 2)`. -/
theorem rpow_three_halves_weighted_geom_sum_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (t : ℕ) :
    (∑ i ∈ Finset.range t, (1 - α) ^ i * a i) ^ ((3 : ℝ) / 2) ≤
      (1 / α) ^ ((1 : ℝ) / 2) * ∑ i ∈ Finset.range t, (1 - α) ^ i * (a i) ^ ((3 : ℝ) / 2) := by
  have hw : ∀ i ∈ Finset.range t, 0 ≤ (1 - α) ^ i :=
    fun i _ ↦ pow_nonneg (sub_nonneg.mpr hα1) i
  refine (rpow_three_halves_weighted_sum_le (Finset.range t) _ a hw fun i _ ↦ ha i).trans ?_
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (Finset.sum_nonneg hw) (geom_sum_one_sub_le_inv hα0 hα1 t) (by norm_num))
    (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (Real.rpow_nonneg (ha i) _))

/-- Weighted geometric Jensen bound for power `3`:
`(∑_{i < t} (1 - β)^i a_i)^3 ≤ (1 / β^2) ∑_{i < t} (1 - β)^i a_i^3`. -/
theorem pow_three_weighted_geom_sum_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (t : ℕ) :
    (∑ i ∈ Finset.range t, (1 - β) ^ i * a i) ^ (3 : ℕ) ≤
      (1 / β ^ (2 : ℕ)) * ∑ i ∈ Finset.range t, (1 - β) ^ i * (a i) ^ (3 : ℕ) := by
  have hw : ∀ i ∈ Finset.range t, 0 ≤ (1 - β) ^ i :=
    fun i _ ↦ pow_nonneg (sub_nonneg.mpr hβ1) i
  refine (pow_three_weighted_sum_le (Finset.range t) _ a hw fun i _ ↦ ha i).trans ?_
  have hsq : (∑ i ∈ Finset.range t, (1 - β) ^ i) ^ (2 : ℕ) ≤ 1 / β ^ (2 : ℕ) := by
    simpa only [one_div_pow] using
      pow_le_pow_left₀ (Finset.sum_nonneg hw) (geom_sum_one_sub_le_inv hβ0 hβ1 t) 2
  exact mul_le_mul_of_nonneg_right hsq
    (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (pow_nonneg (ha i) 3))

/-- Double geometric-convolution sum bound in forward index form:
`∑_{t < T} ∑_{k < t} (1 - α)^(t - 1 - k) b_k ≤ (1 / α) ∑_{k < T} b_k`. -/
theorem sum_geom_rev_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {b : ℕ → ℝ} (hb : ∀ s, 0 ≤ b s)
    (T : ℕ) :
    ∑ t ∈ Finset.range T, ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * b k ≤
      (1 / α) * ∑ s ∈ Finset.range T, b s := by
  have hswap : ∑ t ∈ Finset.range T, ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * b k =
      ∑ k ∈ Finset.range T, ∑ t ∈ Finset.Ico (k + 1) T, (1 - α) ^ (t - 1 - k) * b k := by
    calc ∑ t ∈ Finset.range T, ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * b k
        = ∑ t ∈ Finset.range T, ∑ k ∈ Finset.range T,
            if k < t then (1 - α) ^ (t - 1 - k) * b k else 0 := by
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          have htT := Finset.mem_range.mp ht
          ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
      _ = ∑ k ∈ Finset.range T, ∑ t ∈ Finset.range T,
            if k < t then (1 - α) ^ (t - 1 - k) * b k else 0 := Finset.sum_comm
      _ = ∑ k ∈ Finset.range T, ∑ t ∈ Finset.Ico (k + 1) T, (1 - α) ^ (t - 1 - k) * b k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  calc ∑ t ∈ Finset.Ico (k + 1) T, (1 - α) ^ (t - 1 - k) * b k
      = (∑ j ∈ Finset.range (T - (k + 1)), (1 - α) ^ j) * b k := by
        rw [Finset.sum_Ico_eq_sum_range, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by
          have : k + 1 + j - 1 - k = j := by omega
          rw [this]
    _ ≤ (1 / α) * b k :=
        mul_le_mul_of_nonneg_right (geom_sum_one_sub_le_inv hα0 hα1 _) (hb k)

/-- Double geometric-convolution sum bound in shifted-lag index form:
`∑_{t < T} ∑_{i < t} (1 - α)^i b_{t - 1 - i} ≤ (1 / α) ∑_{s < T} b_s`. -/
theorem sum_geom_shifted_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {b : ℕ → ℝ} (hb : ∀ s, 0 ≤ b s)
    (T : ℕ) :
    ∑ t ∈ Finset.range T, ∑ i ∈ Finset.range t, (1 - α) ^ i * b (t - 1 - i) ≤
      (1 / α) * ∑ s ∈ Finset.range T, b s := by
  have heq : ∑ t ∈ Finset.range T, ∑ i ∈ Finset.range t, (1 - α) ^ i * b (t - 1 - i) =
      ∑ t ∈ Finset.range T, ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * b k :=
    Finset.sum_congr rfl fun t _ ↦ (sum_range_rev (fun m n ↦ (1 - α) ^ m * b n) t).symm
  rw [heq]; exact sum_geom_rev_le hα0 hα1 hb T

/-- Three-term convexity inequality `(a + b + c)^(3 / 2) ≤ √3 (a^(3 / 2) + b^(3 / 2) + c^(3 / 2))`
for nonnegative reals. -/
theorem add_three_rpow_three_halves_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b + c) ^ ((3 : ℝ) / 2) ≤
      Real.sqrt 3 * (a ^ ((3 : ℝ) / 2) + b ^ ((3 : ℝ) / 2) + c ^ ((3 : ℝ) / 2)) := by
  let v : Fin 3 → ℝ := ![a, b, c]
  have h := rpow_three_halves_weighted_sum_le Finset.univ (fun _ ↦ (1 : ℝ)) v
    (fun _ _ ↦ zero_le_one) (fun i _ ↦ by fin_cases i <;> simp [v, ha, hb, hc])
  simp only [Fin.sum_univ_three, one_mul, v, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd] at h
  rwa [show (1 + 1 + 1 : ℝ) = 3 by norm_num, ← Real.sqrt_eq_rpow] at h

/-- Four-term convexity inequality
`(a + b + c + d)^(3 / 2) ≤ 2 (a^(3 / 2) + b^(3 / 2) + c^(3 / 2) + d^(3 / 2))` for nonnegative
reals. -/
theorem add_four_rpow_three_halves_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) :
    (a + b + c + d) ^ ((3 : ℝ) / 2) ≤
      2 * (a ^ ((3 : ℝ) / 2) + b ^ ((3 : ℝ) / 2) + c ^ ((3 : ℝ) / 2) + d ^ ((3 : ℝ) / 2)) := by
  let v : Fin 4 → ℝ := ![a, b, c, d]
  have h := rpow_three_halves_weighted_sum_le Finset.univ (fun _ ↦ (1 : ℝ)) v
    (fun _ _ ↦ zero_le_one) (fun i _ ↦ by fin_cases i <;> simp [v, ha, hb, hc, hd])
  simp only [Fin.sum_univ_four, one_mul, v, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three] at h
  have h4 : (1 + 1 + 1 + 1 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
    rw [show (1 + 1 + 1 + 1 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
      ← Real.rpow_mul zero_le_two]
    norm_num
  rwa [h4] at h

/-- Three-term cubic convexity inequality `(a + b + c)^3 ≤ 9 (a^3 + b^3 + c^3)` for nonnegative
reals. -/
theorem add_three_pow_three_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b + c) ^ (3 : ℕ) ≤ 9 * (a ^ (3 : ℕ) + b ^ (3 : ℕ) + c ^ (3 : ℕ)) := by
  let v : Fin 3 → ℝ := ![a, b, c]
  have h := pow_three_weighted_sum_le Finset.univ (fun _ ↦ (1 : ℝ)) v
    (fun _ _ ↦ zero_le_one) (fun i _ ↦ by fin_cases i <;> simp [v, ha, hb, hc])
  simp only [Fin.sum_univ_three, one_mul, v, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at h
  norm_num at h; exact h

end AlgebraicHelpers

/-! ### 2. Probability, Martingale, Loewner, and Subsampled Batch Bounds -/

section ProbabilityHelpers

private lemma rpow_three_halves_le_one_add_sq {u : ℝ} (hu : 0 ≤ u) :
    u ^ ((3 : ℝ) / 2) ≤ 1 + u ^ (2 : ℕ) := by
  by_cases hu1 : u ≤ 1
  · linarith [Real.rpow_le_one hu hu1 (by norm_num : (0 : ℝ) ≤ 3 / 2), sq_nonneg u]
  · push Not at hu1
    have hle := Real.rpow_le_rpow_of_exponent_le hu1.le (by norm_num : (3 : ℝ) / 2 ≤ 2)
    rw [Real.rpow_two] at hle; linarith

/-- Any `L²` random vector on a finite measure space has integrable `3 / 2`-norm moment. -/
theorem integrable_norm_rpow_three_halves_of_memLp {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup E] {X : Ω → E} (hX : MemLp X 2 μ) :
    Integrable (fun ω ↦ ‖X ω‖ ^ ((3 : ℝ) / 2)) μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖X ω‖ ^ ((3 : ℝ) / 2)) μ :=
    ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).comp
      continuous_norm).comp_aestronglyMeasurable hX.aestronglyMeasurable
  refine ((integrable_const (1 : ℝ)).add (hX.integrable_norm_pow (by norm_num))).mono' hmeas
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact rpow_three_halves_le_one_add_sq (norm_nonneg _)

/-- Lyapunov `L^(3 / 2) ≤ (L^2)^(3 / 4)` norm moment bound on a probability space. -/
theorem integral_norm_rpow_three_halves_le_of_memLp {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] {X : Ω → E}
    (hX : MemLp X 2 μ) :
    ∫ ω, ‖X ω‖ ^ ((3 : ℝ) / 2) ∂μ ≤ (∫ ω, ‖X ω‖ ^ (2 : ℕ) ∂μ) ^ ((3 : ℝ) / 4) := by
  have hXq := integrable_norm_rpow_three_halves_of_memLp hX
  have hXp : Integrable (fun ω ↦ ‖X ω‖ ^ (2 : ℕ)) μ :=
    hX.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hcomp : ((fun u : ℝ ↦ u ^ ((4 : ℝ) / 3)) ∘ fun ω ↦ ‖X ω‖ ^ ((3 : ℝ) / 2)) =
      fun ω ↦ ‖X ω‖ ^ (2 : ℕ) := by
    ext ω
    simp only [Function.comp_apply, ← Real.rpow_mul (norm_nonneg (X ω))]
    norm_num
  have hjensen := (convexOn_rpow (by norm_num : (1 : ℝ) ≤ 4 / 3)).map_integral_le
    (Real.continuous_rpow_const (by norm_num)).continuousOn isClosed_Ici
    (Eventually.of_forall fun ω ↦ Set.mem_Ici.mpr (Real.rpow_nonneg (norm_nonneg (X ω)) _))
    hXq (hcomp ▸ hXp)
  simp_rw [show ∀ ω, (‖X ω‖ ^ ((3 : ℝ) / 2)) ^ ((4 : ℝ) / 3) = ‖X ω‖ ^ (2 : ℕ) from
    fun ω ↦ congrFun hcomp ω] at hjensen
  have hint_q_nn : 0 ≤ ∫ ω, ‖X ω‖ ^ ((3 : ℝ) / 2) ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hint_q_nn _) hjensen
    (by norm_num : (0 : ℝ) ≤ 3 / 4)
  rw [← Real.rpow_mul hint_q_nn] at hrpow
  norm_num at hrpow
  exact hrpow

/-- Moment bound of order `3 / 2` for deterministically weighted Hilbert-space martingale
difference sums:
`∫ ‖∑_{k < N} w_k • n_k‖^(3 / 2) ∂μ ≤ (∑_{k < N} w_k^2)^(3 / 4) * σ^(3 / 2)`. -/
theorem integral_norm_weighted_martingale_sum_rpow_three_halves_le {Ω : Type*}
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {d : ℕ} {n : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hn : IsMartingaleDifference n ℱ μ)
    (hn_L2 : ∀ k, MemLp (n k) 2 μ) {σ : ℝ}
    (hn_var : ∀ k, ∫ ω, ‖n k ω‖ ^ (2 : ℕ) ∂μ ≤ σ ^ (2 : ℕ)) (hσ : 0 ≤ σ)
    (w : ℕ → ℝ) (N : ℕ) :
    ∫ ω, ‖∑ k ∈ Finset.range N, w k • n k ω‖ ^ ((3 : ℝ) / 2) ∂μ ≤
      (∑ k ∈ Finset.range N, (w k) ^ (2 : ℕ)) ^ ((3 : ℝ) / 4) * σ ^ ((3 : ℝ) / 2) := by
  let wDet : ℕ → Ω → ℝ := fun k _ ↦ w k
  have hw_meas : StronglyAdapted ℱ wDet := fun _ ↦ stronglyMeasurable_const
  have hw_L2 : ∀ k, MemLp (fun ω ↦ wDet k ω • n k ω) 2 μ := fun k ↦ (hn_L2 k).const_smul (w k)
  have hlyap := integral_norm_rpow_three_halves_le_of_memLp (memLp_weightedNoiseSum hw_L2 N)
  have hpyth := hn.integral_norm_weightedNoiseSum_sq_eq hw_meas hw_L2 N
  have hsq_le : ∫ ω, ‖weightedNoiseSum wDet n N ω‖ ^ (2 : ℕ) ∂μ ≤
      (∑ k ∈ Finset.range N, (w k) ^ (2 : ℕ)) * σ ^ (2 : ℕ) := by
    rw [hpyth, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simp only [wDet, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hn_var k) (sq_nonneg (w k))
  have hint_nn : 0 ≤ ∫ ω, ‖weightedNoiseSum wDet n N ω‖ ^ (2 : ℕ) ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, (w k) ^ (2 : ℕ) :=
    Finset.sum_nonneg fun k _ ↦ sq_nonneg (w k)
  calc ∫ ω, ‖∑ k ∈ Finset.range N, w k • n k ω‖ ^ ((3 : ℝ) / 2) ∂μ
      ≤ (∫ ω, ‖weightedNoiseSum wDet n N ω‖ ^ (2 : ℕ) ∂μ) ^ ((3 : ℝ) / 4) := by
        simpa only [weightedNoiseSum_def, wDet] using hlyap
    _ ≤ ((∑ k ∈ Finset.range N, (w k) ^ (2 : ℕ)) * σ ^ (2 : ℕ)) ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow hint_nn hsq_le (by norm_num)
    _ = (∑ k ∈ Finset.range N, (w k) ^ (2 : ℕ)) ^ ((3 : ℝ) / 4) * σ ^ ((3 : ℝ) / 2) := by
        rw [Real.mul_rpow hsum_nn (sq_nonneg σ), ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ]
        norm_num

/-- Subsampled gradient batch bound of order `3 / 2`: for batch size `b_g ≥ 1`,
`∫ ‖b_g⁻¹ • ∑_{k < b_g} n_k‖^(3 / 2) ∂μ ≤ σ_g^(3 / 2) / b_g^(3 / 4)`. -/
theorem subsampled_grad_rpow_three_halves_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {d b_g : ℕ} (hb : 1 ≤ b_g)
    {n : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hn : IsMartingaleDifference n ℱ μ)
    (hn_L2 : ∀ k, MemLp (n k) 2 μ) {σ_g : ℝ}
    (hn_var : ∀ k, ∫ ω, ‖n k ω‖ ^ (2 : ℕ) ∂μ ≤ σ_g ^ (2 : ℕ)) (hσ : 0 ≤ σ_g) :
    ∫ ω, ‖(b_g : ℝ)⁻¹ • ∑ k ∈ Finset.range b_g, n k ω‖ ^ ((3 : ℝ) / 2) ∂μ ≤
      σ_g ^ ((3 : ℝ) / 2) / (b_g : ℝ) ^ ((3 : ℝ) / 4) := by
  have hb_pos : (0 : ℝ) < b_g := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hbound := integral_norm_weighted_martingale_sum_rpow_three_halves_le hn hn_L2 hn_var hσ
    (fun _ ↦ (b_g : ℝ)⁻¹) b_g
  have hsum : ∑ _k ∈ Finset.range b_g, ((b_g : ℝ)⁻¹) ^ (2 : ℕ) = (b_g : ℝ)⁻¹ := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hb_pos.ne']
  simpa only [← Finset.smul_sum, hsum, Real.inv_rpow hb_pos.le, inv_mul_eq_div] using hbound

/-- Loewner inequality `A ^ 2 ≤ ‖A‖ ^ 2 • 1` for any real symmetric matrix `A`. -/
theorem sq_le_norm_sq_smul_one_of_isSymm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    A ^ (2 : ℕ) ≤ ‖A‖ ^ (2 : ℕ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hA2_symm : (A ^ (2 : ℕ)).IsSymm := by
    rw [sq, Matrix.IsSymm, Matrix.transpose_mul, hA.eq]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isSymm_one.smul (‖A‖ ^ 2)).sub hA2_symm),
    fun x ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have hv_sq : x ⬝ᵥ x = ‖v‖ ^ (2 : ℕ) := by
    have h := real_inner_self_eq_norm_sq v
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  have hquad : x ⬝ᵥ (A ^ (2 : ℕ)) *ᵥ x = ⟪(A ^ (2 : ℕ)).toEuclideanLin v, v⟫_ℝ := by
    rw [real_inner_comm]
    exact (Matrix.inner_toEuclideanCLM (A ^ (2 : ℕ)) v v).symm
  have hle : ⟪(A ^ (2 : ℕ)).toEuclideanLin v, v⟫_ℝ ≤ ‖A‖ ^ (2 : ℕ) * ‖v‖ ^ (2 : ℕ) :=
    (le_abs_self _).trans ((abs_inner_toEuclideanLin_le (A ^ (2 : ℕ)) v).trans
      (mul_le_mul_of_nonneg_right (norm_pow_le' A two_pos) (sq_nonneg ‖v‖)))
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
  rwa [hv_sq, hquad]

private lemma posSemidef_smul_real {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) : (c • A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isHermitian_iff_isSymm.mp hA.1).smul c),
    fun x ↦ ?_⟩
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg hc (hA.2 x)

private lemma matrix_smul_le_smul_of_nonneg {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hAB : A ≤ B) {c : ℝ} (hc : 0 ≤ c) : c • A ≤ c • B := by
  rw [Matrix.le_iff, ← smul_sub]
  exact posSemidef_smul_real (Matrix.le_iff.mp hAB) hc

private lemma integral_posSemidef_matrix {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {d : ℕ} {f : Ω → Matrix (Fin d) (Fin d) ℝ} (hf_int : Integrable f ν)
    (hf_psd : ∀ᵐ ω ∂ν, (f ω).PosSemidef) : (∫ ω, f ω ∂ν).PosSemidef := by
  let T : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
        map_smul' := Matrix.transpose_smul }
  have hsymm : (∫ ω, f ω ∂ν).IsSymm := by
    have hcomm := (T.integral_comp_comm hf_int).symm
    change (∫ ω, f ω ∂ν)ᵀ = ∫ ω, (f ω)ᵀ ∂ν at hcomm
    change (∫ ω, f ω ∂ν)ᵀ = ∫ ω, f ω ∂ν; rw [hcomm]
    exact integral_congr_ae (by
      filter_upwards [hf_psd] with ω hω
      exact (Matrix.isHermitian_iff_isSymm.mp hω.isHermitian).eq)
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr hsymm, fun x ↦ ?_⟩
  let Lx : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ star x ⬝ᵥ A *ᵥ x
      map_add' := fun A B ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c A ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
  change 0 ≤ Lx (∫ ω, f ω ∂ν); rw [← Lx.integral_comp_comm hf_int]
  exact integral_nonneg_of_ae (by
    filter_upwards [hf_psd] with ω hω
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hω).2 x)

/-- Conditional Loewner variance bridge: on a standard Borel probability space, if `Y` is almost
surely symmetric and bounded and `μ[‖Y‖^2 | m] ≤ σ^2` almost surely, then
`μ[Y^2 | m] ≤ σ^2 • 1` almost surely in the Loewner order. -/
theorem condExp_sq_le_smul_one_of_condExp_norm_sq_le {Ω : Type*} {m m0 : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ m0) {d : ℕ}
    {Y : Ω → Matrix (Fin d) (Fin d) ℝ} (hY_meas : StronglyMeasurable Y)
    (hY_symm : ∀ᵐ ω ∂μ, (Y ω).IsSymm) {R : ℝ} (hY_bdd : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ R) {σ : ℝ}
    (hY_var : ∀ᵐ ω ∂μ, μ[fun ω' ↦ ‖Y ω'‖ ^ (2 : ℕ) | m] ω ≤ σ ^ (2 : ℕ)) :
    ∀ᵐ ω ∂μ, μ[fun ω' ↦ (Y ω') ^ (2 : ℕ) | m] ω ≤
      σ ^ (2 : ℕ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hsq_int : Integrable (fun ω ↦ (Y ω) ^ (2 : ℕ)) μ :=
    Integrable.of_bound (hY_meas.pow 2).aestronglyMeasurable (R ^ 2) (by
      filter_upwards [hY_bdd] with ω hω
      exact (norm_pow_le' _ two_pos).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2))
  have hnsq_int : Integrable (fun ω ↦ ‖Y ω‖ ^ (2 : ℕ)) μ :=
    Integrable.of_bound (hY_meas.norm.pow 2).aestronglyMeasurable (R ^ 2) (by
      filter_upwards [hY_bdd] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hω 2)
  have hsymm_ker : ∀ᵐ ω ∂μ, ∀ᵐ y ∂(condExpKernel μ m ω), (Y y).IsSymm := by
    refine ae_of_ae_trim hm (Measure.ae_ae_of_ae_comp ?_); rwa [condExpKernel_comp_trim hm]
  filter_upwards [condExp_ae_eq_integral_condExpKernel hm hsq_int,
    condExp_ae_eq_integral_condExpKernel hm hnsq_int,
    hsq_int.condExpKernel_ae (m := m), hnsq_int.condExpKernel_ae (m := m),
    hsymm_ker, hY_var] with ω hker_mat hker_sc hint_mat hint_sc hsymm_y hvar_ω
  rw [hker_mat]
  have hsmul_int : Integrable (fun y ↦ ‖Y y‖ ^ (2 : ℕ) • (1 : Matrix (Fin d) (Fin d) ℝ))
      (condExpKernel μ m ω) := hint_sc.smul_const _
  have hle_ker : ∫ y, (Y y) ^ (2 : ℕ) ∂(condExpKernel μ m ω) ≤
      (∫ y, ‖Y y‖ ^ (2 : ℕ) ∂(condExpKernel μ m ω)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [← integral_smul_const, Matrix.le_iff, ← integral_sub hsmul_int hint_mat]
    refine integral_posSemidef_matrix (hsmul_int.sub hint_mat) ?_
    filter_upwards [hsymm_y] with y hy
    exact Matrix.le_iff.mp (sq_le_norm_sq_smul_one_of_isSymm hy)
  rw [← hker_sc] at hle_ker
  exact hle_ker.trans (by
    rw [Matrix.le_iff, ← sub_smul]
    exact posSemidef_smul_real Matrix.PosSemidef.one (sub_nonneg.mpr hvar_ω))

private lemma ae_quadVar_weighted_le {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ m0} {d : ℕ}
    {N : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} {σ_h : ℝ}
    (hN_var : ∀ k, ∀ᵐ ω ∂μ, μ[fun ω' ↦ (N k ω') ^ (2 : ℕ) | ℱ k] ω ≤
      σ_h ^ (2 : ℕ) • (1 : Matrix (Fin d) (Fin d) ℝ))
    (c : ℕ → ℝ) (M : ℕ) :
    ∀ᵐ ω ∂μ, matrixPredictableQuadVar (fun k ω' ↦ c k • N k ω') ℱ μ M ω ≤
      ((∑ k ∈ Finset.range M, (c k) ^ (2 : ℕ)) * σ_h ^ (2 : ℕ)) •
        (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hterm : ∀ k ∈ Finset.range M, ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ (c k • N k ω') ^ (2 : ℕ) | ℱ k] ω ≤
        ((c k) ^ (2 : ℕ) * σ_h ^ (2 : ℕ)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    intro k _
    have hsmul_eq : (fun ω' ↦ (c k • N k ω') ^ (2 : ℕ)) =
        (c k) ^ (2 : ℕ) • fun ω' ↦ (N k ω') ^ (2 : ℕ) := by
      ext1 ω'; exact smul_pow (c k) (N k ω') 2
    rw [hsmul_eq]
    filter_upwards [condExp_smul ((c k) ^ (2 : ℕ)) (fun ω' ↦ (N k ω') ^ (2 : ℕ)) (ℱ k),
      hN_var k] with ω hce hvk
    rw [hce, Pi.smul_apply, mul_smul]
    exact matrix_smul_le_smul_of_nonneg hvk (sq_nonneg (c k))
  filter_upwards [(ae_ball_iff (Finset.range M).countable_toSet).mpr hterm] with ω hω
  rw [matrixPredictableQuadVar_def, Finset.sum_mul, Finset.sum_smul,
    Matrix.le_iff, ← Finset.sum_sub_distrib, ← Matrix.nonneg_iff_posSemidef]
  exact Finset.sum_nonneg fun k hk ↦
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.le_iff.mp (hω k hk))

/-- Subsampled Hessian cubic-moment batch bound: for batch size `b_h ≥ 1`, the cubic operator-norm
moment is bounded by `16 r_d^(3 / 2) σ_h^3 / b_h^(3 / 2) + (512 / 9) r_d^3 δ_h^3 / b_h^3`. -/
theorem subsampled_hess_cube_le {Ω : Type*} {m0 : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {d b_h : ℕ} (hb : 1 ≤ b_h)
    {N : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hN_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (N k))
    (hN_symm : ∀ k, ∀ᵐ ω ∂μ, (N k ω).IsSymm)
    {δ_h : ℝ} (hδ : 0 ≤ δ_h) (hN_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖N k ω‖ ≤ δ_h)
    (hN_mean : ∀ k, μ[N k | ℱ k] =ᵐ[μ] 0)
    {σ_h : ℝ} (hσ : 0 ≤ σ_h)
    (hN_var : ∀ k, ∀ᵐ ω ∂μ, μ[fun ω' ↦ (N k ω') ^ (2 : ℕ) | ℱ k] ω ≤
      σ_h ^ (2 : ℕ) • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    ∫ ω, ‖(b_h : ℝ)⁻¹ • ∑ k ∈ Finset.range b_h, N k ω‖ ^ (3 : ℕ) ∂μ ≤
      16 * (hessDimFactor d) ^ ((3 : ℝ) / 2) * σ_h ^ (3 : ℕ) / (b_h : ℝ) ^ ((3 : ℝ) / 2) +
        (512 / 9 : ℝ) * (hessDimFactor d) ^ (3 : ℕ) * δ_h ^ (3 : ℕ) / (b_h : ℝ) ^ (3 : ℕ) := by
  have hb_pos : (0 : ℝ) < b_h := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hW : ∀ᵐ ω ∂μ, matrixPredictableQuadVar N ℱ μ b_h ω ≤
      ((b_h : ℝ) * σ_h ^ (2 : ℕ)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    filter_upwards [ae_quadVar_weighted_le hN_var (fun _ ↦ (1 : ℝ)) b_h] with ω hω
    simpa only [one_smul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      using hω
  have hr_d : 2 * Real.log (Fintype.card (Fin d) : ℝ) ≤ hessDimFactor d := by
    rw [Fintype.card_fin]; exact two_mul_log_le_hessDimFactor d
  have hfreed := MeasureTheory.integral_norm_sum_cube_le_of_matrixFreedman hN_meas hN_symm hδ
    hN_bdd hN_mean b_h (mul_nonneg hb_pos.le (sq_nonneg σ_h)) hW (three_le_hessDimFactor d) hr_d
  have hpt : ∀ ω, ‖(b_h : ℝ)⁻¹ • ∑ k ∈ Finset.range b_h, N k ω‖ ^ (3 : ℕ) =
      ((b_h : ℝ) ^ (3 : ℕ))⁻¹ * ‖∑ k ∈ Finset.range b_h, N k ω‖ ^ (3 : ℕ) := fun ω ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hb_pos.le), mul_pow, inv_pow]
  simp_rw [hpt, integral_const_mul]
  have hr_pos : 0 < hessDimFactor d := hessDimFactor_pos d
  have hb_cube :
      (b_h : ℝ) ^ ((3 : ℝ) / 2) * (b_h : ℝ) ^ ((3 : ℝ) / 2) = (b_h : ℝ) ^ (3 : ℕ) := by
    rw [← Real.rpow_add hb_pos]; norm_num
  have hσ_cube : (σ_h ^ (2 : ℕ)) ^ ((3 : ℝ) / 2) = σ_h ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast σ_h 2, ← Real.rpow_mul hσ]; norm_num
  have hterm1 : ((b_h : ℝ) ^ (3 : ℕ))⁻¹ *
      (16 * (((b_h : ℝ) * σ_h ^ (2 : ℕ)) * hessDimFactor d) ^ ((3 : ℝ) / 2)) =
      16 * (hessDimFactor d) ^ ((3 : ℝ) / 2) * σ_h ^ (3 : ℕ) / (b_h : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [Real.mul_rpow (mul_nonneg hb_pos.le (sq_nonneg σ_h)) hr_pos.le,
      Real.mul_rpow hb_pos.le (sq_nonneg σ_h), hσ_cube, ← hb_cube]
    have hb_rpow_ne : (b_h : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hb_pos _).ne'
    field_simp [hb_rpow_ne]
  have hterm2 : ((b_h : ℝ) ^ (3 : ℕ))⁻¹ *
      ((512 / 9 : ℝ) * (δ_h * hessDimFactor d) ^ (3 : ℕ)) =
      (512 / 9 : ℝ) * (hessDimFactor d) ^ (3 : ℕ) * δ_h ^ (3 : ℕ) / (b_h : ℝ) ^ (3 : ℕ) := by
    ring
  calc ((b_h : ℝ) ^ (3 : ℕ))⁻¹ * ∫ ω, ‖∑ k ∈ Finset.range b_h, N k ω‖ ^ (3 : ℕ) ∂μ
      ≤ ((b_h : ℝ) ^ (3 : ℕ))⁻¹ *
          (16 * (((b_h : ℝ) * σ_h ^ (2 : ℕ)) * hessDimFactor d) ^ ((3 : ℝ) / 2) +
            (512 / 9 : ℝ) * (δ_h * hessDimFactor d) ^ (3 : ℕ)) :=
        mul_le_mul_of_nonneg_left hfreed (inv_nonneg.mpr (pow_nonneg hb_pos.le 3))
    _ = 16 * (hessDimFactor d) ^ ((3 : ℝ) / 2) * σ_h ^ (3 : ℕ) / (b_h : ℝ) ^ ((3 : ℝ) / 2) +
          (512 / 9 : ℝ) * (hessDimFactor d) ^ (3 : ℕ) * δ_h ^ (3 : ℕ) / (b_h : ℝ) ^ (3 : ℕ) := by
        rw [mul_add, hterm1, hterm2]

end ProbabilityHelpers

/-! ### 3. Implicit-Transport (IT) Gradient Momentum Bound -/

section ITGradMomentumBounds

private lemma unroll_linear_rec {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c a : ℝ) (ε u v : ℕ → E) (hrec : ∀ t, ε (t + 1) = c • ε t + u t + a • v t) (t : ℕ) :
    ε t = c ^ t • ε 0 + ∑ k ∈ Finset.range t, c ^ (t - 1 - k) • u k +
      a • ∑ k ∈ Finset.range t, c ^ (t - 1 - k) • v k := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hsum : ∀ w : ℕ → E, ∑ k ∈ Finset.range (t + 1), c ^ (t - k) • w k =
        c • (∑ k ∈ Finset.range t, c ^ (t - 1 - k) • w k) + w t := fun w ↦ by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_smul, Finset.smul_sum]
      congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hsub : t - k = (t - 1 - k) + 1 := by have := Finset.mem_range.mp hk; omega
      rw [hsub, pow_succ', mul_smul]
    rw [hrec t, ih, Nat.add_sub_cancel, hsum u, hsum v, pow_succ', mul_smul]
    simp only [smul_add, smul_smul, mul_comm c a]; abel

private lemma integrable_fun_sum {Ω ι : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_fun_sum {Ω ι : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_fun_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_le_add3_of_nonneg {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {F A B C : Ω → ℝ} (hF_nn : ∀ ω, 0 ≤ F ω) (hFG : ∀ ω, F ω ≤ A ω + B ω + C ω)
    (hA : Integrable A μ) (hB : Integrable B μ) (hC : Integrable C μ) :
    ∫ ω, F ω ∂μ ≤ (∫ ω, A ω ∂μ) + (∫ ω, B ω ∂μ) + ∫ ω, C ω ∂μ := by
  have hAB : Integrable (fun ω ↦ A ω + B ω) μ := hA.add hB
  have hle : ∫ ω, F ω ∂μ ≤ ∫ ω, A ω + B ω + C ω ∂μ := by
    by_cases hF : Integrable F μ
    · exact integral_mono hF (hAB.add hC) hFG
    · rw [integral_undef hF]; exact integral_nonneg fun ω ↦ (hF_nn ω).trans (hFG ω)
  rwa [integral_add hAB hC, integral_add hA hB] at hle

variable {d : ℕ} {Ω : Type*} {α : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {gradOracle : ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}

/-- One-step error recursion for Implicit-Transport (IT) gradient momentum (`α ≠ 0`). -/
theorem it_grad_error_rec (hα : α ≠ 0) (hg : IsITGradMomentum α x g gradOracle) (t : ℕ) (ω : Ω) :
    g (t + 1) ω - gradient f (x (t + 1) ω) =
      (1 - α) • (g t ω - gradient f (x t ω)) +
        ((1 - α) • gradTaylorRem f (x t ω) (x (t + 1) ω) +
          α • gradTaylorRem f (transportPoint α (x t ω) (x (t + 1) ω)) (x (t + 1) ω)) +
        α • (gradOracle (t + 1) (transportPoint α (x t ω) (x (t + 1) ω)) ω -
          gradient f (transportPoint α (x t ω) (x (t + 1) ω))) := by
  rw [(isITGradMomentum_iff α x g gradOracle).mp hg |>.2 t ω]
  simp only [gradTaylorRem_def, transportPoint_sub_self, map_sub, map_smul, smul_sub, smul_smul,
    mul_div_cancel₀ _ hα]
  have h1 : (1 - α) • gradient f (x (t + 1) ω) + α • gradient f (x (t + 1) ω) =
      gradient f (x (t + 1) ω) := by rw [← add_smul, sub_add_cancel, one_smul]
  nth_rw 1 [← h1]; abel

/-- Unrolled error formula for Implicit-Transport (IT) gradient momentum (`α ≠ 0`). -/
theorem it_grad_error_unroll (hα : α ≠ 0) (hg : IsITGradMomentum α x g gradOracle) (t : ℕ)
    (ω : Ω) :
    g t ω - gradient f (x t ω) =
      (1 - α) ^ t • (g 0 ω - gradient f (x 0 ω)) +
        ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) •
          ((1 - α) • gradTaylorRem f (x k ω) (x (k + 1) ω) +
            α • gradTaylorRem f (transportPoint α (x k ω) (x (k + 1) ω)) (x (k + 1) ω)) +
        α • ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) •
          (gradOracle (k + 1) (transportPoint α (x k ω) (x (k + 1) ω)) ω -
            gradient f (transportPoint α (x k ω) (x (k + 1) ω))) :=
  unroll_linear_rec (1 - α) α (fun s ↦ g s ω - gradient f (x s ω))
    (fun k ↦ (1 - α) • gradTaylorRem f (x k ω) (x (k + 1) ω) +
      α • gradTaylorRem f (transportPoint α (x k ω) (x (k + 1) ω)) (x (k + 1) ω))
    (fun k ↦ gradOracle (k + 1) (transportPoint α (x k ω) (x (k + 1) ω)) ω -
      gradient f (transportPoint α (x k ω) (x (k + 1) ω)))
    (fun s ↦ it_grad_error_rec hα hg s ω) t

private lemma it_grad_error_rpow_pointwise_le {L : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hf : TauCeti.HasLipschitzHessian L f) (hg : IsITGradMomentum α x g gradOracle)
    (t : ℕ) (ω : Ω) :
    ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ≤
      Real.sqrt 3 *
        ((1 - α) ^ ((3 : ℝ) * (t : ℝ) / 2) * ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2) +
          (1 - α) ^ ((3 : ℝ) / 2) * L ^ ((3 : ℝ) / 2) / α ^ (2 : ℕ) *
            ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ) +
          α ^ ((3 : ℝ) / 2) *
            ‖∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) •
              (gradOracle (k + 1) (transportPoint α (x k ω) (x (k + 1) ω)) ω -
                gradient f (transportPoint α (x k ω) (x (k + 1) ω)))‖ ^ ((3 : ℝ) / 2)) := by
  have hL : 0 ≤ L := hf.nonneg
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  set err0 : ℝ := ‖g 0 ω - gradient f (x 0 ω)‖
  set S_rem : EuclideanSpace ℝ (Fin d) :=
    ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) •
      ((1 - α) • gradTaylorRem f (x k ω) (x (k + 1) ω) +
        α • gradTaylorRem f (transportPoint α (x k ω) (x (k + 1) ω)) (x (k + 1) ω))
  set S_noise : EuclideanSpace ℝ (Fin d) :=
    ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) •
      (gradOracle (k + 1) (transportPoint α (x k ω) (x (k + 1) ω)) ω -
        gradient f (transportPoint α (x k ω) (x (k + 1) ω)))
  have hrem_norm : ‖S_rem‖ ≤
      ((1 - α) * L / α) * ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) *
        ‖x (k + 1) ω - x k ω‖ ^ (2 : ℕ) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg h1α _)]
    have hk1 : ‖gradTaylorRem f (x k ω) (x (k + 1) ω)‖ ≤
        L / 2 * ‖x (k + 1) ω - x k ω‖ ^ (2 : ℕ) := by
      simpa only [norm_sub_rev] using norm_gradTaylorRem_le hf (x k ω) (x (k + 1) ω)
    have hk2 : ‖gradTaylorRem f (transportPoint α (x k ω) (x (k + 1) ω)) (x (k + 1) ω)‖ ≤
        L / 2 * ((1 - α) / α) ^ (2 : ℕ) * ‖x (k + 1) ω - x k ω‖ ^ (2 : ℕ) := by
      have h := norm_gradTaylorRem_le hf (transportPoint α (x k ω) (x (k + 1) ω)) (x (k + 1) ω)
      rw [norm_transportPoint_sub_self, abs_of_nonneg (div_nonneg h1α hα0.le), mul_pow] at h
      linarith
    have hstep : ‖(1 - α) • gradTaylorRem f (x k ω) (x (k + 1) ω) +
        α • gradTaylorRem f (transportPoint α (x k ω) (x (k + 1) ω)) (x (k + 1) ω)‖ ≤
        ((1 - α) * L / α) * ‖x (k + 1) ω - x k ω‖ ^ (2 : ℕ) := by
      have htri := norm_add_le ((1 - α) • gradTaylorRem f (x k ω) (x (k + 1) ω))
        (α • gradTaylorRem f (transportPoint α (x k ω) (x (k + 1) ω)) (x (k + 1) ω))
      rw [norm_smul, norm_smul, Real.norm_of_nonneg h1α, Real.norm_of_nonneg hα0.le] at htri
      have hcomb : (1 - α) * (L / 2) + α * (L / 2 * ((1 - α) / α) ^ (2 : ℕ)) =
          (1 - α) * L / (2 * α) := by field_simp [hα0.ne']; ring
      have hhalf : (1 - α) * L / (2 * α) ≤ (1 - α) * L / α := by
        have : 0 ≤ (1 - α) * L / α := by positivity
        linarith [show (1 - α) * L / (2 * α) = ((1 - α) * L / α) / 2 by ring]
      nlinarith [mul_le_mul_of_nonneg_left hk1 h1α, mul_le_mul_of_nonneg_left hk2 hα0.le,
        sq_nonneg ‖x (k + 1) ω - x k ω‖]
    calc (1 - α) ^ (t - 1 - k) * ‖(1 - α) • gradTaylorRem f (x k ω) (x (k + 1) ω) +
          α • gradTaylorRem f (transportPoint α (x k ω) (x (k + 1) ω)) (x (k + 1) ω)‖
        ≤ (1 - α) ^ (t - 1 - k) * (((1 - α) * L / α) * ‖x (k + 1) ω - x k ω‖ ^ (2 : ℕ)) :=
          mul_le_mul_of_nonneg_left hstep (pow_nonneg h1α _)
      _ = (1 - α) * L / α * ((1 - α) ^ (t - 1 - k) * ‖x (k + 1) ω - x k ω‖ ^ (2 : ℕ)) := by ring
  have hnorm_le : ‖g t ω - gradient f (x t ω)‖ ≤
      (1 - α) ^ t * err0 +
        ((1 - α) * L / α) *
          (∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * ‖x (k + 1) ω - x k ω‖ ^ (2 : ℕ)) +
        α * ‖S_noise‖ := by
    have hunroll : g t ω - gradient f (x t ω) =
        (1 - α) ^ t • (g 0 ω - gradient f (x 0 ω)) + S_rem + α • S_noise :=
      it_grad_error_unroll hα0.ne' hg t ω
    have htri := norm_add_three_le ((1 - α) ^ t • (g 0 ω - gradient f (x 0 ω))) S_rem (α • S_noise)
    rw [hunroll]
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg h1α t),
      Real.norm_of_nonneg hα0.le] at htri
    linarith [hrem_norm]
  have hrpow1 := Real.rpow_le_rpow (norm_nonneg _) hnorm_le (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range t,
      (1 - α) ^ (t - 1 - k) * ‖x (k + 1) ω - x k ω‖ ^ (2 : ℕ) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg h1α _) (sq_nonneg _)
  have h3 := add_three_rpow_three_halves_le
    (mul_nonneg (pow_nonneg h1α t) (norm_nonneg (g 0 ω - gradient f (x 0 ω))))
    (mul_nonneg (div_nonneg (mul_nonneg h1α hL) hα0.le) hsum_nn)
    (mul_nonneg hα0.le (norm_nonneg S_noise))
  have ht1 : ((1 - α) ^ t * err0) ^ ((3 : ℝ) / 2) =
      (1 - α) ^ ((3 : ℝ) * (t : ℝ) / 2) * err0 ^ ((3 : ℝ) / 2) := by
    rw [Real.mul_rpow (pow_nonneg h1α t) (norm_nonneg _), ← Real.rpow_natCast (1 - α) t,
      ← Real.rpow_mul h1α]; congr 2; ring
  have ht2 : (((1 - α) * L / α) * ∑ k ∈ Finset.range t,
      (1 - α) ^ (t - 1 - k) * ‖x (k + 1) ω - x k ω‖ ^ (2 : ℕ)) ^ ((3 : ℝ) / 2) ≤
      (1 - α) ^ ((3 : ℝ) / 2) * L ^ ((3 : ℝ) / 2) / α ^ (2 : ℕ) *
        ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ) := by
    have hrefl_in :=
      sum_range_rev (fun m n ↦ (1 - α) ^ m * ‖x (n + 1) ω - x n ω‖ ^ (2 : ℕ)) t
    have hj := rpow_three_halves_weighted_geom_sum_le hα0 hα1
      (fun i ↦ sq_nonneg ‖x (t - 1 - i + 1) ω - x (t - 1 - i) ω‖) t
    have hrefl_out : ∑ i ∈ Finset.range t, (1 - α) ^ i *
        (‖x (t - 1 - i + 1) ω - x (t - 1 - i) ω‖ ^ (2 : ℕ)) ^ ((3 : ℝ) / 2) =
        ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ) := by
      symm
      rw [sum_range_rev (fun m n ↦ (1 - α) ^ m * ‖x (n + 1) ω - x n ω‖ ^ (3 : ℕ)) t]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    rw [Real.mul_rpow (by positivity) hsum_nn, Real.div_rpow (mul_nonneg h1α hL) hα0.le,
      Real.mul_rpow h1α hL, hrefl_in]
    calc (1 - α) ^ ((3 : ℝ) / 2) * L ^ ((3 : ℝ) / 2) / α ^ ((3 : ℝ) / 2) *
          (∑ i ∈ Finset.range t,
            (1 - α) ^ i * ‖x (t - 1 - i + 1) ω - x (t - 1 - i) ω‖ ^ (2 : ℕ)) ^ ((3 : ℝ) / 2)
        ≤ (1 - α) ^ ((3 : ℝ) / 2) * L ^ ((3 : ℝ) / 2) / α ^ ((3 : ℝ) / 2) *
            ((1 / α) ^ ((1 : ℝ) / 2) * ∑ k ∈ Finset.range t,
              (1 - α) ^ (t - 1 - k) * ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ)) := by
          rw [← hrefl_out]; exact mul_le_mul_of_nonneg_left hj (by positivity)
      _ = (1 - α) ^ ((3 : ℝ) / 2) * L ^ ((3 : ℝ) / 2) / α ^ (2 : ℕ) *
            ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ) := by
          have hα_sq : α ^ ((3 : ℝ) / 2) * α ^ ((1 : ℝ) / 2) = α ^ (2 : ℕ) := by
            rw [← Real.rpow_add hα0]; norm_num
          rw [one_div, Real.inv_rpow hα0.le, ← mul_assoc, div_eq_mul_inv,
            mul_assoc _ (α ^ ((3 : ℝ) / 2))⁻¹, ← mul_inv, hα_sq, ← div_eq_mul_inv]
  have ht3 : (α * ‖S_noise‖) ^ ((3 : ℝ) / 2) = α ^ ((3 : ℝ) / 2) * ‖S_noise‖ ^ ((3 : ℝ) / 2) :=
    Real.mul_rpow hα0.le (norm_nonneg _)
  refine hrpow1.trans (h3.trans ?_)
  rw [ht1, ht3]; exact mul_le_mul_of_nonneg_left (by linarith [ht2]) (Real.sqrt_nonneg 3)

/-- Integrability of `‖g t ω - ∇f(x t ω)‖^(3 / 2)` for IT gradient momentum iterates. -/
theorem integrable_norm_it_grad_error_rpow {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {L : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hf : TauCeti.HasLipschitzHessian L f) (hg : IsITGradMomentum α x g gradOracle)
    (hx_meas : ∀ s, AEStronglyMeasurable (x s) μ) (hg0_meas : AEStronglyMeasurable (g 0) μ)
    (hn0_int : Integrable (fun ω ↦ ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2)) μ)
    (hr_int : ∀ k, Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ)) μ)
    (hn : IsMartingaleDifference
      (fun k ω ↦ gradOracle (k + 1) (transportPoint α (x k ω) (x (k + 1) ω)) ω -
        gradient f (transportPoint α (x k ω) (x (k + 1) ω))) ℱ μ)
    (hn_L2 : ∀ k, MemLp
      (fun ω ↦ gradOracle (k + 1) (transportPoint α (x k ω) (x (k + 1) ω)) ω -
        gradient f (transportPoint α (x k ω) (x (k + 1) ω))) 2 μ) (t : ℕ) :
    Integrable (fun ω ↦ ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2)) μ := by
  have hgrad_cont : Continuous (gradient f) := hf.differentiable_gradient.continuous
  let nSeq := fun k ω ↦ gradOracle (k + 1) (transportPoint α (x k ω) (x (k + 1) ω)) ω -
    gradient f (transportPoint α (x k ω) (x (k + 1) ω))
  have hg_meas : ∀ s, AEStronglyMeasurable (g s) μ := by
    intro s; induction s with
    | zero => exact hg0_meas
    | succ k ih =>
      have hθ : AEStronglyMeasurable (fun ω ↦ transportPoint α (x k ω) (x (k + 1) ω)) μ := by
        simp only [transportPoint_def]
        exact (hx_meas (k + 1)).add (((hx_meas (k + 1)).sub (hx_meas k)).const_smul ((1 - α) / α))
      have horacle : AEStronglyMeasurable
          (fun ω ↦ gradOracle (k + 1) (transportPoint α (x k ω) (x (k + 1) ω)) ω) μ := by
        have hn_m : AEStronglyMeasurable (nSeq k) μ :=
          ((hn.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).aestronglyMeasurable
        convert hn_m.add (hgrad_cont.comp_aestronglyMeasurable hθ) using 1
        ext1 ω; dsimp [nSeq]; exact (sub_add_cancel _ _).symm
      have hstep : g (k + 1) = fun ω ↦
          (1 - α) • g k ω + α • gradOracle (k + 1) (transportPoint α (x k ω) (x (k + 1) ω)) ω := by
        ext1 ω; exact ((isITGradMomentum_iff α x g gradOracle).mp hg).2 k ω
      rw [hstep]; exact (ih.const_smul (1 - α)).add (horacle.const_smul α)
  have hrpow_meas : AEStronglyMeasurable
      (fun ω ↦ ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2)) μ :=
    ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).comp
      continuous_norm).comp_aestronglyMeasurable
      ((hg_meas t).sub (hgrad_cont.comp_aestronglyMeasurable (hx_meas t)))
  have hS_L2 : MemLp (weightedNoiseSum (fun k _ ↦ (1 - α) ^ (t - 1 - k)) nSeq t) 2 μ :=
    memLp_weightedNoiseSum (fun k ↦ (hn_L2 k).const_smul ((1 - α) ^ (t - 1 - k))) t
  have hS_int : Integrable (fun ω ↦ ‖∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) •
      nSeq k ω‖ ^ ((3 : ℝ) / 2)) μ := by
    simpa only [weightedNoiseSum_def] using integrable_norm_rpow_three_halves_of_memLp hS_L2
  have hdom : Integrable (fun ω ↦ Real.sqrt 3 *
      ((1 - α) ^ ((3 : ℝ) * (t : ℝ) / 2) * ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2) +
        (1 - α) ^ ((3 : ℝ) / 2) * L ^ ((3 : ℝ) / 2) / α ^ (2 : ℕ) *
          ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ) +
        α ^ ((3 : ℝ) / 2) * ‖∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) •
          nSeq k ω‖ ^ ((3 : ℝ) / 2))) μ :=
    (((hn0_int.const_mul _).add ((integrable_fun_sum _ fun k _ ↦
      (hr_int k).const_mul _).const_mul _)).add (hS_int.const_mul _)).const_mul _
  refine hdom.mono' hrpow_meas (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact it_grad_error_rpow_pointwise_le hα0 hα1 hf hg t ω

/-- Single-step `3 / 2`-moment bound for IT gradient momentum. -/
theorem it_grad_momentum_step_bound {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {L σ_g0 σ_g : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hσ : 0 ≤ σ_g)
    (hf : TauCeti.HasLipschitzHessian L f) (hg : IsITGradMomentum α x g gradOracle)
    (hn0_int : Integrable (fun ω ↦ ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2)) μ)
    (hn0_bound : ∫ ω, ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤ σ_g0 ^ ((3 : ℝ) / 2))
    (hr_int : ∀ k, Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ)) μ)
    (hn : IsMartingaleDifference
      (fun k ω ↦ gradOracle (k + 1) (transportPoint α (x k ω) (x (k + 1) ω)) ω -
        gradient f (transportPoint α (x k ω) (x (k + 1) ω))) ℱ μ)
    (hn_L2 : ∀ k, MemLp
      (fun ω ↦ gradOracle (k + 1) (transportPoint α (x k ω) (x (k + 1) ω)) ω -
        gradient f (transportPoint α (x k ω) (x (k + 1) ω))) 2 μ)
    (hn_var : ∀ k, ∫ ω, ‖gradOracle (k + 1) (transportPoint α (x k ω) (x (k + 1) ω)) ω -
        gradient f (transportPoint α (x k ω) (x (k + 1) ω))‖ ^ (2 : ℕ) ∂μ ≤ σ_g ^ (2 : ℕ))
    (t : ℕ) :
    ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤
      Real.sqrt 3 *
        ((1 - α) ^ ((3 : ℝ) * (t : ℝ) / 2) * σ_g0 ^ ((3 : ℝ) / 2) +
          (1 - α) ^ ((3 : ℝ) / 2) * L ^ ((3 : ℝ) / 2) / α ^ (2 : ℕ) *
            ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) *
              ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ) ∂μ +
          α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2)) := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  let nSeq := fun k ω ↦ gradOracle (k + 1) (transportPoint α (x k ω) (x (k + 1) ω)) ω -
    gradient f (transportPoint α (x k ω) (x (k + 1) ω))
  have hS_L2 : MemLp (weightedNoiseSum (fun k _ ↦ (1 - α) ^ (t - 1 - k)) nSeq t) 2 μ :=
    memLp_weightedNoiseSum (fun k ↦ (hn_L2 k).const_smul ((1 - α) ^ (t - 1 - k))) t
  have hS_int : Integrable (fun ω ↦ ‖∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) •
      nSeq k ω‖ ^ ((3 : ℝ) / 2)) μ := by
    simpa only [weightedNoiseSum_def] using integrable_norm_rpow_three_halves_of_memLp hS_L2
  have hint_le := integral_le_add3_of_nonneg
    (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (fun ω ↦ (it_grad_error_rpow_pointwise_le hα0 hα1 hf hg t ω).trans_eq (by ring))
    (hn0_int.const_mul (Real.sqrt 3 * (1 - α) ^ ((3 : ℝ) * (t : ℝ) / 2)))
    ((integrable_fun_sum _ fun k _ ↦ (hr_int k).const_mul _).const_mul
      (Real.sqrt 3 * ((1 - α) ^ ((3 : ℝ) / 2) * L ^ ((3 : ℝ) / 2) / α ^ (2 : ℕ))))
    (hS_int.const_mul (Real.sqrt 3 * α ^ ((3 : ℝ) / 2)))
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    integral_fun_sum _ fun k _ ↦ (hr_int k).const_mul _] at hint_le
  simp_rw [integral_const_mul] at hint_le
  have hnoise_raw := integral_norm_weighted_martingale_sum_rpow_three_halves_le hn hn_L2 hn_var hσ
    (fun k ↦ (1 - α) ^ (t - 1 - k)) t
  have hw_sq_le : ∑ k ∈ Finset.range t, ((1 - α) ^ (t - 1 - k)) ^ (2 : ℕ) ≤ 1 / α := by
    have hrefl : ∑ k ∈ Finset.range t, ((1 - α) ^ (t - 1 - k)) ^ (2 : ℕ) =
        ∑ i ∈ Finset.range t, (1 - α) ^ (2 * i) := by
      rw [sum_range_rev (fun m _ ↦ ((1 - α) ^ m) ^ (2 : ℕ)) t]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm]
    rw [hrefl]; exact geom_sum_one_sub_sq_le_inv hα0 hα1 t
  have hnoise_bound : α ^ ((3 : ℝ) / 2) * ∫ ω, ‖∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) •
      nSeq k ω‖ ^ ((3 : ℝ) / 2) ∂μ ≤ α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) := by
    have hw_rpow : (∑ k ∈ Finset.range t, ((1 - α) ^ (t - 1 - k)) ^ (2 : ℕ)) ^ ((3 : ℝ) / 4) ≤
        (1 / α) ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hw_sq_le (by norm_num)
    have hα_cancel : α ^ ((3 : ℝ) / 2) * (1 / α) ^ ((3 : ℝ) / 4) = α ^ ((3 : ℝ) / 4) := by
      rw [one_div, Real.inv_rpow hα0.le, mul_inv_eq_iff_eq_mul₀ (Real.rpow_pos_of_pos hα0 _).ne',
        ← Real.rpow_add hα0]; norm_num
    calc α ^ ((3 : ℝ) / 2) * ∫ ω, ‖∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) •
          nSeq k ω‖ ^ ((3 : ℝ) / 2) ∂μ
        ≤ α ^ ((3 : ℝ) / 2) * ((1 / α) ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left
            (hnoise_raw.trans (mul_le_mul_of_nonneg_right hw_rpow (Real.rpow_nonneg hσ _)))
            (Real.rpow_nonneg hα0.le _)
      _ = α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) := by rw [← mul_assoc, hα_cancel]
  have h0_bound := mul_le_mul_of_nonneg_left hn0_bound
    (mul_nonneg (Real.sqrt_nonneg 3) (Real.rpow_nonneg h1α ((3 : ℝ) * (t : ℝ) / 2)))
  have hnoise_sqrt := mul_le_mul_of_nonneg_left hnoise_bound (Real.sqrt_nonneg 3)
  rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  linarith [hint_le, h0_bound, hnoise_sqrt]

/-- Time-averaged `3 / 2`-moment bound for Implicit-Transport (IT) gradient momentum (`T ≥ 1`). -/
theorem it_grad_momentum_bound {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {L σ_g0 σ_g : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hσ0 : 0 ≤ σ_g0) (hσ : 0 ≤ σ_g)
    (hf : TauCeti.HasLipschitzHessian L f) (hg : IsITGradMomentum α x g gradOracle)
    (hn0_int : Integrable (fun ω ↦ ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2)) μ)
    (hn0_bound : ∫ ω, ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤ σ_g0 ^ ((3 : ℝ) / 2))
    (hr_int : ∀ k, Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ)) μ)
    (hn : IsMartingaleDifference
      (fun k ω ↦ gradOracle (k + 1) (transportPoint α (x k ω) (x (k + 1) ω)) ω -
        gradient f (transportPoint α (x k ω) (x (k + 1) ω))) ℱ μ)
    (hn_L2 : ∀ k, MemLp
      (fun ω ↦ gradOracle (k + 1) (transportPoint α (x k ω) (x (k + 1) ω)) ω -
        gradient f (transportPoint α (x k ω) (x (k + 1) ω))) 2 μ)
    (hn_var : ∀ k, ∫ ω, ‖gradOracle (k + 1) (transportPoint α (x k ω) (x (k + 1) ω)) ω -
        gradient f (transportPoint α (x k ω) (x (k + 1) ω))‖ ^ (2 : ℕ) ∂μ ≤ σ_g ^ (2 : ℕ))
    {T : ℕ} (hT : 1 ≤ T) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤
      3 / (α * (T : ℝ)) * σ_g0 ^ ((3 : ℝ) / 2) +
        Real.sqrt 3 * α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) +
        Real.sqrt 3 * (1 - α) ^ ((3 : ℝ) / 2) * L ^ ((3 : ℝ) / 2) / α ^ (3 : ℕ) *
          ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hL : 0 ≤ L := hf.nonneg
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hsplit : ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ =
      (∫ ω, ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2) ∂μ) +
        ∑ t ∈ Finset.Ico 1 T, ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hT,
      Nat.Ico_zero_eq_range, Finset.sum_range_one]
  have hIco_le : ∑ t ∈ Finset.Ico 1 T, ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤
      Real.sqrt 3 * (((1 - α) / α) * σ_g0 ^ ((3 : ℝ) / 2)) +
        Real.sqrt 3 * ((1 - α) ^ ((3 : ℝ) / 2) * L ^ ((3 : ℝ) / 2) / α ^ (3 : ℕ) *
          (∑ t ∈ Finset.range T, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ)) +
        Real.sqrt 3 * ((T : ℝ) * (α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2))) := by
    have hstep_sum := Finset.sum_le_sum fun t (_ : t ∈ Finset.Ico 1 T) ↦
      it_grad_momentum_step_bound hα0 hα1 hσ hf hg hn0_int hn0_bound hr_int hn hn_L2 hn_var t
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum] at hstep_sum
    have h1 := mul_le_mul_of_nonneg_right
      (geom_sum_Ico_one_sub_rpow_three_halves_le hα0 hα1 T)
      (Real.rpow_nonneg hσ0 ((3 : ℝ) / 2))
    have h2_eq : ∑ t ∈ Finset.Ico 1 T, ∑ k ∈ Finset.range t,
        (1 - α) ^ (t - 1 - k) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ) ∂μ =
        ∑ t ∈ Finset.range T, ∑ k ∈ Finset.range t,
          (1 - α) ^ (t - 1 - k) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ) ∂μ := by
      rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hT,
        Nat.Ico_zero_eq_range, Finset.sum_range_one, Finset.sum_range_zero, zero_add]
    have h2 := (h2_eq ▸ mul_le_mul_of_nonneg_left
      (sum_geom_rev_le hα0 hα1 (fun _ ↦ integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3) T)
      (show 0 ≤ (1 - α) ^ ((3 : ℝ) / 2) * L ^ ((3 : ℝ) / 2) / α ^ (2 : ℕ) by positivity)).trans_eq
      (show (1 - α) ^ ((3 : ℝ) / 2) * L ^ ((3 : ℝ) / 2) / α ^ (2 : ℕ) *
          ((1 / α) * ∑ s ∈ Finset.range T, ∫ ω, ‖x (s + 1) ω - x s ω‖ ^ (3 : ℕ) ∂μ) =
        (1 - α) ^ ((3 : ℝ) / 2) * L ^ ((3 : ℝ) / 2) / α ^ (3 : ℕ) *
          ∑ s ∈ Finset.range T, ∫ ω, ‖x (s + 1) ω - x s ω‖ ^ (3 : ℕ) ∂μ by ring)
    have h3 : ∑ _t ∈ Finset.Ico 1 T, α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) ≤
        (T : ℝ) * (α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2)) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le T 1) (by positivity)
    have hinner :
        (∑ t ∈ Finset.Ico 1 T, (1 - α) ^ ((3 : ℝ) * (t : ℝ) / 2)) * σ_g0 ^ ((3 : ℝ) / 2) +
          (1 - α) ^ ((3 : ℝ) / 2) * L ^ ((3 : ℝ) / 2) / α ^ (2 : ℕ) *
            ∑ t ∈ Finset.Ico 1 T, ∑ k ∈ Finset.range t,
              (1 - α) ^ (t - 1 - k) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ) ∂μ +
          ∑ _t ∈ Finset.Ico 1 T, α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) ≤
        ((1 - α) / α) * σ_g0 ^ ((3 : ℝ) / 2) +
          (1 - α) ^ ((3 : ℝ) / 2) * L ^ ((3 : ℝ) / 2) / α ^ (3 : ℕ) *
            ∑ t ∈ Finset.range T, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ +
          (T : ℝ) * (α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2)) := by linarith [h1, h2, h3]
    exact hstep_sum.trans
      ((mul_le_mul_of_nonneg_left hinner (Real.sqrt_nonneg 3)).trans_eq (by ring))
  have hsqrt3_le : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  have hinit_coef : 1 + Real.sqrt 3 * ((1 - α) / α) ≤ 3 / α := by
    rw [le_div_iff₀ hα0]
    have hcancel : Real.sqrt 3 * ((1 - α) / α) * α = Real.sqrt 3 * (1 - α) := by
      field_simp [hα0.ne']
    nlinarith [hsqrt3_le, Real.sqrt_nonneg 3]
  have hinit : (1 / (T : ℝ)) * σ_g0 ^ ((3 : ℝ) / 2) +
      (1 / (T : ℝ)) * (Real.sqrt 3 * (((1 - α) / α) * σ_g0 ^ ((3 : ℝ) / 2))) ≤
      3 / (α * (T : ℝ)) * σ_g0 ^ ((3 : ℝ) / 2) := by
    have hle := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hinit_coef (Real.rpow_nonneg hσ0 ((3 : ℝ) / 2)))
      (show 0 ≤ 1 / (T : ℝ) by positivity)
    linarith [hle,
      show (1 / (T : ℝ)) * ((1 + Real.sqrt 3 * ((1 - α) / α)) * σ_g0 ^ ((3 : ℝ) / 2)) =
        (1 / (T : ℝ)) * σ_g0 ^ ((3 : ℝ) / 2) +
          (1 / (T : ℝ)) * (Real.sqrt 3 * (((1 - α) / α) * σ_g0 ^ ((3 : ℝ) / 2))) by ring,
      show (1 / (T : ℝ)) * (3 / α * σ_g0 ^ ((3 : ℝ) / 2)) =
        3 / (α * (T : ℝ)) * σ_g0 ^ ((3 : ℝ) / 2) by ring]
  rw [hsplit, mul_add]
  have hcomb1 := mul_le_mul_of_nonneg_left hn0_bound (show 0 ≤ 1 / (T : ℝ) by positivity)
  have hcomb2 := (mul_le_mul_of_nonneg_left hIco_le (show 0 ≤ 1 / (T : ℝ) by positivity)).trans_eq
    (show (1 / (T : ℝ)) *
        (Real.sqrt 3 * (((1 - α) / α) * σ_g0 ^ ((3 : ℝ) / 2)) +
          Real.sqrt 3 * ((1 - α) ^ ((3 : ℝ) / 2) * L ^ ((3 : ℝ) / 2) / α ^ (3 : ℕ) *
            (∑ t ∈ Finset.range T, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ)) +
          Real.sqrt 3 * ((T : ℝ) * (α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2)))) =
      (1 / (T : ℝ)) * (Real.sqrt 3 * (((1 - α) / α) * σ_g0 ^ ((3 : ℝ) / 2))) +
        Real.sqrt 3 * (1 - α) ^ ((3 : ℝ) / 2) * L ^ ((3 : ℝ) / 2) / α ^ (3 : ℕ) *
          ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ) +
        Real.sqrt 3 * α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) by
      field_simp [hT_pos.ne'])
  linarith [hcomb1, hcomb2, hinit]

end ITGradMomentumBounds

/-! ### 4. Heavy-Ball (HB) Hessian Momentum Bound -/

section HBHessMomentumBounds

variable {d : ℕ} {Ω : Type*} {β : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
  {hessOracle : ℕ → EuclideanSpace ℝ (Fin d) → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- One-step error recursion for Heavy-Ball (HB) Hessian momentum. -/
theorem hb_hess_error_rec (hH : IsHBHessMomentum β x H hessOracle) (t : ℕ) (ω : Ω) :
    H (t + 1) ω - hessianMatrix f (x (t + 1) ω) =
      (1 - β) • (H t ω - hessianMatrix f (x t ω)) +
        (1 - β) • hessDiff f (x t ω) (x (t + 1) ω) +
        β • (hessOracle (t + 1) (x (t + 1) ω) ω - hessianMatrix f (x (t + 1) ω)) := by
  rw [(isHBHessMomentum_iff β x H hessOracle).mp hH |>.2 t ω, hessDiff_def]
  simp only [smul_sub]
  have h1 : (1 - β) • hessianMatrix f (x (t + 1) ω) + β • hessianMatrix f (x (t + 1) ω) =
      hessianMatrix f (x (t + 1) ω) := by rw [← add_smul, sub_add_cancel, one_smul]
  nth_rw 1 [← h1]; abel

/-- Unrolled error formula for Heavy-Ball (HB) Hessian momentum. -/
theorem hb_hess_error_unroll (hH : IsHBHessMomentum β x H hessOracle) (t : ℕ) (ω : Ω) :
    H t ω - hessianMatrix f (x t ω) =
      (1 - β) ^ t • (H 0 ω - hessianMatrix f (x 0 ω)) +
        (1 - β) • ∑ k ∈ Finset.range t, (1 - β) ^ (t - 1 - k) • hessDiff f (x k ω) (x (k + 1) ω) +
        β • ∑ k ∈ Finset.range t, (1 - β) ^ (t - 1 - k) •
          (hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω)) := by
  have hunroll := unroll_linear_rec (1 - β) β (fun s ↦ H s ω - hessianMatrix f (x s ω))
    (fun k ↦ (1 - β) • hessDiff f (x k ω) (x (k + 1) ω))
    (fun k ↦ hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω))
    (fun s ↦ hb_hess_error_rec hH s ω) t
  rw [hunroll]
  congr 1; congr 1
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦
    smul_comm ((1 - β) ^ (t - 1 - k)) (1 - β) (hessDiff f (x k ω) (x (k + 1) ω))

private lemma hb_hess_error_cube_pointwise_le {L : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hf : TauCeti.HasLipschitzHessian L f) (hH : IsHBHessMomentum β x H hessOracle)
    (t : ℕ) (ω : Ω) :
    ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) ≤
      9 * (1 - β) ^ (3 * t) * ‖H 0 ω - hessianMatrix f (x 0 ω)‖ ^ (3 : ℕ) +
        9 * (1 - β) * L ^ (3 : ℕ) / β ^ (2 : ℕ) *
          ∑ k ∈ Finset.range t, (1 - β) ^ (t - 1 - k) * ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ) +
        9 * β ^ (3 : ℕ) *
          ‖∑ k ∈ Finset.range t, (1 - β) ^ (t - 1 - k) •
            (hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω))‖ ^ (3 : ℕ) := by
  have hL : 0 ≤ L := hf.nonneg
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  set err0 : ℝ := ‖H 0 ω - hessianMatrix f (x 0 ω)‖
  set S_diff : Matrix (Fin d) (Fin d) ℝ :=
    ∑ k ∈ Finset.range t, (1 - β) ^ (t - 1 - k) • hessDiff f (x k ω) (x (k + 1) ω)
  set S_noise : Matrix (Fin d) (Fin d) ℝ :=
    ∑ k ∈ Finset.range t, (1 - β) ^ (t - 1 - k) •
      (hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω))
  have hdiff_norm : ‖S_diff‖ ≤
      L * ∑ k ∈ Finset.range t, (1 - β) ^ (t - 1 - k) * ‖x (k + 1) ω - x k ω‖ := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg h1β _)]
    have hk : ‖hessDiff f (x k ω) (x (k + 1) ω)‖ ≤ L * ‖x (k + 1) ω - x k ω‖ := by
      simpa only [norm_sub_rev] using norm_hessDiff_le hf (x k ω) (x (k + 1) ω)
    calc (1 - β) ^ (t - 1 - k) * ‖hessDiff f (x k ω) (x (k + 1) ω)‖
        ≤ (1 - β) ^ (t - 1 - k) * (L * ‖x (k + 1) ω - x k ω‖) :=
          mul_le_mul_of_nonneg_left hk (pow_nonneg h1β _)
      _ = L * ((1 - β) ^ (t - 1 - k) * ‖x (k + 1) ω - x k ω‖) := by ring
  have hnorm_le : ‖H t ω - hessianMatrix f (x t ω)‖ ≤
      (1 - β) ^ t * err0 +
        (1 - β) * L * (∑ k ∈ Finset.range t, (1 - β) ^ (t - 1 - k) * ‖x (k + 1) ω - x k ω‖) +
        β * ‖S_noise‖ := by
    have hunroll : H t ω - hessianMatrix f (x t ω) =
        (1 - β) ^ t • (H 0 ω - hessianMatrix f (x 0 ω)) + (1 - β) • S_diff + β • S_noise :=
      hb_hess_error_unroll hH t ω
    have htri :=
      norm_add_three_le ((1 - β) ^ t • (H 0 ω - hessianMatrix f (x 0 ω))) ((1 - β) • S_diff)
        (β • S_noise)
    rw [hunroll]
    rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg h1β t),
      Real.norm_of_nonneg h1β, Real.norm_of_nonneg hβ0.le] at htri
    linarith [mul_le_mul_of_nonneg_left hdiff_norm h1β]
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range t, (1 - β) ^ (t - 1 - k) * ‖x (k + 1) ω - x k ω‖ :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg h1β _) (norm_nonneg _)
  have hcube1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 3
  have hcube2 := add_three_pow_three_le
    (mul_nonneg (pow_nonneg h1β t) (norm_nonneg (H 0 ω - hessianMatrix f (x 0 ω))))
    (mul_nonneg (mul_nonneg h1β hL) hsum_nn) (mul_nonneg hβ0.le (norm_nonneg S_noise))
  have ht1 : ((1 - β) ^ t * err0) ^ (3 : ℕ) = (1 - β) ^ (3 * t) * err0 ^ (3 : ℕ) := by
    rw [mul_pow, ← pow_mul, mul_comm t 3]
  have ht2 : ((1 - β) * L *
      ∑ k ∈ Finset.range t, (1 - β) ^ (t - 1 - k) * ‖x (k + 1) ω - x k ω‖) ^ (3 : ℕ) ≤
      (1 - β) * L ^ (3 : ℕ) / β ^ (2 : ℕ) *
        ∑ k ∈ Finset.range t, (1 - β) ^ (t - 1 - k) * ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ) := by
    have hrefl_in := sum_range_rev (fun m n ↦ (1 - β) ^ m * ‖x (n + 1) ω - x n ω‖) t
    have hrefl_out :=
      (sum_range_rev (fun m n ↦ (1 - β) ^ m * ‖x (n + 1) ω - x n ω‖ ^ (3 : ℕ)) t).symm
    have hj := pow_three_weighted_geom_sum_le hβ0 hβ1
      (fun i ↦ norm_nonneg (x (t - 1 - i + 1) ω - x (t - 1 - i) ω)) t
    have h1β_cube : (1 - β) ^ (3 : ℕ) ≤ 1 - β := by
      calc (1 - β) ^ (3 : ℕ) = (1 - β) * (1 - β) ^ (2 : ℕ) := by ring
        _ ≤ (1 - β) * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ h1β (by linarith)) h1β
        _ = 1 - β := mul_one _
    rw [mul_pow, mul_pow, hrefl_in]
    calc (1 - β) ^ (3 : ℕ) * L ^ (3 : ℕ) *
          (∑ i ∈ Finset.range t,
            (1 - β) ^ i * ‖x (t - 1 - i + 1) ω - x (t - 1 - i) ω‖) ^ (3 : ℕ)
        ≤ (1 - β) * L ^ (3 : ℕ) *
            ((1 / β ^ (2 : ℕ)) * ∑ k ∈ Finset.range t,
              (1 - β) ^ (t - 1 - k) * ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ)) := by
          rw [← hrefl_out]
          exact mul_le_mul (mul_le_mul_of_nonneg_right h1β_cube (pow_nonneg hL 3)) hj
            (pow_nonneg (Finset.sum_nonneg fun i _ ↦
              mul_nonneg (pow_nonneg h1β i) (norm_nonneg _)) 3) (mul_nonneg h1β (pow_nonneg hL 3))
      _ = (1 - β) * L ^ (3 : ℕ) / β ^ (2 : ℕ) *
            ∑ k ∈ Finset.range t, (1 - β) ^ (t - 1 - k) * ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ) := by
          ring
  have ht3 : (β * ‖S_noise‖) ^ (3 : ℕ) = β ^ (3 : ℕ) * ‖S_noise‖ ^ (3 : ℕ) := mul_pow _ _ 3
  have ht2' : 9 * ((1 - β) * L *
      ∑ k ∈ Finset.range t, (1 - β) ^ (t - 1 - k) * ‖x (k + 1) ω - x k ω‖) ^ (3 : ℕ) ≤
      9 * (1 - β) * L ^ (3 : ℕ) / β ^ (2 : ℕ) *
        ∑ k ∈ Finset.range t, (1 - β) ^ (t - 1 - k) * ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ) :=
    (mul_le_mul_of_nonneg_left ht2 (by norm_num)).trans_eq (by ring)
  refine hcube1.trans (hcube2.trans ?_)
  rw [ht1, ht3, mul_add, mul_add, ← mul_assoc, ← mul_assoc]
  linarith [ht2']

/-- Integrability of `‖H t ω - ∇²f(x t ω)‖^3` for HB Hessian momentum iterates. -/
theorem integrable_norm_hb_hess_error_cube {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {L δ_h : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hf : TauCeti.HasLipschitzHessian L f) (hH : IsHBHessMomentum β x H hessOracle)
    (hx_meas : ∀ s, AEStronglyMeasurable (x s) μ) (hH0_meas : AEStronglyMeasurable (H 0) μ)
    (hN0_int : Integrable (fun ω ↦ ‖H 0 ω - hessianMatrix f (x 0 ω)‖ ^ (3 : ℕ)) μ)
    (hr_int : ∀ k, Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ)) μ)
    (hN_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω)))
    (hN_bdd : ∀ k, ∀ᵐ ω ∂μ,
      ‖hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω)‖ ≤ δ_h)
    (t : ℕ) :
    Integrable (fun ω ↦ ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ)) μ := by
  have hH_lip : LipschitzWith ⟨L, hf.nonneg⟩ (hessianMatrix f) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact norm_hessianMatrix_sub_le_of_hasLipschitzHessian hf a b
  have hH_cont : Continuous (hessianMatrix f) := hH_lip.continuous
  let NSeq := fun k ω ↦ hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω)
  have hH_meas : ∀ s, AEStronglyMeasurable (H s) μ := by
    intro s; induction s with
    | zero => exact hH0_meas
    | succ k ih =>
      have horacle : AEStronglyMeasurable (fun ω ↦ hessOracle (k + 1) (x (k + 1) ω) ω) μ := by
        have hN_m : AEStronglyMeasurable (NSeq k) μ :=
          ((hN_meas k).mono (ℱ.le (k + 1))).aestronglyMeasurable
        convert hN_m.add (hH_cont.comp_aestronglyMeasurable (hx_meas (k + 1))) using 1
        ext1 ω; dsimp [NSeq]; exact (sub_add_cancel _ _).symm
      have hstep : H (k + 1) = fun ω ↦
          (1 - β) • H k ω + β • hessOracle (k + 1) (x (k + 1) ω) ω := by
        ext1 ω; exact ((isHBHessMomentum_iff β x H hessOracle).mp hH).2 k ω
      rw [hstep]; exact (ih.const_smul (1 - β)).add (horacle.const_smul β)
  have herr_meas :=
    ((hH_meas t).sub (hH_cont.comp_aestronglyMeasurable (hx_meas t))).norm.pow 3
  have hS_meas : StronglyMeasurable
      (fun ω ↦ ∑ k ∈ Finset.range t, (1 - β) ^ (t - 1 - k) • NSeq k ω) := by
    rw [show (fun ω ↦ ∑ k ∈ Finset.range t, (1 - β) ^ (t - 1 - k) • NSeq k ω) =
        ∑ k ∈ Finset.range t, ((1 - β) ^ (t - 1 - k)) • NSeq k by
      ext1 ω; simp only [Finset.sum_apply, Pi.smul_apply]]
    exact Finset.stronglyMeasurable_sum _ fun k _ ↦
      ((hN_meas k).mono (ℱ.le (k + 1))).const_smul ((1 - β) ^ (t - 1 - k))
  have hS_int : Integrable
      (fun ω ↦ ‖∑ k ∈ Finset.range t, (1 - β) ^ (t - 1 - k) • NSeq k ω‖ ^ (3 : ℕ)) μ := by
    refine Integrable.of_bound (hS_meas.norm.pow 3).aestronglyMeasurable
      (((t : ℝ) * max δ_h 0) ^ (3 : ℕ)) ?_
    filter_upwards [ae_all_iff.mpr hN_bdd] with ω hNb
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 3
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ max δ_h 0) fun k _ ↦ ?_).trans_eq ?_)
    · rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hβ1) _)]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (sub_nonneg.mpr hβ1) (by linarith))).trans ((hNb k).trans (le_max_left _ _))
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hdom : Integrable (fun ω ↦
      9 * (1 - β) ^ (3 * t) * ‖H 0 ω - hessianMatrix f (x 0 ω)‖ ^ (3 : ℕ) +
        9 * (1 - β) * L ^ (3 : ℕ) / β ^ (2 : ℕ) *
          ∑ k ∈ Finset.range t, (1 - β) ^ (t - 1 - k) * ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ) +
        9 * β ^ (3 : ℕ) *
          ‖∑ k ∈ Finset.range t, (1 - β) ^ (t - 1 - k) • NSeq k ω‖ ^ (3 : ℕ)) μ :=
    ((hN0_int.const_mul _).add ((integrable_fun_sum _ fun k _ ↦
      (hr_int k).const_mul _).const_mul _)).add (hS_int.const_mul _)
  refine hdom.mono' herr_meas (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
  exact hb_hess_error_cube_pointwise_le hβ0 hβ1 hf hH t ω

/-- Single-step cubic-moment bound for HB Hessian momentum. -/
theorem hb_hess_momentum_step_bound {m0 : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {L σ_h0 σ_h δ_h : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hσ : 0 ≤ σ_h) (hδ : 0 ≤ δ_h)
    (hf : TauCeti.HasLipschitzHessian L f) (hH : IsHBHessMomentum β x H hessOracle)
    (hN0_int : Integrable (fun ω ↦ ‖H 0 ω - hessianMatrix f (x 0 ω)‖ ^ (3 : ℕ)) μ)
    (hN0_cube : ∫ ω, ‖H 0 ω - hessianMatrix f (x 0 ω)‖ ^ (3 : ℕ) ∂μ ≤ σ_h0 ^ (3 : ℕ))
    (hr_int : ∀ k, Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ)) μ)
    (hN_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω)))
    (hN_symm : ∀ k, ∀ᵐ ω ∂μ,
      (hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω)).IsSymm)
    (hN_mean : ∀ k,
      μ[fun ω ↦ hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω) | ℱ k] =ᵐ[μ] 0)
    (hN_var : ∀ k, ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ (hessOracle (k + 1) (x (k + 1) ω') ω' -
        hessianMatrix f (x (k + 1) ω')) ^ (2 : ℕ) | ℱ k] ω ≤
        σ_h ^ (2 : ℕ) • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hN_bdd : ∀ k, ∀ᵐ ω ∂μ,
      ‖hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω)‖ ≤ δ_h)
    (t : ℕ) :
    ∫ ω, ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) ∂μ ≤
      9 * (1 - β) ^ (3 * t) * σ_h0 ^ (3 : ℕ) +
        β ^ ((3 : ℝ) / 2) * hessEffCubeVar d σ_h δ_h β +
        9 * (1 - β) * L ^ (3 : ℕ) / β ^ (2 : ℕ) *
          ∑ k ∈ Finset.range t, (1 - β) ^ (t - 1 - k) *
            ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ) ∂μ := by
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  let NSeq := fun k ω ↦ hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω)
  let c : ℕ → ℝ := fun k ↦ (1 - β) ^ (t - 1 - k)
  let D : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ := fun k ω ↦ c k • NSeq k ω
  have hc_nn : ∀ k, 0 ≤ c k := fun k ↦ pow_nonneg h1β _
  have hc_le_one : ∀ k, c k ≤ 1 := fun k ↦ pow_le_one₀ h1β (by linarith)
  have hD_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (D k) := fun k ↦ (hN_meas k).const_smul (c k)
  have hD_symm : ∀ k, ∀ᵐ ω ∂μ, (D k ω).IsSymm := fun k ↦ by
    filter_upwards [hN_symm k] with ω hω; exact hω.smul (c k)
  have hD_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖D k ω‖ ≤ δ_h := fun k ↦ by
    filter_upwards [hN_bdd k] with ω hω
    rw [norm_smul, Real.norm_of_nonneg (hc_nn k)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc_le_one k)).trans hω
  have hD_mean : ∀ k, μ[D k | ℱ k] =ᵐ[μ] 0 := fun k ↦ by
    filter_upwards [condExp_smul (c k) (NSeq k) (ℱ k), hN_mean k] with ω hce hm
    change μ[c k • NSeq k | ℱ k] ω = 0
    rw [hce, Pi.smul_apply, hm, Pi.zero_apply, smul_zero]
  have hc_sq_sum : ∑ k ∈ Finset.range t, (c k) ^ (2 : ℕ) ≤ 1 / β := by
    have hrefl : ∑ k ∈ Finset.range t, (c k) ^ (2 : ℕ) =
        ∑ i ∈ Finset.range t, (1 - β) ^ (2 * i) := by
      rw [sum_range_rev (fun m _ ↦ ((1 - β) ^ m) ^ (2 : ℕ)) t]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm]
    rw [hrefl]; exact geom_sum_one_sub_sq_le_inv hβ0 hβ1 t
  have hW : ∀ᵐ ω ∂μ, matrixPredictableQuadVar D ℱ μ t ω ≤
      (σ_h ^ (2 : ℕ) / β) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    filter_upwards [ae_quadVar_weighted_le hN_var c t] with ω hω
    refine hω.trans ?_
    have hle : (∑ k ∈ Finset.range t, (c k) ^ (2 : ℕ)) * σ_h ^ (2 : ℕ) ≤ σ_h ^ (2 : ℕ) / β := by
      calc (∑ k ∈ Finset.range t, (c k) ^ (2 : ℕ)) * σ_h ^ (2 : ℕ)
          ≤ (1 / β) * σ_h ^ (2 : ℕ) := mul_le_mul_of_nonneg_right hc_sq_sum (sq_nonneg σ_h)
        _ = σ_h ^ (2 : ℕ) / β := one_div_mul_eq_div _ _
    rw [Matrix.le_iff, ← sub_smul]
    exact posSemidef_smul_real Matrix.PosSemidef.one (sub_nonneg.mpr hle)
  have hr_d : 2 * Real.log (Fintype.card (Fin d) : ℝ) ≤ hessDimFactor d := by
    rw [Fintype.card_fin]; exact two_mul_log_le_hessDimFactor d
  have hfreed := MeasureTheory.integral_norm_sum_cube_le_of_matrixFreedman hD_meas hD_symm hδ
    hD_bdd hD_mean t (div_nonneg (sq_nonneg σ_h) hβ0.le) hW (three_le_hessDimFactor d) hr_d
  have hS_meas : StronglyMeasurable (fun ω ↦ ∑ k ∈ Finset.range t, D k ω) := by
    rw [show (fun ω ↦ ∑ k ∈ Finset.range t, D k ω) = ∑ k ∈ Finset.range t, D k by
      ext1 ω; simp only [Finset.sum_apply]]
    exact Finset.stronglyMeasurable_sum _ fun k _ ↦ (hD_meas k).mono (ℱ.le (k + 1))
  have hS_int : Integrable (fun ω ↦ ‖∑ k ∈ Finset.range t, D k ω‖ ^ (3 : ℕ)) μ := by
    refine Integrable.of_bound (hS_meas.norm.pow 3).aestronglyMeasurable
      (((t : ℝ) * δ_h) ^ (3 : ℕ)) ?_
    filter_upwards [ae_all_iff.mpr hD_bdd] with ω hDb
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 3
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ hDb k).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hint_le := integral_le_add3_of_nonneg
    (fun _ ↦ pow_nonneg (norm_nonneg _) 3)
    (fun ω ↦ hb_hess_error_cube_pointwise_le hβ0 hβ1 hf hH t ω)
    (hN0_int.const_mul (9 * (1 - β) ^ (3 * t)))
    ((integrable_fun_sum _ fun k _ ↦ (hr_int k).const_mul _).const_mul
      (9 * (1 - β) * L ^ (3 : ℕ) / β ^ (2 : ℕ)))
    (hS_int.const_mul (9 * β ^ (3 : ℕ)))
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    integral_fun_sum _ fun k _ ↦ (hr_int k).const_mul _] at hint_le
  simp_rw [integral_const_mul] at hint_le
  have hr_pos : 0 < hessDimFactor d := hessDimFactor_pos d
  have hβ_cube_eq : β ^ ((3 : ℝ) / 2) * β ^ ((3 : ℝ) / 2) = β ^ (3 : ℕ) := by
    rw [← Real.rpow_add hβ0]; norm_num
  have hσ_cube : (σ_h ^ (2 : ℕ)) ^ ((3 : ℝ) / 2) = σ_h ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast σ_h 2, ← Real.rpow_mul hσ]; norm_num
  have hnoise_alg : 9 * β ^ (3 : ℕ) *
      (16 * ((σ_h ^ (2 : ℕ) / β) * hessDimFactor d) ^ ((3 : ℝ) / 2) +
        (512 / 9 : ℝ) * (δ_h * hessDimFactor d) ^ (3 : ℕ)) =
      β ^ ((3 : ℝ) / 2) * hessEffCubeVar d σ_h δ_h β := by
    rw [hessEffCubeVar_def, Real.mul_rpow (div_nonneg (sq_nonneg σ_h) hβ0.le) hr_pos.le,
      Real.div_rpow (sq_nonneg σ_h) hβ0.le, hσ_cube, ← hβ_cube_eq]
    have hβ_rpow_ne : β ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hβ0 _).ne'
    field_simp [hβ_rpow_ne]; ring
  have hnoise_le : 9 * β ^ (3 : ℕ) * ∫ ω, ‖∑ k ∈ Finset.range t, D k ω‖ ^ (3 : ℕ) ∂μ ≤
      β ^ ((3 : ℝ) / 2) * hessEffCubeVar d σ_h δ_h β :=
    (mul_le_mul_of_nonneg_left hfreed (by positivity)).trans_eq hnoise_alg
  have h0_le : 9 * (1 - β) ^ (3 * t) * ∫ ω, ‖H 0 ω - hessianMatrix f (x 0 ω)‖ ^ (3 : ℕ) ∂μ ≤
      9 * (1 - β) ^ (3 * t) * σ_h0 ^ (3 : ℕ) :=
    mul_le_mul_of_nonneg_left hN0_cube (by positivity)
  linarith [hint_le, h0_le, hnoise_le]

/-- Time-averaged cubic-moment bound for Heavy-Ball (HB) Hessian momentum (`T ≥ 1`). -/
theorem hb_hess_momentum_bound {m0 : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {L σ_h0 σ_h δ_h : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hσ0 : 0 ≤ σ_h0) (hσ : 0 ≤ σ_h) (hδ : 0 ≤ δ_h)
    (hf : TauCeti.HasLipschitzHessian L f) (hH : IsHBHessMomentum β x H hessOracle)
    (hN0_int : Integrable (fun ω ↦ ‖H 0 ω - hessianMatrix f (x 0 ω)‖ ^ (3 : ℕ)) μ)
    (hN0_cube : ∫ ω, ‖H 0 ω - hessianMatrix f (x 0 ω)‖ ^ (3 : ℕ) ∂μ ≤ σ_h0 ^ (3 : ℕ))
    (hr_int : ∀ k, Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ)) μ)
    (hN_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω)))
    (hN_symm : ∀ k, ∀ᵐ ω ∂μ,
      (hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω)).IsSymm)
    (hN_mean : ∀ k,
      μ[fun ω ↦ hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω) | ℱ k] =ᵐ[μ] 0)
    (hN_var : ∀ k, ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ (hessOracle (k + 1) (x (k + 1) ω') ω' -
        hessianMatrix f (x (k + 1) ω')) ^ (2 : ℕ) | ℱ k] ω ≤
        σ_h ^ (2 : ℕ) • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hN_bdd : ∀ k, ∀ᵐ ω ∂μ,
      ‖hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω)‖ ≤ δ_h)
    {T : ℕ} (hT : 1 ≤ T) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) ∂μ ≤
      10 / (β * (T : ℝ)) * σ_h0 ^ (3 : ℕ) +
        β ^ ((3 : ℝ) / 2) * hessEffCubeVar d σ_h δ_h β +
        9 * (1 - β) * L ^ (3 : ℕ) / β ^ (3 : ℕ) *
          ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hL : 0 ≤ L := hf.nonneg
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  have heff_nn : 0 ≤ hessEffCubeVar d σ_h δ_h β := hessEffCubeVar_nonneg hσ hδ hβ0.le
  have hsplit : ∑ t ∈ Finset.range T, ∫ ω, ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) ∂μ =
      (∫ ω, ‖H 0 ω - hessianMatrix f (x 0 ω)‖ ^ (3 : ℕ) ∂μ) +
        ∑ t ∈ Finset.Ico 1 T, ∫ ω, ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) ∂μ := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hT,
      Nat.Ico_zero_eq_range, Finset.sum_range_one]
  have hIco_le : ∑ t ∈ Finset.Ico 1 T, ∫ ω, ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) ∂μ ≤
      9 * ((1 - β) / β) * σ_h0 ^ (3 : ℕ) +
        (T : ℝ) * (β ^ ((3 : ℝ) / 2) * hessEffCubeVar d σ_h δ_h β) +
        9 * (1 - β) * L ^ (3 : ℕ) / β ^ (3 : ℕ) *
          ∑ t ∈ Finset.range T, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ := by
    have hstep_sum := Finset.sum_le_sum fun t (_ : t ∈ Finset.Ico 1 T) ↦
      hb_hess_momentum_step_bound hβ0 hβ1 hσ hδ hf hH hN0_int hN0_cube hr_int
        hN_meas hN_symm hN_mean hN_var hN_bdd t
    refine hstep_sum.trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 : ∑ t ∈ Finset.Ico 1 T, 9 * (1 - β) ^ (3 * t) * σ_h0 ^ (3 : ℕ) ≤
        9 * ((1 - β) / β) * σ_h0 ^ (3 : ℕ) := by
      have heq : ∑ t ∈ Finset.Ico 1 T, 9 * (1 - β) ^ (3 * t) * σ_h0 ^ (3 : ℕ) =
          9 * (∑ t ∈ Finset.Ico 1 T, (1 - β) ^ (3 * t)) * σ_h0 ^ (3 : ℕ) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [heq]
      nlinarith [mul_le_mul_of_nonneg_right
        (geom_sum_Ico_one_sub_pow_three_le hβ0 hβ1 T) (pow_nonneg hσ0 3)]
    have h2 : ∑ _t ∈ Finset.Ico 1 T, β ^ ((3 : ℝ) / 2) * hessEffCubeVar d σ_h δ_h β ≤
        (T : ℝ) * (β ^ ((3 : ℝ) / 2) * hessEffCubeVar d σ_h δ_h β) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le T 1) (by positivity)
    have h3_eq : ∑ t ∈ Finset.Ico 1 T,
        (9 * (1 - β) * L ^ (3 : ℕ) / β ^ (2 : ℕ)) * ∑ k ∈ Finset.range t,
          (1 - β) ^ (t - 1 - k) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ) ∂μ =
        (9 * (1 - β) * L ^ (3 : ℕ) / β ^ (2 : ℕ)) *
          ∑ t ∈ Finset.range T, ∑ k ∈ Finset.range t,
            (1 - β) ^ (t - 1 - k) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ) ∂μ := by
      rw [← Finset.mul_sum, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hT,
        Nat.Ico_zero_eq_range, Finset.sum_range_one, Finset.sum_range_zero, zero_add]
    have h3 := (h3_eq ▸ mul_le_mul_of_nonneg_left
      (sum_geom_rev_le hβ0 hβ1 (fun _ ↦ integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3) T)
      (show 0 ≤ 9 * (1 - β) * L ^ (3 : ℕ) / β ^ (2 : ℕ) by positivity)).trans_eq
      (show (9 * (1 - β) * L ^ (3 : ℕ) / β ^ (2 : ℕ)) *
          ((1 / β) * ∑ s ∈ Finset.range T, ∫ ω, ‖x (s + 1) ω - x s ω‖ ^ (3 : ℕ) ∂μ) =
        9 * (1 - β) * L ^ (3 : ℕ) / β ^ (3 : ℕ) *
          ∑ s ∈ Finset.range T, ∫ ω, ‖x (s + 1) ω - x s ω‖ ^ (3 : ℕ) ∂μ by ring)
    linarith [h1, h2, h3]
  have hinit_coef : 1 + 9 * ((1 - β) / β) ≤ 10 / β := by
    rw [le_div_iff₀ hβ0]
    have hcancel : 9 * ((1 - β) / β) * β = 9 * (1 - β) := by field_simp [hβ0.ne']
    linarith
  have hinit : (1 / (T : ℝ)) * σ_h0 ^ (3 : ℕ) +
      (1 / (T : ℝ)) * (9 * ((1 - β) / β) * σ_h0 ^ (3 : ℕ)) ≤
      10 / (β * (T : ℝ)) * σ_h0 ^ (3 : ℕ) := by
    have hle := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hinit_coef (pow_nonneg hσ0 3))
      (show 0 ≤ 1 / (T : ℝ) by positivity)
    linarith [hle,
      show (1 / (T : ℝ)) * ((1 + 9 * ((1 - β) / β)) * σ_h0 ^ (3 : ℕ)) =
        (1 / (T : ℝ)) * σ_h0 ^ (3 : ℕ) +
          (1 / (T : ℝ)) * (9 * ((1 - β) / β) * σ_h0 ^ (3 : ℕ)) by ring,
      show (1 / (T : ℝ)) * (10 / β * σ_h0 ^ (3 : ℕ)) =
        10 / (β * (T : ℝ)) * σ_h0 ^ (3 : ℕ) by ring]
  rw [hsplit, mul_add]
  have hcomb1 := mul_le_mul_of_nonneg_left hN0_cube (show 0 ≤ 1 / (T : ℝ) by positivity)
  have hcomb2 := (mul_le_mul_of_nonneg_left hIco_le (show 0 ≤ 1 / (T : ℝ) by positivity)).trans_eq
    (show (1 / (T : ℝ)) *
        (9 * ((1 - β) / β) * σ_h0 ^ (3 : ℕ) +
          (T : ℝ) * (β ^ ((3 : ℝ) / 2) * hessEffCubeVar d σ_h δ_h β) +
          9 * (1 - β) * L ^ (3 : ℕ) / β ^ (3 : ℕ) *
            ∑ t ∈ Finset.range T, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ) =
      (1 / (T : ℝ)) * (9 * ((1 - β) / β) * σ_h0 ^ (3 : ℕ)) +
        β ^ ((3 : ℝ) / 2) * hessEffCubeVar d σ_h δ_h β +
        9 * (1 - β) * L ^ (3 : ℕ) / β ^ (3 : ℕ) *
          ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ) by
      field_simp [hT_pos.ne'])
  linarith [hcomb1, hcomb2, hinit]

/-- At `β = 1`, HB Hessian momentum coincides with the fresh Hessian oracle at every step. -/
theorem hb_hess_eq_oracle_of_beta_one (hH : IsHBHessMomentum 1 x H hessOracle) (t : ℕ) (ω : Ω) :
    H t ω = hessOracle t (x t ω) ω := by
  rcases (isHBHessMomentum_iff 1 x H hessOracle).mp hH with ⟨h0, hstep⟩
  cases t with
  | zero => exact h0 ω
  | succ s => simpa only [sub_self, zero_smul, one_smul, zero_add] using hstep s ω

/-- Direct `β = 1` cubic-moment bound when each fresh Hessian oracle call has cubic error at most
`σ_h ^ 3`. -/
theorem hb_hess_momentum_bound_beta_one {m0 : MeasurableSpace Ω} {μ : Measure Ω} {σ_h : ℝ}
    (hH : IsHBHessMomentum 1 x H hessOracle)
    (hN_cube : ∀ t, ∫ ω, ‖hessOracle t (x t ω) ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) ∂μ ≤
      σ_h ^ (3 : ℕ))
    {T : ℕ} (hT : 1 ≤ T) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) ∂μ ≤
      σ_h ^ (3 : ℕ) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  simp_rw [hb_hess_eq_oracle_of_beta_one hH]
  calc (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖hessOracle t (x t ω) ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) ∂μ
      ≤ (1 / (T : ℝ)) * ∑ _t ∈ Finset.range T, σ_h ^ (3 : ℕ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hN_cube t) (by positivity)
    _ = σ_h ^ (3 : ℕ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hT_pos.ne']

end HBHessMomentumBounds

end Papers.arxiv_2410_19644

end
