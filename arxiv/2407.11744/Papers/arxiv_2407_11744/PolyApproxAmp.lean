module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Hiroki Sukeno, Shuyu Zhang,
   Tzu-Chieh Wei, "Improved Quantum Power Method and Numerical Integration Using Quantum
   Singular Value Transformation", arXiv:2407.11744, https://arxiv.org/abs/2407.11744. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2407_11744.PolyApprox

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Approximation for Uniform Singular-Value Amplification

This module constructs, completely unconditionally under standard Lean axioms, the odd
amplification polynomial `P` of degree `O((γ / δ) log(γ / ε))` used in `lemma: amp_amp`
(`main.tex:341-357`, Gilyén et al. 2019 Theorem 30).

It uses exact antiderivatives of even Chebyshev polynomials `T_{2j}` to cancel the steepness
factor `k` in the error-function integral, avoiding any `log(1/δ)` dependence inside the
logarithmic factor.

## Main results

* `Papers.arxiv_2407_11744.polyApprox_amp`: for any `γ > 1`, `δ ∈ (0, 1/2)`, `ε ∈ (0, 1/2)`,
  produces an odd polynomial `P` of degree `≤ 1200 * (γ / δ) * log(32 * γ / ε) + 20` with
  `|P(x)| ≤ 1` on `[-1, 1]` and `|P(x) - γ x| ≤ ε γ |x|` for `|x| ≤ (1 - δ) / γ`.
-/

public section

namespace Papers.arxiv_2407_11744

open Polynomial Polynomial.Chebyshev Finset Real MeasureTheory

/-- Exact antiderivative of even Chebyshev polynomials `T_{2j}` (`j ≥ 1`):
`∫_0^u T_{2j}(s) ds = T_{2j+1}(u)/(2(2j+1)) - T_{2j-1}(u)/(2(2j-1))`. -/
private theorem intervalIntegral_chebyshevT_even {j : ℕ} (hj : 1 ≤ j) (u : ℝ) :
    ∫ s in (0 : ℝ)..u, (T ℝ (2 * (j : ℤ))).eval s =
      (T ℝ (2 * (j : ℤ) + 1)).eval u / (2 * (2 * (j : ℝ) + 1)) -
      (T ℝ (2 * (j : ℤ) - 1)).eval u / (2 * (2 * (j : ℝ) - 1)) := by
  let F : ℝ[X] :=
    C ((2 * (2 * (j : ℝ) + 1))⁻¹) * T ℝ (2 * (j : ℤ) + 1) -
    C ((2 * (2 * (j : ℝ) - 1))⁻¹) * T ℝ (2 * (j : ℤ) - 1)
  have hderiv_poly : derivative F = T ℝ (2 * (j : ℤ)) := by
    have h1 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2 * (j : ℝ) - 1) ≠ 0 := by
      have : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
      linarith
    simp only [F, derivative_sub, derivative_C_mul, T_derivative_eq_U]
    have hU := two_mul_T_eq_U_sub_U ℝ (2 * (j : ℤ) - 2)
    have hidx1 : (2 * (j : ℤ) - 2) + 2 = 2 * (j : ℤ) := by omega
    have hidx2 : (2 * (j : ℤ) + 1) - 1 = 2 * (j : ℤ) := by omega
    have hidx3 : (2 * (j : ℤ) - 1) - 1 = 2 * (j : ℤ) - 2 := by omega
    rw [hidx1] at hU
    rw [hidx2, hidx3]
    have hc1 : C ((2 * (2 * (j : ℝ) + 1))⁻¹) * ((2 * (j : ℤ) + 1 : ℤ) : ℝ[X]) = C (1 / 2 : ℝ) := by
      rw [show ((2 * (j : ℤ) + 1 : ℤ) : ℝ[X]) = C (2 * (j : ℝ) + 1) by
          rw [← C_eq_intCast]; push_cast; rfl,
        ← Polynomial.C_mul]
      congr 1; field_simp [h1]
    have hc2 : C ((2 * (2 * (j : ℝ) - 1))⁻¹) * ((2 * (j : ℤ) - 1 : ℤ) : ℝ[X]) = C (1 / 2 : ℝ) := by
      rw [show ((2 * (j : ℤ) - 1 : ℤ) : ℝ[X]) = C (2 * (j : ℝ) - 1) by
          rw [← C_eq_intCast]; push_cast; rfl,
        ← Polynomial.C_mul]
      congr 1; field_simp [h2]
    calc C (2 * (2 * (j : ℝ) + 1))⁻¹ * ((2 * (j : ℤ) + 1 : ℤ) * U ℝ (2 * (j : ℤ))) -
          C (2 * (2 * (j : ℝ) - 1))⁻¹ * ((2 * (j : ℤ) - 1 : ℤ) * U ℝ (2 * (j : ℤ) - 2))
        = (C (2 * (2 * (j : ℝ) + 1))⁻¹ * (2 * (j : ℤ) + 1 : ℤ)) * U ℝ (2 * (j : ℤ)) -
          (C (2 * (2 * (j : ℝ) - 1))⁻¹ * (2 * (j : ℤ) - 1 : ℤ)) * U ℝ (2 * (j : ℤ) - 2) := by
          ring
      _ = C (1 / 2 : ℝ) * (U ℝ (2 * (j : ℤ)) - U ℝ (2 * (j : ℤ) - 2)) := by
          rw [hc1, hc2, mul_sub]
      _ = C (1 / 2 : ℝ) * (2 * T ℝ (2 * (j : ℤ))) := by rw [hU]
      _ = (C (1 / 2 : ℝ) * C 2) * T ℝ (2 * (j : ℤ)) := by
          rw [show (2 : ℝ[X]) = C 2 by rfl, mul_assoc]
      _ = T ℝ (2 * (j : ℤ)) := by rw [← Polynomial.C_mul]; norm_num
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := u)
    (f := fun s ↦ F.eval s) (f' := fun s ↦ (T ℝ (2 * (j : ℤ))).eval s)
    (fun s _ ↦ by
      have hd := F.hasDerivAt s
      rwa [hderiv_poly] at hd)
    ((Polynomial.continuous (T ℝ (2 * (j : ℤ)))).intervalIntegrable _ _)
  have hF0 : F.eval 0 = 0 := by
    have ho1 : Odd (2 * (j : ℤ) + 1) := ⟨j, by ring⟩
    have ho2 : Odd (2 * (j : ℤ) - 1) := ⟨j - 1, by ring⟩
    simp [F, T_eval_zero_of_odd ℝ ho1, T_eval_zero_of_odd ℝ ho2]
  rw [hftc, hF0, sub_zero]
  simp [F, div_eq_inv_mul]

/-- The integral `|∫_0^u T_{2j}(s) ds|` is at most `1 / (2j - 1)` for `j ≥ 1`, `u ∈ [-1, 1]`. -/
private theorem abs_intervalIntegral_chebyshevT_even_le {j : ℕ} (hj : 1 ≤ j)
    {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    |∫ s in (0 : ℝ)..u, (T ℝ (2 * (j : ℤ))).eval s| ≤ 1 / (2 * (j : ℝ) - 1) := by
  rw [intervalIntegral_chebyshevT_even hj u]
  have huabs : |u| ≤ 1 := abs_le.mpr hu
  have h1 : (0 : ℝ) < 2 * (j : ℝ) - 1 := by
    have : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
    linarith
  have h2 : (0 : ℝ) < 2 * (j : ℝ) + 1 := by linarith
  calc |(T ℝ (2 * (j : ℤ) + 1)).eval u / (2 * (2 * (j : ℝ) + 1)) -
          (T ℝ (2 * (j : ℤ) - 1)).eval u / (2 * (2 * (j : ℝ) - 1))|
      ≤ |(T ℝ (2 * (j : ℤ) + 1)).eval u / (2 * (2 * (j : ℝ) + 1))| +
        |(T ℝ (2 * (j : ℤ) - 1)).eval u / (2 * (2 * (j : ℝ) - 1))| := abs_sub _ _
    _ ≤ 1 / (2 * (2 * (j : ℝ) + 1)) + 1 / (2 * (2 * (j : ℝ) - 1)) := by
        refine add_le_add ?_ ?_
        · rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * (2 * (j : ℝ) + 1))]
          exact div_le_div_of_nonneg_right (abs_eval_T_real_le_one _ huabs) (by linarith)
        · rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * (2 * (j : ℝ) - 1))]
          exact div_le_div_of_nonneg_right (abs_eval_T_real_le_one _ huabs) (by linarith)
    _ ≤ 1 / (2 * (2 * (j : ℝ) - 1)) + 1 / (2 * (2 * (j : ℝ) - 1)) := by
        refine add_le_add ?_ le_rfl
        exact div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)
    _ = 1 / (2 * (j : ℝ) - 1) := by field_simp [ne_of_gt h1]; ring

/-- Scaled error function `erf(k * u) = (2 * k / √π) * ∫_0^u exp(-k^2 * s^2) ds`. -/
private noncomputable def scaledErf (k u : ℝ) : ℝ :=
  (2 * k / Real.sqrt Real.pi) * ∫ s in (0 : ℝ)..u, Real.exp (-(k ^ 2) * s ^ 2)

private theorem scaledErf_neg (k u : ℝ) : scaledErf k (-u) = -scaledErf k u := by
  unfold scaledErf
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := u)
    (fun s ↦ Real.exp (-(k ^ 2) * s ^ 2))
  simp only [neg_zero, neg_sq] at h
  rw [intervalIntegral.integral_symm 0 (-u)] at h
  rw [h]; ring

private theorem scaledErf_mono {k : ℝ} (hk : 0 ≤ k) {a b : ℝ} (hab : a ≤ b) :
    scaledErf k a ≤ scaledErf k b := by
  unfold scaledErf
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsub := intervalIntegral.integral_add_adjacent_intervals
    (μ := MeasureTheory.volume) (a := 0) (b := a) (c := b)
    (f := fun s ↦ Real.exp (-(k ^ 2) * s ^ 2))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hnn : 0 ≤ ∫ s in a..b, Real.exp (-(k ^ 2) * s ^ 2) :=
    intervalIntegral.integral_nonneg hab fun s _ ↦ le_of_lt (Real.exp_pos _)
  linarith

/-- Complementary error function tail bound: for `k > 0` and `u ≥ 0`,
`1 - exp(-k^2 * u^2) ≤ scaledErf k u ∧ scaledErf k u ≤ 1`. -/
private theorem scaledErf_bounds {k u : ℝ} (hk : 0 < k) (hu : 0 ≤ u) :
    1 - Real.exp (-(k ^ 2) * u ^ 2) ≤ scaledErf k u ∧ scaledErf k u ≤ 1 := by
  have hfull : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(k ^ 2) * x ^ 2) =
      Real.sqrt Real.pi / (2 * k) := by
    have h := integral_gaussian_Ioi (k ^ 2)
    rw [Real.sqrt_div (le_of_lt Real.pi_pos), Real.sqrt_sq (le_of_lt hk), div_div,
      mul_comm k 2] at h
    simpa [neg_mul] using h
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-(k ^ 2) * x ^ 2)) (Set.Ioi 0) := by
    have := integrable_exp_neg_mul_sq (sq_pos_of_pos hk)
    simpa [neg_mul] using this.integrableOn
  have hsplit : (∫ x in Set.Ioc (0 : ℝ) u, Real.exp (-(k ^ 2) * x ^ 2)) +
      (∫ x in Set.Ioi u, Real.exp (-(k ^ 2) * x ^ 2)) =
      Real.sqrt Real.pi / (2 * k) := by
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) u) (Set.Ioi u) := Set.Ioc_disjoint_Ioi_same
    have hunion : Set.Ioc (0 : ℝ) u ∪ Set.Ioi u = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi hu
    have hu_eq := MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self)
      (hint.mono_set (Set.Ioi_subset_Ioi hu))
    rw [hunion, hfull] at hu_eq
    exact hu_eq.symm
  have hioc : ∫ s in (0 : ℝ)..u, Real.exp (-(k ^ 2) * s ^ 2) =
      ∫ x in Set.Ioc (0 : ℝ) u, Real.exp (-(k ^ 2) * x ^ 2) :=
    intervalIntegral.integral_of_le hu
  have htail_nn : 0 ≤ ∫ x in Set.Ioi u, Real.exp (-(k ^ 2) * x ^ 2) :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ le_of_lt (Real.exp_pos _)
  have htail_le : ∫ x in Set.Ioi u, Real.exp (-(k ^ 2) * x ^ 2) ≤
      Real.exp (-(k ^ 2) * u ^ 2) * (Real.sqrt Real.pi / (2 * k)) := by
    have hshift : ∫ x in Set.Ioi u, Real.exp (-(k ^ 2) * x ^ 2) =
        ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(k ^ 2) * (y + u) ^ 2) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_add_right_eq_self
          (fun x ↦ (Set.Ioi u).indicator (fun t ↦ Real.exp (-(k ^ 2) * t ^ 2)) x) u]
      congr 1; funext y
      by_cases hy : 0 < y
      · simp [Set.indicator, hy, show u < y + u by linarith]
      · simp [Set.indicator, hy, show ¬u < y + u by linarith]
    rw [hshift, ← hfull, ← MeasureTheory.integral_const_mul]
    have hdom_int : IntegrableOn (fun y : ℝ ↦ Real.exp (-(k ^ 2) * (y + u) ^ 2)) (Set.Ioi 0) := by
      refine hint.mono' (by fun_prop) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy
      rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
      refine Real.exp_le_exp.mpr ?_
      have hy0 : 0 ≤ y := le_of_lt hy
      nlinarith [mul_nonneg hy0 hu, sq_nonneg k, sq_nonneg u]
    refine MeasureTheory.setIntegral_mono_on hdom_int (hint.const_mul _) measurableSet_Ioi
      fun y hy ↦ ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hy0 : 0 ≤ y := le_of_lt hy
    nlinarith [mul_nonneg hy0 hu, sq_nonneg k]
  have hfac_pos : 0 < 2 * k / Real.sqrt Real.pi := by positivity
  have hprod1 : (2 * k / Real.sqrt Real.pi) * (Real.sqrt Real.pi / (2 * k)) = 1 := by
    have hpi : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    have hk2 : 2 * k ≠ 0 := by positivity
    field_simp [hpi, hk2]
  constructor
  · unfold scaledErf
    rw [hioc]
    have hge : Real.sqrt Real.pi / (2 * k) -
        Real.exp (-(k ^ 2) * u ^ 2) * (Real.sqrt Real.pi / (2 * k)) ≤
        ∫ x in Set.Ioc (0 : ℝ) u, Real.exp (-(k ^ 2) * x ^ 2) := by linarith
    calc 1 - Real.exp (-(k ^ 2) * u ^ 2)
        = (2 * k / Real.sqrt Real.pi) * (Real.sqrt Real.pi / (2 * k) -
            Real.exp (-(k ^ 2) * u ^ 2) * (Real.sqrt Real.pi / (2 * k))) := by
          linear_combination -(1 - Real.exp (-(k ^ 2) * u ^ 2)) * hprod1
      _ ≤ (2 * k / Real.sqrt Real.pi) *
            ∫ x in Set.Ioc (0 : ℝ) u, Real.exp (-(k ^ 2) * x ^ 2) :=
          mul_le_mul_of_nonneg_left hge (le_of_lt hfac_pos)
  · unfold scaledErf
    rw [hioc]
    have hle : ∫ x in Set.Ioc (0 : ℝ) u, Real.exp (-(k ^ 2) * x ^ 2) ≤
        Real.sqrt Real.pi / (2 * k) := by linarith
    calc (2 * k / Real.sqrt Real.pi) * ∫ x in Set.Ioc (0 : ℝ) u, Real.exp (-(k ^ 2) * x ^ 2)
        ≤ (2 * k / Real.sqrt Real.pi) * (Real.sqrt Real.pi / (2 * k)) :=
          mul_le_mul_of_nonneg_left hle (le_of_lt hfac_pos)
      _ = 1 := hprod1

/-- Antiderivative polynomial `∫_0^X P(s) ds` of a real polynomial `P`. -/
private noncomputable def polyIntegral (P : ℝ[X]) : ℝ[X] :=
  ∑ i ∈ P.support, C (P.coeff i / ((i + 1 : ℕ) : ℝ)) * X ^ (i + 1)

private theorem derivative_polyIntegral (P : ℝ[X]) : derivative (polyIntegral P) = P := by
  unfold polyIntegral
  rw [map_sum]
  conv_rhs => rw [P.as_sum_support_C_mul_X_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [derivative_C_mul, derivative_X_pow, ← mul_assoc, ← Polynomial.C_mul,
    div_mul_cancel₀ _ (by positivity)]
  simp

private theorem eval_polyIntegral_eq (P : ℝ[X]) (u : ℝ) :
    (polyIntegral P).eval u = ∫ s in (0 : ℝ)..u, P.eval s := by
  have h0 : (polyIntegral P).eval 0 = 0 := by
    simp [polyIntegral, eval_finsetSum]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := u)
    (f := fun s ↦ (polyIntegral P).eval s) (f' := fun s ↦ P.eval s)
    (fun s _ ↦ by
      have hd := (polyIntegral P).hasDerivAt s
      rwa [derivative_polyIntegral] at hd)
    ((Polynomial.continuous P).intervalIntegrable _ _)
  linarith

private theorem natDegree_polyIntegral_le (P : ℝ[X]) :
    (polyIntegral P).natDegree ≤ P.natDegree + 1 := by
  unfold polyIntegral
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun i hi ↦ ?_⟩
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_X_pow]
  exact Nat.add_le_add_right (Polynomial.le_natDegree_of_mem_supp i hi) 1

/-- Odd polynomial approximation of `scaledErf k u` on `[-1, 1]` with `k ≥ 1`, `η ∈ (0, 1/2]`. -/
private theorem polyApprox_scaledErf {k η : ℝ} (hk : 1 ≤ k) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ E : ℝ[X],
      (∀ u, E.eval (-u) = -E.eval u) ∧
      (E.natDegree : ℝ) ≤ 25 * k * Real.sqrt (Real.log (8 / η)) + 25 * Real.log (8 / η) + 10 ∧
      ∀ u ∈ Set.Icc (-1 : ℝ) 1, |scaledErf k u - E.eval u| ≤ η := by
  set β : ℝ := k ^ 2 / 2
  have hβ_pos : 0 < β := by positivity
  set L : ℝ := Real.log (8 / η)
  have h8e : (16 : ℝ) ≤ 8 / η := by rw [le_div_iff₀ hη0]; linarith
  have hL_ge2 : (2 : ℝ) < L := by
    have h1 : Real.exp 2 < 16 := by
      have he := Real.exp_one_lt_d9
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have := Real.log_lt_log (Real.exp_pos 2) (lt_of_lt_of_le h1 h8e)
    rwa [Real.log_exp] at this
  set t : ℕ := ⌈2 * β + k + L⌉₊ + 1
  set d : ℕ := max ⌈k⌉₊ (⌈Real.sqrt (2 * (t : ℝ) * L)⌉₊ + 1)
  have hd_ge_k : k ≤ (d : ℝ) := (Nat.le_ceil k).trans (Nat.cast_le.mpr (le_max_left _ _))
  let Q : ℝ[X] := expApproxPoly β t d
  let G : ℝ[X] := Q.comp (C 1 - C 2 * X ^ 2)
  let E : ℝ[X] := C (2 * k / Real.sqrt Real.pi) * polyIntegral G
  have hG_even : ∀ s : ℝ, G.eval (-s) = G.eval s := fun s ↦ by
    simp [G, Polynomial.eval_comp]
  have hE_odd : ∀ u : ℝ, E.eval (-u) = -E.eval u := fun u ↦ by
    simp only [E, eval_mul, eval_C, eval_polyIntegral_eq]
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := u) (fun s ↦ G.eval s)
    simp only [neg_zero, hG_even] at h
    rw [intervalIntegral.integral_symm 0 (-u)] at h
    rw [h]; ring
  have hE_deg : E.natDegree ≤ 2 * d + 1 := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_polyIntegral_le G).trans ?_
    have hcomp : G.natDegree ≤ Q.natDegree * (C 1 - C (2 : ℝ) * X ^ 2).natDegree :=
      Polynomial.natDegree_comp_le
    have hdeg2 : (C (1 : ℝ) - C 2 * X ^ 2).natDegree ≤ 2 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have hQdeg : Q.natDegree ≤ d := natDegree_expApproxPoly_le β t d
    have := hcomp.trans (Nat.mul_le_mul hQdeg hdeg2)
    omega
  refine ⟨E, hE_odd, ?_, ?_⟩
  · have ht_le : (t : ℝ) ≤ 2 * k ^ 2 + L + 3 := by
      have hceil : (⌈2 * β + k + L⌉₊ : ℝ) ≤ 2 * β + k + L + 1 :=
        le_of_lt (Nat.ceil_lt_add_one (by positivity))
      have ht_cast : (t : ℝ) = (⌈2 * β + k + L⌉₊ : ℝ) + 1 := by simp [t]
      have hk_sq : k ≤ k ^ 2 := by nlinarith
      simp only [β] at hceil
      linarith
    have hsqrt_le : Real.sqrt (2 * (t : ℝ) * L) ≤ 3 * k * Real.sqrt L + 3 * L := by
      have h1 : 2 * (t : ℝ) * L ≤ (3 * k * Real.sqrt L + 3 * L) ^ 2 := by
        have hsq : (3 * k * Real.sqrt L + 3 * L) ^ 2 =
            9 * k ^ 2 * L + 18 * k * L * Real.sqrt L + 9 * L ^ 2 := by
          have : (Real.sqrt L) ^ 2 = L := Real.sq_sqrt (by linarith)
          linear_combination 9 * k ^ 2 * this
        rw [hsq]
        have hnn : 0 ≤ 18 * k * L * Real.sqrt L := by positivity
        nlinarith [ht_le, hL_ge2]
      calc Real.sqrt (2 * (t : ℝ) * L)
          ≤ Real.sqrt ((3 * k * Real.sqrt L + 3 * L) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 3 * k * Real.sqrt L + 3 * L := Real.sqrt_sq (by positivity)
    have hd_le : (d : ℝ) ≤ 3 * k * Real.sqrt L + 3 * L + 3 := by
      have h1 : (⌈k⌉₊ : ℝ) ≤ k + 1 := le_of_lt (Nat.ceil_lt_add_one (by linarith))
      have h2 : (⌈Real.sqrt (2 * (t : ℝ) * L)⌉₊ : ℝ) ≤ Real.sqrt (2 * (t : ℝ) * L) + 1 :=
        le_of_lt (Nat.ceil_lt_add_one (Real.sqrt_nonneg _))
      have hsqrtL_ge1 : (1 : ℝ) ≤ Real.sqrt L := by
        rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
      have hmax : (d : ℝ) = max (⌈k⌉₊ : ℝ) ((⌈Real.sqrt (2 * (t : ℝ) * L)⌉₊ : ℝ) + 1) := by
        simp [d]
      rw [hmax]
      refine max_le (by nlinarith) (by linarith)
    have hcast : (E.natDegree : ℝ) ≤ 2 * (d : ℝ) + 1 := by exact_mod_cast hE_deg
    have hsqrtL_pos : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
    nlinarith
  · intro u hu
    have huabs : |u| ≤ 1 := abs_le.mpr hu
    have hrew_gauss : ∀ s : ℝ, Real.exp (-(k ^ 2) * s ^ 2) =
        Real.exp (-β * (1 - (1 - 2 * s ^ 2))) := fun s ↦ by
      simp only [β]; congr 1; ring
    have hE_int : E.eval u = (2 * k / Real.sqrt Real.pi) * ∫ s in (0 : ℝ)..u, G.eval s := by
      simp [E, eval_polyIntegral_eq]
    rw [scaledErf, hE_int, ← mul_sub, ← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((Polynomial.continuous G).intervalIntegrable _ _)]
    let P_taylor : ℝ[X] := C (Real.exp (-β)) *
      ∑ m ∈ Finset.range (t + 1), C (β ^ m / (m.factorial : ℝ)) * (C 1 - C 2 * X ^ 2) ^ m
    have hsplit_int : ∫ s in (0 : ℝ)..u, (Real.exp (-(k ^ 2) * s ^ 2) - G.eval s) =
        (∫ s in (0 : ℝ)..u, (Real.exp (-(k ^ 2) * s ^ 2) - P_taylor.eval s)) +
        (∫ s in (0 : ℝ)..u, (P_taylor.eval s - G.eval s)) := by
      have hc1 : Continuous (fun s : ℝ ↦ Real.exp (-(k ^ 2) * s ^ 2) - P_taylor.eval s) :=
        (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(k ^ 2) * s ^ 2)).sub
          (Polynomial.continuous P_taylor)
      have hc2 : Continuous (fun s : ℝ ↦ P_taylor.eval s - G.eval s) :=
        (Polynomial.continuous P_taylor).sub (Polynomial.continuous G)
      have hadd := intervalIntegral.integral_add (μ := MeasureTheory.volume) (a := 0) (b := u)
        (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)
      rw [← hadd]
      congr 1; funext s; ring
    rw [hsplit_int, mul_add]
    have hpart1 : |(2 * k / Real.sqrt Real.pi) *
        ∫ s in (0 : ℝ)..u, (Real.exp (-(k ^ 2) * s ^ 2) - P_taylor.eval s)| ≤ η / 2 := by
      have hpt : ∀ s ∈ Set.uIcc (0 : ℝ) u,
          |Real.exp (-(k ^ 2) * s ^ 2) - P_taylor.eval s| ≤
            Real.exp (2 * β - ((t + 1 : ℕ) : ℝ)) := by
        intro s hs
        have hsabs : |s| ≤ 1 := by
          rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            exact abs_le.mpr ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
        have hy_abs : |1 - 2 * s ^ 2| ≤ 1 := by
          have hsq : s ^ 2 ≤ 1 := by nlinarith [sq_abs s, abs_nonneg s]
          exact abs_le.mpr ⟨by linarith [sq_nonneg s], by linarith [sq_nonneg s]⟩
        rw [hrew_gauss s]
        set y := 1 - 2 * s ^ 2
        have hexp_s : Real.exp (-β * (1 - y)) = Real.exp (-β) * Real.exp (β * y) := by
          rw [← Real.exp_add]; congr 1; ring
        have hsum_by : HasSum (fun m : ℕ ↦ (β * y) ^ m / (m.factorial : ℝ)) (Real.exp (β * y)) := by
          simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (β * y)
        have hsp := hsum_by.summable.sum_add_tsum_nat_add (t + 1)
        rw [hsum_by.tsum_eq] at hsp
        have hPt : P_taylor.eval s = Real.exp (-β) *
            ∑ m ∈ Finset.range (t + 1), (β * y) ^ m / (m.factorial : ℝ) := by
          simp only [P_taylor, eval_mul, eval_C, eval_finsetSum, eval_pow, eval_sub, eval_X,
            mul_pow, y]
          congr 1; refine Finset.sum_congr rfl fun m _ ↦ by ring
        rw [hexp_s, ← hsp, hPt, mul_add, add_sub_cancel_left, abs_mul,
          abs_of_nonneg (le_of_lt (Real.exp_pos _))]
        have hsum_b : HasSum (fun n : ℕ ↦ β ^ n / (n.factorial : ℝ)) (Real.exp β) := by
          simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) β
        have hsumm1 := (summable_nat_add_iff (t + 1)).mpr hsum_by.summable
        have hsumm2 : Summable (fun m : ℕ ↦ β ^ (t + 1 + m) / ((t + 1 + m).factorial : ℝ)) := by
          simpa [add_comm] using (summable_nat_add_iff (t + 1)).mpr hsum_b.summable
        have h1 : |∑' m : ℕ, (β * y) ^ (m + (t + 1)) / ((m + (t + 1)).factorial : ℝ)| ≤
            ∑' m : ℕ, β ^ (t + 1 + m) / ((t + 1 + m).factorial : ℝ) := by
          have hterm_n : ∀ m : ℕ,
              ‖(β * y) ^ (m + (t + 1)) / ((m + (t + 1)).factorial : ℝ)‖ ≤
                β ^ (t + 1 + m) / ((t + 1 + m).factorial : ℝ) := by
            intro m
            rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, abs_of_nonneg (le_of_lt hβ_pos),
              show |(((m + (t + 1)).factorial : ℕ) : ℝ)| = _ from abs_of_nonneg (Nat.cast_nonneg _),
              add_comm m (t + 1)]
            refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
            exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
          have hsumm_n : Summable (fun m : ℕ ↦
              ‖(β * y) ^ (m + (t + 1)) / ((m + (t + 1)).factorial : ℝ)‖) :=
            Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_n hsumm2
          have hn := norm_tsum_le_tsum_norm hsumm_n
          rw [Real.norm_eq_abs] at hn
          exact hn.trans (hsumm_n.tsum_le_tsum hterm_n hsumm2)
        calc Real.exp (-β) * |∑' m : ℕ, (β * y) ^ (m + (t + 1)) / ((m + (t + 1)).factorial : ℝ)|
            ≤ Real.exp (-β) * Real.exp (3 * β - ((t + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left (h1.trans (exp_series_tail_le (le_of_lt hβ_pos) (t + 1)))
                (le_of_lt (Real.exp_pos _))
          _ = Real.exp (2 * β - ((t + 1 : ℕ) : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      have hint_le : |∫ s in (0 : ℝ)..u, (Real.exp (-(k ^ 2) * s ^ 2) - P_taylor.eval s)| ≤
          Real.exp (2 * β - ((t + 1 : ℕ) : ℝ)) * |u - 0| := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := u)
          (f := fun s : ℝ ↦ Real.exp (-(k ^ 2) * s ^ 2) - P_taylor.eval s)
          (C := Real.exp (2 * β - ((t + 1 : ℕ) : ℝ)))
          fun s hs ↦ by
            have hs' : s ∈ Set.uIcc (0 : ℝ) u := Set.uIoc_subset_uIcc hs
            simpa only [Real.norm_eq_abs] using hpt s hs'
        simpa only [Real.norm_eq_abs] using h
      have hpi_gt1 : (1 : ℝ) < Real.sqrt Real.pi := by
        rw [Real.lt_sqrt zero_le_one]
        exact lt_trans (by norm_num) Real.pi_gt_three
      have hfac_le : 2 * k / Real.sqrt Real.pi ≤ 2 * Real.exp k := by
        have hk_exp : k ≤ Real.exp k := by linarith [Real.add_one_le_exp k]
        have h1 : 2 * k / Real.sqrt Real.pi ≤ 2 * k :=
          div_le_self (by positivity) (le_of_lt hpi_gt1)
        linarith
      have ht_ge : 2 * β + k + L ≤ ((t + 1 : ℕ) : ℝ) := by
        have h1 : 2 * β + k + L ≤ (⌈2 * β + k + L⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈2 * β + k + L⌉₊ : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by simp [t]; linarith
        exact h1.trans h2
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * k / Real.sqrt Real.pi)]
      calc (2 * k / Real.sqrt Real.pi) *
            |∫ s in (0 : ℝ)..u, (Real.exp (-(k ^ 2) * s ^ 2) - P_taylor.eval s)|
          ≤ (2 * Real.exp k) * (Real.exp (2 * β - ((t + 1 : ℕ) : ℝ)) * 1) := by
            have hu1 : |u - 0| ≤ 1 := by simpa using huabs
            exact mul_le_mul hfac_le
              (hint_le.trans (mul_le_mul_of_nonneg_left hu1 (le_of_lt (Real.exp_pos _))))
              (abs_nonneg _) (by positivity)
        _ = 2 * Real.exp (k + 2 * β - ((t + 1 : ℕ) : ℝ)) := by
            rw [mul_one, mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ 2 * Real.exp (-L) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
        _ = η / 4 := by
            rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp [ne_of_gt hη0]; ring
        _ ≤ η / 2 := by linarith
    have hpart2 : |(2 * k / Real.sqrt Real.pi) *
        ∫ s in (0 : ℝ)..u, (P_taylor.eval s - G.eval s)| ≤ η / 2 := by
      have hTcomp : ∀ r : ℤ, ∀ s : ℝ,
          (T ℝ r).eval (1 - 2 * s ^ 2) = r.negOnePow * (T ℝ (2 * r)).eval s := by
        intro r s
        have hneg : 1 - 2 * s ^ 2 = -(T ℝ 2).eval s := by simp [T_two]
        rw [hneg, T_eval_neg]
        have hmul := congrArg (Polynomial.eval s) (T_mul ℝ r 2)
        simp only [eval_comp] at hmul
        rw [mul_comm r 2] at hmul
        rw [← hmul]
      have hterm_int : ∀ m ∈ Finset.range (t + 1),
          |∫ s in (0 : ℝ)..u, ((1 - 2 * s ^ 2) ^ m -
            (truncMonomialPoly m d).eval (1 - 2 * s ^ 2))| ≤
          (1 / (2 * (d : ℝ) - 1)) * (2 * Real.exp (-((d : ℝ) ^ 2) / (2 * t))) := by
        intro m hm
        have hm_le : m ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · have hz : ∀ s : ℝ,
              (1 - 2 * s ^ 2) ^ 0 - (truncMonomialPoly 0 d).eval (1 - 2 * s ^ 2) = 0 := by
            intro s
            simp [eval_truncMonomialPoly, Finset.filter_singleton]
          simp_rw [hz, intervalIntegral.integral_zero, abs_zero]
          have hd1 : (1 : ℝ) ≤ d := le_trans hk hd_ge_k
          exact mul_nonneg (div_nonneg zero_le_one (by linarith)) (by positivity)
        · have hdiff_s : ∀ s : ℝ,
              (1 - 2 * s ^ 2) ^ m - (truncMonomialPoly m d).eval (1 - 2 * s ^ 2) =
              (2 ^ m : ℝ)⁻¹ *
                ∑ j ∈ (Finset.range (m + 1)).filter
                  (fun j : ℕ ↦ d < (2 * (j : ℤ) - (m : ℤ)).natAbs),
                  (m.choose j : ℝ) * (T ℝ (2 * (j : ℤ) - (m : ℤ))).eval (1 - 2 * s ^ 2) := by
            intro s
            have hex := congrArg (Polynomial.eval (1 - 2 * s ^ 2)) (monomial_eq_chebyshevT_sum m)
            simp only [eval_mul, eval_pow, eval_ofNat, eval_X, eval_finsetSum, eval_natCast] at hex
            have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
            have hex' : (1 - 2 * s ^ 2) ^ m = (2 ^ m : ℝ)⁻¹ *
                ∑ j ∈ Finset.range (m + 1),
                  (m.choose j : ℝ) * (T ℝ (2 * (j : ℤ) - (m : ℤ))).eval (1 - 2 * s ^ 2) := by
              rw [← hex, inv_mul_cancel_left₀ h2]
            rw [hex', eval_truncMonomialPoly, ← mul_sub]
            have hsp := Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1))
              (fun j : ℕ ↦ (2 * (j : ℤ) - (m : ℤ)).natAbs ≤ d)
              (fun j ↦ (m.choose j : ℝ) * (T ℝ (2 * (j : ℤ) - (m : ℤ))).eval (1 - 2 * s ^ 2))
            have hnot :
                (Finset.range (m + 1)).filter
                  (fun j : ℕ ↦ ¬((2 * (j : ℤ) - (m : ℤ)).natAbs ≤ d)) =
                (Finset.range (m + 1)).filter
                  (fun j : ℕ ↦ d < (2 * (j : ℤ) - (m : ℤ)).natAbs) := by
              ext j; simp [not_le]
            rw [← hnot]
            congr 1; linarith
          simp_rw [hdiff_s, intervalIntegral.integral_const_mul]
          rw [intervalIntegral.integral_finsetSum (fun j _ ↦
            Continuous.intervalIntegrable (by
              have : Continuous fun s : ℝ ↦ (T ℝ (2 * (j : ℤ) - (m : ℤ))).eval (1 - 2 * s ^ 2) :=
                (Polynomial.continuous (T ℝ (2 * (j : ℤ) - (m : ℤ)))).comp (by fun_prop)
              exact continuous_const.mul this) _ _)]
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 ^ m : ℝ)⁻¹)]
          have hj_bound : ∀ j ∈ (Finset.range (m + 1)).filter
              (fun j : ℕ ↦ d < (2 * (j : ℤ) - (m : ℤ)).natAbs),
              |∫ s in (0 : ℝ)..u, (m.choose j : ℝ) *
                (T ℝ (2 * (j : ℤ) - (m : ℤ))).eval (1 - 2 * s ^ 2)| ≤
              (m.choose j : ℝ) * (1 / (2 * (d : ℝ) - 1)) := by
            intro j hj
            rw [Finset.mem_filter] at hj
            set r : ℕ := (2 * (j : ℤ) - (m : ℤ)).natAbs
            have hr_gt : d < r := hj.2
            have hr1 : 1 ≤ r := by omega
            have hTeq : T ℝ (2 * (2 * (j : ℤ) - (m : ℤ))) = T ℝ (2 * (r : ℤ)) := by
              have hnat : (2 * (2 * (j : ℤ) - (m : ℤ))).natAbs = 2 * r := by
                rw [Int.natAbs_mul]; rfl
              rw [← T_natAbs, hnat, Nat.cast_mul, Nat.cast_ofNat]
            have hone : |((2 * (j : ℤ) - (m : ℤ)).negOnePow : ℝ)| = 1 := by
              rcases Int.units_eq_one_or (2 * (j : ℤ) - (m : ℤ)).negOnePow with h | h <;> simp [h]
            simp_rw [hTcomp, intervalIntegral.integral_const_mul, abs_mul, hTeq]
            rw [abs_of_nonneg (Nat.cast_nonneg _), hone, one_mul]
            refine mul_le_mul_of_nonneg_left
              ((abs_intervalIntegral_chebyshevT_even_le hr1 hu).trans ?_)
              (Nat.cast_nonneg _)
            have hd_pos : (0 : ℝ) < 2 * (d : ℝ) - 1 := by linarith [le_trans hk hd_ge_k]
            have hr_ge : (d : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (le_of_lt hr_gt)
            exact div_le_div_of_nonneg_left zero_le_one hd_pos (by linarith)
          calc (2 ^ m : ℝ)⁻¹ * |∑ j ∈ (Finset.range (m + 1)).filter
                (fun j : ℕ ↦ d < (2 * (j : ℤ) - (m : ℤ)).natAbs),
                ∫ s in (0 : ℝ)..u, (m.choose j : ℝ) *
                  (T ℝ (2 * (j : ℤ) - (m : ℤ))).eval (1 - 2 * s ^ 2)|
              ≤ (2 ^ m : ℝ)⁻¹ * ∑ j ∈ (Finset.range (m + 1)).filter
                (fun j : ℕ ↦ d < (2 * (j : ℤ) - (m : ℤ)).natAbs),
                |∫ s in (0 : ℝ)..u, (m.choose j : ℝ) *
                  (T ℝ (2 * (j : ℤ) - (m : ℤ))).eval (1 - 2 * s ^ 2)| :=
                mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
            _ ≤ (2 ^ m : ℝ)⁻¹ * ∑ j ∈ (Finset.range (m + 1)).filter
                (fun j : ℕ ↦ d < (2 * (j : ℤ) - (m : ℤ)).natAbs),
                ((m.choose j : ℝ) * (1 / (2 * (d : ℝ) - 1))) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum hj_bound) (by positivity)
            _ = (1 / (2 * (d : ℝ) - 1)) * ((2 ^ m : ℝ)⁻¹ *
                ∑ j ∈ (Finset.range (m + 1)).filter
                  (fun j : ℕ ↦ d < (2 * (j : ℤ) - (m : ℤ)).natAbs), (m.choose j : ℝ)) := by
                rw [← Finset.sum_mul]; ring
            _ ≤ (1 / (2 * (d : ℝ) - 1)) * (2 * Real.exp (-((d : ℝ) ^ 2) / (2 * m))) :=
                mul_le_mul_of_nonneg_left (binomial_tail_le_exp hm_pos)
                  (div_nonneg zero_le_one (by linarith [le_trans hk hd_ge_k]))
            _ ≤ (1 / (2 * (d : ℝ) - 1)) * (2 * Real.exp (-((d : ℝ) ^ 2) / (2 * t))) := by
                refine mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
                  (div_nonneg zero_le_one (by linarith [le_trans hk hd_ge_k]))
                have hmt : (m : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hm_le
                have hdiv : (d : ℝ) ^ 2 / (2 * (t : ℝ)) ≤ (d : ℝ) ^ 2 / (2 * (m : ℝ)) :=
                  div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
                rw [neg_div, neg_div]
                linarith
      have hdiff_PG : ∀ s : ℝ, P_taylor.eval s - G.eval s =
          Real.exp (-β) * ∑ m ∈ Finset.range (t + 1), (β ^ m / (m.factorial : ℝ)) *
            ((1 - 2 * s ^ 2) ^ m - (truncMonomialPoly m d).eval (1 - 2 * s ^ 2)) := by
        intro s
        simp only [P_taylor, G, Q, eval_comp, eval_expApproxPoly, eval_mul, eval_C, eval_finsetSum,
          eval_pow, eval_sub, eval_X, ← mul_sub, ← Finset.sum_sub_distrib]
      simp_rw [hdiff_PG, intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_finsetSum (fun m _ ↦
        Continuous.intervalIntegrable (by
          have hc1 : Continuous fun s : ℝ ↦ (1 - 2 * s ^ 2) ^ m := by fun_prop
          have hc2 : Continuous fun s : ℝ ↦ (truncMonomialPoly m d).eval (1 - 2 * s ^ 2) :=
            (Polynomial.continuous (truncMonomialPoly m d)).comp (by fun_prop)
          exact continuous_const.mul (hc1.sub hc2)) _ _)]
      have hsum_b : ∑ m ∈ Finset.range (t + 1), β ^ m / (m.factorial : ℝ) ≤ Real.exp β := by
        have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) β
        rw [← Real.exp_eq_exp_ℝ] at h
        rw [← h.tsum_eq]
        exact h.summable.sum_le_tsum (Finset.range (t + 1)) fun _ _ ↦ by positivity
      have hd_sq : 2 * (t : ℝ) * L ≤ (d : ℝ) ^ 2 := by
        have h1 : Real.sqrt (2 * (t : ℝ) * L) ≤ (d : ℝ) := by
          have ha : Real.sqrt (2 * (t : ℝ) * L) ≤ (⌈Real.sqrt (2 * (t : ℝ) * L)⌉₊ : ℝ) :=
            Nat.le_ceil _
          have hb : (⌈Real.sqrt (2 * (t : ℝ) * L)⌉₊ : ℝ) ≤ (d : ℝ) := by
            have : ⌈Real.sqrt (2 * (t : ℝ) * L)⌉₊ ≤ d :=
              (Nat.le_succ _).trans (le_max_right _ _)
            exact Nat.cast_le.mpr this
          exact ha.trans hb
        calc 2 * (t : ℝ) * L = (Real.sqrt (2 * (t : ℝ) * L)) ^ 2 :=
              (Real.sq_sqrt (by positivity)).symm
          _ ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      have hexp_d : Real.exp (-((d : ℝ) ^ 2) / (2 * (t : ℝ))) ≤ η / 8 := by
        have h2t : (0 : ℝ) < 2 * (t : ℝ) := by positivity
        have hle : -((d : ℝ) ^ 2) / (2 * (t : ℝ)) ≤ -L := by
          rw [div_le_iff₀ h2t]; linarith
        calc Real.exp (-((d : ℝ) ^ 2) / (2 * (t : ℝ)))
            ≤ Real.exp (-L) := Real.exp_le_exp.mpr hle
          _ = η / 8 := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp [ne_of_gt hη0]
      have hratio : (2 * k / Real.sqrt Real.pi) * (1 / (2 * (d : ℝ) - 1)) ≤ 2 := by
        have hpi_gt1 : (1 : ℝ) < Real.sqrt Real.pi := by
          rw [Real.lt_sqrt zero_le_one]; exact lt_trans (by norm_num) Real.pi_gt_three
        have hd_pos : (0 : ℝ) < 2 * (d : ℝ) - 1 := by linarith [le_trans hk hd_ge_k]
        have hk_le_den : k ≤ 2 * (d : ℝ) - 1 := by linarith [le_trans hk hd_ge_k]
        calc (2 * k / Real.sqrt Real.pi) * (1 / (2 * (d : ℝ) - 1))
            ≤ (2 * k) * (1 / (2 * (d : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_right (div_le_self (by positivity) (le_of_lt hpi_gt1))
                (by positivity)
          _ = 2 * (k / (2 * (d : ℝ) - 1)) := by ring
          _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left ((div_le_one hd_pos).mpr hk_le_den) (by norm_num)
          _ = 2 := mul_one 2
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * k / Real.sqrt Real.pi),
        abs_of_nonneg (le_of_lt (Real.exp_pos _))]
      calc (2 * k / Real.sqrt Real.pi) * (Real.exp (-β) *
            |∑ m ∈ Finset.range (t + 1), ∫ s in (0 : ℝ)..u, (β ^ m / (m.factorial : ℝ)) *
              ((1 - 2 * s ^ 2) ^ m - (truncMonomialPoly m d).eval (1 - 2 * s ^ 2))|)
          ≤ (2 * k / Real.sqrt Real.pi) * (Real.exp (-β) *
            ∑ m ∈ Finset.range (t + 1), |∫ s in (0 : ℝ)..u, (β ^ m / (m.factorial : ℝ)) *
              ((1 - 2 * s ^ 2) ^ m - (truncMonomialPoly m d).eval (1 - 2 * s ^ 2))|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Finset.abs_sum_le_sum_abs _ _) (le_of_lt (Real.exp_pos _))) (by positivity)
        _ ≤ (2 * k / Real.sqrt Real.pi) * (Real.exp (-β) *
            ∑ m ∈ Finset.range (t + 1), (β ^ m / (m.factorial : ℝ)) *
              ((1 / (2 * (d : ℝ) - 1)) * (2 * Real.exp (-((d : ℝ) ^ 2) / (2 * t))))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun m hm ↦ ?_) (le_of_lt (Real.exp_pos _))) (by positivity)
            rw [intervalIntegral.integral_const_mul, abs_mul,
              abs_of_nonneg (by positivity : 0 ≤ β ^ m / (m.factorial : ℝ))]
            exact mul_le_mul_of_nonneg_left (hterm_int m hm) (by positivity)
        _ = (Real.exp (-β) * ∑ m ∈ Finset.range (t + 1), β ^ m / (m.factorial : ℝ)) *
            ((2 * k / Real.sqrt Real.pi) * (1 / (2 * (d : ℝ) - 1))) *
            (2 * Real.exp (-((d : ℝ) ^ 2) / (2 * t))) := by
            rw [← Finset.sum_mul]; ring
        _ ≤ 1 * 2 * (2 * (η / 8)) := by
            have h1 : Real.exp (-β) * ∑ m ∈ Finset.range (t + 1), β ^ m / (m.factorial : ℝ) ≤
                1 := by
              calc Real.exp (-β) * ∑ m ∈ Finset.range (t + 1), β ^ m / (m.factorial : ℝ)
                  ≤ Real.exp (-β) * Real.exp β :=
                    mul_le_mul_of_nonneg_left hsum_b (le_of_lt (Real.exp_pos _))
                _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
            have h12 : (Real.exp (-β) * ∑ m ∈ Finset.range (t + 1), β ^ m / (m.factorial : ℝ)) *
                ((2 * k / Real.sqrt Real.pi) * (1 / (2 * (d : ℝ) - 1))) ≤ 1 * 2 := by
              have hd_pos : (0 : ℝ) < 2 * (d : ℝ) - 1 := by linarith [le_trans hk hd_ge_k]
              exact mul_le_mul h1 hratio (mul_nonneg (by positivity) (div_nonneg zero_le_one
                (le_of_lt hd_pos))) zero_le_one
            exact mul_le_mul h12 (mul_le_mul_of_nonneg_left hexp_d (by norm_num))
              (by positivity) (by norm_num)
        _ = η / 2 := by ring
    exact (abs_add_le _ _).trans (by linarith)

/-- Smooth rectangle-filter polynomial `R` approximating `1` on `[-(1-δ)/γ, (1-δ)/γ]` and `0`
outside `[-(1-δ/2)/γ, (1-δ/2)/γ]`. -/
private theorem polyApprox_rect {γ δ ε : ℝ} (hγ : 1 < γ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ R : ℝ[X],
      (∀ x, R.eval (-x) = R.eval x) ∧
      (R.natDegree : ℝ) ≤ 1200 * (γ / δ) * Real.log (32 * γ / ε) + 19 ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |R.eval x| ≤ 1 + ε / (4 * γ)) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, (1 - δ / 2) / γ ≤ |x| → |R.eval x| ≤ 2 * (ε / (4 * γ))) ∧
      (∀ x : ℝ, |x| ≤ (1 - δ) / γ → |R.eval x - 1| ≤ 2 * (ε / (4 * γ))) := by
  set t₀ : ℝ := (1 - 3 * δ / 4) / γ
  set Δ : ℝ := δ / (4 * γ)
  set η : ℝ := ε / (4 * γ)
  have ht₀_pos : 0 < t₀ := div_pos (by linarith) (by linarith)
  have ht₀_lt1 : t₀ < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have hΔ_pos : 0 < Δ := by positivity
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 2 := by
    simp only [η]; rw [div_le_iff₀ (by positivity)]; linarith
  set k : ℝ := (2 / Δ) * Real.sqrt (Real.log (4 * γ / ε))
  have h4ge : (8 : ℝ) < 4 * γ / ε := by rw [lt_div_iff₀ hε0]; nlinarith
  have hlog_gt2 : (2 : ℝ) < Real.log (4 * γ / ε) := by
    have he2 : Real.exp 2 < 8 := by
      have he := Real.exp_one_lt_d9
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have := Real.log_lt_log (Real.exp_pos 2) (lt_trans he2 h4ge)
    rwa [Real.log_exp] at this
  have hk_ge1 : 1 ≤ k := by
    have h2Δ : (8 : ℝ) < 2 / Δ := by
      simp only [Δ]; rw [lt_div_iff₀ (by positivity)]; field_simp; nlinarith
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (Real.log (4 * γ / ε)) := by
      rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
    nlinarith
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk_ge1
  obtain ⟨E, hE_odd, hE_deg, hE_approx⟩ := polyApprox_scaledErf hk_ge1 hη_pos hη_le
  let R : ℝ[X] := C (1 / 2 : ℝ) *
    (E.comp (C (1 / 2 : ℝ) * (X + C t₀)) - E.comp (C (1 / 2 : ℝ) * (X - C t₀)))
  have hR_even : ∀ x : ℝ, R.eval (-x) = R.eval x := by
    intro x
    simp only [R, eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X]
    have h1 : 1 / 2 * (-x + t₀) = -(1 / 2 * (x - t₀)) := by ring
    have h2 : 1 / 2 * (-x - t₀) = -(1 / 2 * (x + t₀)) := by ring
    rw [h1, h2, hE_odd, hE_odd]
    ring
  have hR_deg : R.natDegree ≤ E.natDegree := by
    have hcomp_le : ∀ c : ℝ, (E.comp (C (1 / 2 : ℝ) * (X + C c))).natDegree ≤ E.natDegree := by
      intro c
      refine Polynomial.natDegree_comp_le.trans ?_
      have h1 : (C (1 / 2 : ℝ) * (X + C c)).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        exact (Polynomial.natDegree_add_le _ _).trans (by simp)
      simpa using Nat.mul_le_mul_left E.natDegree h1
    have hcomp_sub : (E.comp (C (1 / 2 : ℝ) * (X - C t₀))).natDegree ≤ E.natDegree := by
      have : X - C t₀ = X + C (-t₀) := by simp [sub_eq_add_neg]
      rw [this]; exact hcomp_le (-t₀)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le (hcomp_le t₀) hcomp_sub)
  let rect : ℝ → ℝ := fun x ↦
    (1 / 2) * (scaledErf k ((x + t₀) / 2) - scaledErf k ((x - t₀) / 2))
  have hR_approx : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |rect x - R.eval x| ≤ η := by
    intro x hx
    have hxp : (x + t₀) / 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hxm : (x - t₀) / 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h1 := hE_approx _ hxp
    have h2 := hE_approx _ hxm
    have hRe : R.eval x = (1 / 2) * (E.eval ((x + t₀) / 2) - E.eval ((x - t₀) / 2)) := by
      simp only [R, eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X]
      have ha : 1 / 2 * (x + t₀) = (x + t₀) / 2 := by ring
      have hb : 1 / 2 * (x - t₀) = (x - t₀) / 2 := by ring
      rw [ha, hb]
    rw [hRe]
    have hrew : rect x - (1 / 2) * (E.eval ((x + t₀) / 2) - E.eval ((x - t₀) / 2)) =
        (1 / 2) * ((scaledErf k ((x + t₀) / 2) - E.eval ((x + t₀) / 2)) -
          (scaledErf k ((x - t₀) / 2) - E.eval ((x - t₀) / 2))) := by simp [rect]; ring
    rw [hrew, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [abs_sub (scaledErf k ((x + t₀) / 2) - E.eval ((x + t₀) / 2))
      (scaledErf k ((x - t₀) / 2) - E.eval ((x - t₀) / 2))]
  have htail_val : Real.exp (-(k ^ 2) * (Δ / 2) ^ 2) = η := by
    have harg : -(k ^ 2) * (Δ / 2) ^ 2 = -Real.log (4 * γ / ε) := by
      have hsq : (Real.sqrt (Real.log (4 * γ / ε))) ^ 2 = Real.log (4 * γ / ε) :=
        Real.sq_sqrt (by linarith)
      have hΔne : Δ ≠ 0 := ne_of_gt hΔ_pos
      calc -(k ^ 2) * (Δ / 2) ^ 2
          = -(((2 / Δ) ^ 2 * (Δ / 2) ^ 2) * (Real.sqrt (Real.log (4 * γ / ε))) ^ 2) := by
            simp only [k]; ring
        _ = -Real.log (4 * γ / ε) := by rw [hsq]; field_simp [hΔne]
    rw [harg, Real.exp_neg, Real.exp_log (by positivity)]
    simp only [η]
    field_simp [ne_of_gt hε0, show γ ≠ 0 by linarith]
  have hrect_range : ∀ x : ℝ, 0 ≤ rect x ∧ rect x ≤ 1 := by
    intro x
    have hle : (x - t₀) / 2 ≤ (x + t₀) / 2 := by linarith
    have h1 : 0 ≤ scaledErf k ((x + t₀) / 2) - scaledErf k ((x - t₀) / 2) :=
      sub_nonneg.mpr (scaledErf_mono (le_of_lt hk_pos) hle)
    have hbd : ∀ u : ℝ, |scaledErf k u| ≤ 1 := fun u ↦ by
      rcases le_total 0 u with hu | hu
      · have hb := scaledErf_bounds hk_pos hu
        have he1 : Real.exp (-(k ^ 2) * u ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg k, sq_nonneg u])
        exact abs_le.mpr ⟨by linarith [hb.1], hb.2⟩
      · have hb := scaledErf_bounds hk_pos (neg_nonneg.mpr hu)
        have he1 : Real.exp (-(k ^ 2) * (-u) ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg k, sq_nonneg u])
        rw [← neg_neg u, scaledErf_neg, abs_neg]
        exact abs_le.mpr ⟨by linarith [hb.1], hb.2⟩
    have h2 : scaledErf k ((x + t₀) / 2) - scaledErf k ((x - t₀) / 2) ≤ 2 := by
      linarith [(abs_le.mp (hbd ((x + t₀) / 2))).2, (abs_le.mp (hbd ((x - t₀) / 2))).1]
    exact ⟨by simp [rect]; linarith, by simp [rect]; linarith⟩
  have hrect_inner : ∀ x : ℝ, |x| ≤ (1 - δ) / γ → 1 - η ≤ rect x := by
    intro x hx
    have hxI := abs_le.mp hx
    have hp : Δ / 2 ≤ (x + t₀) / 2 := by
      simp only [t₀, Δ]
      have : (1 - δ) / γ = (1 - 3 * δ / 4) / γ - δ / (4 * γ) := by
        field_simp [show γ ≠ 0 by linarith]; ring
      linarith
    have hm : Δ / 2 ≤ (t₀ - x) / 2 := by
      simp only [t₀, Δ]
      have : (1 - δ) / γ = (1 - 3 * δ / 4) / γ - δ / (4 * γ) := by
        field_simp [show γ ≠ 0 by linarith]; ring
      linarith
    have h1 := (scaledErf_bounds hk_pos (by linarith : 0 ≤ Δ / 2)).1
    have hp_e : 1 - η ≤ scaledErf k ((x + t₀) / 2) := by
      rw [← htail_val]
      exact h1.trans (scaledErf_mono (le_of_lt hk_pos) hp)
    have hm_e : 1 - η ≤ -scaledErf k ((x - t₀) / 2) := by
      have hneg : -scaledErf k ((x - t₀) / 2) = scaledErf k ((t₀ - x) / 2) := by
        rw [← scaledErf_neg]; congr 1; ring
      rw [hneg, ← htail_val]
      exact h1.trans (scaledErf_mono (le_of_lt hk_pos) hm)
    simp only [rect]
    linarith
  have hrect_outer : ∀ x : ℝ, (1 - δ / 2) / γ ≤ |x| → rect x ≤ η / 2 := by
    intro x hx
    have h1 := (scaledErf_bounds hk_pos (by linarith : 0 ≤ Δ / 2)).1
    have hle1 : ∀ u : ℝ, 0 ≤ u → scaledErf k u ≤ 1 := fun u hu ↦
      (scaledErf_bounds hk_pos hu).2
    have hcase_pos : ∀ y : ℝ, (1 - δ / 2) / γ ≤ y → rect y ≤ η / 2 := by
      intro y hy
      have hm : Δ / 2 ≤ (y - t₀) / 2 := by
        simp only [t₀, Δ]
        have : (1 - δ / 2) / γ = (1 - 3 * δ / 4) / γ + δ / (4 * γ) := by
          field_simp [show γ ≠ 0 by linarith]; ring
        linarith
      have hlo : 1 - η ≤ scaledErf k ((y - t₀) / 2) := by
        rw [← htail_val]
        exact h1.trans (scaledErf_mono (le_of_lt hk_pos) hm)
      have hhi : scaledErf k ((y + t₀) / 2) ≤ 1 := hle1 _ (by linarith)
      simp only [rect]
      linarith
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hx
      exact hcase_pos x hx
    · rw [abs_of_neg hx0] at hx
      have heven : rect (-x) = rect x := by
        simp only [rect]
        have h1' : (-x + t₀) / 2 = -((x - t₀) / 2) := by ring
        have h2' : (-x - t₀) / 2 = -((x + t₀) / 2) := by ring
        rw [h1', h2', scaledErf_neg, scaledErf_neg]
        ring
      rw [← heven]
      exact hcase_pos (-x) hx
  refine ⟨R, hR_even, ?_, ?_, ?_, ?_⟩
  · have hlog_eq : Real.log (8 / η) = Real.log (32 * γ / ε) := by
      congr 1; simp only [η]; field_simp [ne_of_gt hε0, show γ ≠ 0 by linarith]; ring
    have hlog_le : Real.log (4 * γ / ε) ≤ Real.log (32 * γ / ε) :=
      Real.log_le_log (by positivity) (by rw [div_le_div_iff_of_pos_right hε0]; linarith)
    have hL32_pos : 0 < Real.log (32 * γ / ε) := lt_of_lt_of_le (by linarith) hlog_le
    have hsqrt_prod : Real.sqrt (Real.log (4 * γ / ε)) * Real.sqrt (Real.log (32 * γ / ε)) ≤
        Real.log (32 * γ / ε) := by
      calc Real.sqrt (Real.log (4 * γ / ε)) * Real.sqrt (Real.log (32 * γ / ε))
          ≤ Real.sqrt (Real.log (32 * γ / ε)) * Real.sqrt (Real.log (32 * γ / ε)) :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hlog_le) (Real.sqrt_nonneg _)
        _ = Real.log (32 * γ / ε) := Real.mul_self_sqrt (le_of_lt hL32_pos)
    have hk_eq : k = 8 * (γ / δ) * Real.sqrt (Real.log (4 * γ / ε)) := by
      simp only [k, Δ]; field_simp [ne_of_gt hδ0, show γ ≠ 0 by linarith]; ring
    have hdeg_cast : (R.natDegree : ℝ) ≤ (E.natDegree : ℝ) := by exact_mod_cast hR_deg
    have hγδ_ge2 : (2 : ℝ) ≤ γ / δ := by rw [le_div_iff₀ hδ0]; linarith
    rw [hlog_eq] at hE_deg
    calc (R.natDegree : ℝ)
        ≤ 25 * k * Real.sqrt (Real.log (32 * γ / ε)) +
            25 * Real.log (32 * γ / ε) + 10 := by linarith
      _ = 200 * (γ / δ) * (Real.sqrt (Real.log (4 * γ / ε)) *
            Real.sqrt (Real.log (32 * γ / ε))) + 25 * Real.log (32 * γ / ε) + 10 := by
          rw [hk_eq]; ring
      _ ≤ 200 * (γ / δ) * Real.log (32 * γ / ε) + 25 * Real.log (32 * γ / ε) + 10 := by
          nlinarith [mul_nonneg (show 0 ≤ 200 * (γ / δ) by positivity)
            (sub_nonneg.mpr hsqrt_prod)]
      _ ≤ 1200 * (γ / δ) * Real.log (32 * γ / ε) + 19 := by
          nlinarith [mul_le_mul_of_nonneg_right hγδ_ge2 (le_of_lt hL32_pos)]
  · intro x hx
    have hRa := hR_approx x hx
    have hrr := hrect_range x
    have h1 := (abs_le.mp hRa).1
    have h2 := (abs_le.mp hRa).2
    exact abs_le.mpr ⟨by linarith only [h2, hrr.1], by linarith only [h1, hrr.2]⟩
  · intro x hx houter
    have hRa := hR_approx x hx
    have hro := hrect_outer x houter
    have hrr := hrect_range x
    have h1 := (abs_le.mp hRa).1
    have h2 := (abs_le.mp hRa).2
    exact abs_le.mpr ⟨by linarith only [h2, hrr.1, hη_pos], by linarith only [h1, hro, hη_pos]⟩
  · intro x hx
    have hx1 : x ∈ Set.Icc (-1 : ℝ) 1 := by
      have hle1 : (1 - δ) / γ ≤ 1 := by
        rw [div_le_one (by linarith only [hγ])]; linarith only [hγ, hδ0]
      exact abs_le.mp (hx.trans hle1)
    have hRa := hR_approx x hx1
    have hri := hrect_inner x hx
    have hrr := hrect_range x
    have h1 := (abs_le.mp hRa).1
    have h2 := (abs_le.mp hRa).2
    exact abs_le.mpr ⟨by linarith only [h2, hri], by linarith only [h1, hrr.2, hη_pos]⟩

/-- **Uniform singular-value amplification polynomial** (for `lemma: amp_amp`, `main.tex:341-357`,
Gilyén et al. 2019 Theorem 30): for any `γ > 1`, `δ ∈ (0, 1/2)`, and `ε ∈ (0, 1/2)`, there exists
an odd polynomial `P` of degree `O((γ / δ) log(γ / ε))` satisfying `|P(x)| ≤ 1` for all
`x ∈ [-1, 1]` and `|P(x) - γ x| ≤ ε γ |x|` for all `|x| ≤ (1 - δ) / γ`. -/
theorem polyApprox_amp {γ δ ε : ℝ} (hγ : 1 < γ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ P : ℝ[X],
      (∀ x, P.eval (-x) = -P.eval x) ∧
      (P.natDegree : ℝ) ≤ 1200 * (γ / δ) * Real.log (32 * γ / ε) + 20 ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1) ∧
      ∀ x : ℝ, |x| ≤ (1 - δ) / γ → |P.eval x - γ * x| ≤ ε * γ * |x| := by
  obtain ⟨R, hR_even, hR_deg, hR_all, hR_outer, hR_inner⟩ := polyApprox_rect hγ hδ0 hδ1 hε0 hε1
  set η : ℝ := ε / (4 * γ)
  let P : ℝ[X] := C ((1 - ε / 2) * γ) * X * R
  have hP_odd : ∀ x : ℝ, P.eval (-x) = -P.eval x := fun x ↦ by
    simp only [P, eval_mul, eval_C, eval_X, hR_even]
    ring
  have hP_deg : P.natDegree ≤ R.natDegree + 1 := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    have hcx : (C ((1 - ε / 2) * γ) * X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    omega
  refine ⟨P, hP_odd, ?_, ?_, ?_⟩
  · have hcast : (P.natDegree : ℝ) ≤ (R.natDegree : ℝ) + 1 := by exact_mod_cast hP_deg
    linarith only [hcast, hR_deg]
  · intro x hx
    have hPe : P.eval x = (1 - ε / 2) * γ * x * R.eval x := by
      simp only [P, eval_mul, eval_C, eval_X]
    rw [hPe, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by linarith only [hε1] : 0 ≤ 1 - ε / 2),
      abs_of_nonneg (by linarith only [hγ] : 0 ≤ γ)]
    by_cases hmid : |x| ≤ (1 - δ / 2) / γ
    · have hRle : |R.eval x| ≤ 1 + η := hR_all x hx
      have hgx : γ * |x| ≤ 1 - δ / 2 := by
        rwa [le_div_iff₀ (by linarith only [hγ] : 0 < γ), mul_comm] at hmid
      have hη_le_e4 : η ≤ ε / 4 := by
        simp only [η]
        exact div_le_div_of_nonneg_left (le_of_lt hε0) (by norm_num) (by linarith only [hγ])
      have hprod : (1 - ε / 2) * (1 + η) ≤ 1 := by
        have h1 : (1 - ε / 2) * (1 + η) ≤ (1 - ε / 2) * (1 + ε / 4) :=
          mul_le_mul_of_nonneg_left (by linarith only [hη_le_e4]) (by linarith only [hε1])
        have h2 : (1 - ε / 2) * (1 + ε / 4) = 1 - ε / 4 - ε ^ 2 / 8 := by ring
        have hsq : 0 ≤ ε ^ 2 / 8 := by positivity
        linarith only [h1, h2, hsq, hε0]
      calc (1 - ε / 2) * γ * |x| * |R.eval x|
          = (1 - ε / 2) * (γ * |x|) * |R.eval x| := by ring
        _ ≤ (1 - ε / 2) * 1 * (1 + η) := by
            have h1 : (1 - ε / 2) * (γ * |x|) ≤ (1 - ε / 2) * 1 :=
              mul_le_mul_of_nonneg_left (by linarith only [hgx, hδ0]) (by linarith only [hε1])
            exact mul_le_mul h1 hRle (abs_nonneg _) (by linarith only [hε1])
        _ = (1 - ε / 2) * (1 + η) := by ring
        _ ≤ 1 := hprod
    · push Not at hmid
      have hRle : |R.eval x| ≤ 2 * η := hR_outer x hx (le_of_lt hmid)
      have hx1 : |x| ≤ 1 := abs_le.mpr hx
      have h2γ_η : γ * (2 * η) = ε / 2 := by
        simp only [η]; field_simp [show γ ≠ 0 by linarith only [hγ]]; ring
      calc (1 - ε / 2) * γ * |x| * |R.eval x|
          ≤ 1 * γ * 1 * (2 * η) := by
            have h1 : (1 - ε / 2) * γ ≤ 1 * γ :=
              mul_le_mul_of_nonneg_right (by linarith only [hε0]) (by linarith only [hγ])
            have h2 : (1 - ε / 2) * γ * |x| ≤ 1 * γ * 1 :=
              mul_le_mul h1 hx1 (abs_nonneg _) (by linarith only [hγ])
            exact mul_le_mul h2 hRle (abs_nonneg _) (by linarith only [hγ])
        _ = ε / 2 := by linarith only [h2γ_η]
        _ ≤ 1 := by linarith only [hε1]
  · intro x hx
    have hRdiff : |R.eval x - 1| ≤ 2 * η := hR_inner x hx
    have h2η_le : 2 * η ≤ ε / 2 := by
      simp only [η]; rw [show 2 * (ε / (4 * γ)) = ε / (2 * γ) by ring]
      exact div_le_div_of_nonneg_left (le_of_lt hε0) (by norm_num) (by linarith only [hγ])
    have hPdiff : P.eval x - γ * x = γ * x * ((1 - ε / 2) * R.eval x - 1) := by
      simp only [P, eval_mul, eval_C, eval_X]; ring
    rw [hPdiff, abs_mul, abs_mul, abs_of_nonneg (by linarith only [hγ] : 0 ≤ γ)]
    have hfac : |(1 - ε / 2) * R.eval x - 1| ≤ ε := by
      have hrew : (1 - ε / 2) * R.eval x - 1 = (1 - ε / 2) * (R.eval x - 1) - ε / 2 := by ring
      rw [hrew]
      have h1 : |(1 - ε / 2) * (R.eval x - 1)| ≤ ε / 2 := by
        rw [abs_mul, abs_of_nonneg (by linarith only [hε1] : 0 ≤ 1 - ε / 2)]
        calc (1 - ε / 2) * |R.eval x - 1|
            ≤ 1 * (2 * η) := mul_le_mul (by linarith only [hε0]) hRdiff (abs_nonneg _)
                (by linarith only [hε1])
          _ = 2 * η := one_mul _
          _ ≤ ε / 2 := h2η_le
      have h2 := abs_sub ((1 - ε / 2) * (R.eval x - 1)) (ε / 2)
      rw [abs_of_nonneg (by linarith only [hε0] : 0 ≤ ε / 2)] at h2
      linarith only [h1, h2]
    calc γ * |x| * |(1 - ε / 2) * R.eval x - 1|
        ≤ γ * |x| * ε := mul_le_mul_of_nonneg_left hfac
            (mul_nonneg (by linarith only [hγ]) (abs_nonneg _))
      _ = ε * γ * |x| := by ring

end Papers.arxiv_2407_11744
