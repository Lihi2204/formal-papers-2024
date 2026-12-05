module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Łoś, Tomasz Służalec, Maciej
   Paszyński, Eirik Valseth, "Stabilization of isogeometric finite element method with optimal
   test functions computed from $L_2$ norm residual minimization", arXiv:2411.15565 (v1),
   https://arxiv.org/abs/2411.15565. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.LegendreProjection
public import Papers.arxiv_2411_15565.ErikssonJohnsonAndSplines
public import Papers.arxiv_2411_15565.OptimalTesting

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Polynomial, B-Spline, Gradient, and Laplacian $L^2$ Inverse Inequalities

Formalizes Section 3 Lemma 1 (`\label{lem:inverse-ineq}`, `arxiv.tex` lines 851–905) of
`arXiv:2411.15565v1`:
1. **1D Legendre–Markov polynomial $L^2$ inverse inequality**: `derivative_legendre_eval`,
   `integral_derivative_poly_sq_le_Icc_neg_one_one`, and `integral_derivative_poly_sq_le_unit`
   ($\|P'\|_{L^2(0, 1)}^2 \le 12 p^4 \|P\|_{L^2(0, 1)}^2$).
2. **1D uniform-mesh piecewise polynomials and B-spline piece degree**:
   `exists_poly_eqOn_Ioo_bspline_basis`, `interval_poly_deriv_sq_le`, `IsUniformPiecewisePoly1D`,
   `isUniformPiecewisePoly1D_clampedBSpline`, and `integral_deriv_sq_le_of_isUniformPiecewisePoly1D`
   ($\|f'\|_{L^2(0, 1)}^2 \le (12 p^4 / h^2) \|f\|_{L^2(0, 1)}^2$).
3. **Multidimensional gradient inverse inequality on $(0, 1)^d$ and $(0, L)^d$**:
   `integral_partialDeriv_sq_le_boxClosed`, `integral_norm_spatialGrad_sq_le_boxClosed_one`, and
   `integral_norm_spatialGrad_sq_le_boxClosed`
   ($\|\nabla v\|_{L^2((0, L)^d)}^2 \le (2\sqrt{3d}\,p^2 / h)^2 \|v\|_{L^2((0, L)^d)}^2$).
4. **Laplacian inverse inequality and Erratum 6 witness**:
   `laplacian_sq_le_sum_norm_spatialGrad_partialDeriv_sq`,
   `laplacian_sq_le_grad_h1_printed_false_witness` (2D quadratic counterexample to the unscaled
   inequality $\|\Delta v\|_{L^2}^2 \le |\nabla v|_{H^1}^2$ printed at `arxiv.tex` line 893),
   `laplacian_l2_inverse_ineq`, and `boxL2NormSq_laplacian_le_inverse`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_15565

open InnerProductSpace Laplacian MeasureTheory PaperLib.Analysis Set
open scoped ContDiff Polynomial Real Topology

/-! ### 1. 1D Legendre–Markov Polynomial $L^2$ Inverse Inequality -/

section LegendreMarkov1D

private lemma eval_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (t : ℝ) :
    (∑ i ∈ s, f i).eval t = ∑ i ∈ s, (f i).eval t :=
  map_sum (Polynomial.evalRingHom t) f s

private lemma continuous_sum_fn {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x : α ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_poly_eval (P : ℝ[X]) : Continuous fun t : ℝ ↦ P.eval t := by
  rw [show (fun t : ℝ ↦ P.eval t) = fun t ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * t ^ i
    from funext fun t ↦ P.eval_eq_sum_range t]
  exact continuous_sum_fn _ fun i _ ↦ continuous_const.mul (continuous_id.pow i)

/-- Expansion of the derivative of the `k`-th Legendre polynomial in lower-degree Legendre
polynomials: $P_k'(t) = \sum_{j < k,\, k - j \text{ odd}} (2j + 1) P_j(t)$. -/
theorem derivative_legendre_eval (k : ℕ) (t : ℝ) :
    (Polynomial.derivative (Polynomial.legendre k)).eval t =
      ∑ j ∈ Finset.range k,
        if Odd (k - j) then (2 * (j : ℝ) + 1) * (Polynomial.legendre j).eval t else 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | n
    · simp
    · simp [Polynomial.legendre_one]
    · have hrec := congr_arg (Polynomial.eval t) (Polynomial.derivative_legendre_succ_two_sub n)
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at hrec
      have hsub : (Polynomial.derivative (Polynomial.legendre (n + 2))).eval t =
          (Polynomial.derivative (Polynomial.legendre n)).eval t +
            (2 * (n : ℝ) + 3) * (Polynomial.legendre (n + 1)).eval t := by linarith
      rw [show n + 1 + 1 = n + 2 by omega, hsub, ih n (by omega),
        Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [show n + 1 + 1 - (n + 1) = 1 by omega, show n + 1 + 1 - n = 2 by omega,
        show Odd (1 : ℕ) from ⟨0, by ring⟩, ↓reduceIte, show ¬ Odd (2 : ℕ) by decide, add_zero]
      have hcongr : (∑ j ∈ Finset.range n,
          if Odd (n - j) then (2 * (j : ℝ) + 1) * (Polynomial.legendre j).eval t else 0) =
          ∑ j ∈ Finset.range n,
            if Odd (n + 2 - j) then (2 * (j : ℝ) + 1) * (Polynomial.legendre j).eval t else 0 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j < n := Finset.mem_range.mp hj
        have hodd : Odd (n + 2 - j) ↔ Odd (n - j) := by
          rw [show n + 2 - j = (n - j) + 2 by omega]
          exact ⟨fun ⟨m, hm⟩ ↦ ⟨m - 1, by omega⟩, fun ⟨m, hm⟩ ↦ ⟨m + 1, by omega⟩⟩
        simp only [hodd]
      rw [hcongr]; push_cast; ring

private lemma odd_legendre_weight_sum (m : ℕ) :
    2 * ∑ j ∈ Finset.range m, (if Odd (m - j) then 2 * j + 1 else 0) = m * (m + 1) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | k
    · simp
    · simp
    · rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [show k + 1 + 1 - (k + 1) = 1 by omega, show k + 1 + 1 - k = 2 by omega,
        show Odd (1 : ℕ) from ⟨0, by ring⟩, ↓reduceIte, show ¬ Odd (2 : ℕ) by decide, add_zero]
      have hcongr : (∑ j ∈ Finset.range k, if Odd (k + 2 - j) then 2 * j + 1 else 0) =
          ∑ j ∈ Finset.range k, if Odd (k - j) then 2 * j + 1 else 0 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j < k := Finset.mem_range.mp hj
        have hodd : Odd (k + 2 - j) ↔ Odd (k - j) := by
          rw [show k + 2 - j = (k - j) + 2 by omega]
          exact ⟨fun ⟨r, hr⟩ ↦ ⟨r - 1, by omega⟩, fun ⟨r, hr⟩ ↦ ⟨r + 1, by omega⟩⟩
        simp only [hodd]
      rw [hcongr, mul_add]
      have hih := ih k (by omega)
      linarith

private lemma legendre_deriv_weight_sum_le (p : ℕ) :
    ∑ j ∈ Finset.range (p + 1), (2 * (j : ℝ) + 1) *
      ∑ k ∈ Finset.Ico (j + 1) (p + 1), (if Odd (k - j) then 2 * (k : ℝ) + 1 else 0) ≤
        ((p : ℝ) * (p + 1)) ^ 2 := by
  suffices hnat : ∑ j ∈ Finset.range (p + 1), (2 * j + 1) *
      ∑ k ∈ Finset.Ico (j + 1) (p + 1), (if Odd (k - j) then 2 * k + 1 else 0) ≤
        (p * (p + 1)) ^ 2 by exact_mod_cast hnat
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero]
    set A : ℕ := ∑ j ∈ Finset.range (p + 1), (2 * j + 1) *
      ∑ k ∈ Finset.Ico (j + 1) (p + 1), if Odd (k - j) then 2 * k + 1 else 0
    set B : ℕ := ∑ j ∈ Finset.range (p + 1), if Odd (p + 1 - j) then 2 * j + 1 else 0
    have hsum_eq : (∑ j ∈ Finset.range (p + 1), (2 * j + 1) *
        ∑ k ∈ Finset.Ico (j + 1) (p + 2), if Odd (k - j) then 2 * k + 1 else 0) =
        A + (2 * (p + 1) + 1) * B := by
      dsimp only [A, B]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjp : j + 1 ≤ p + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      rw [show p + 2 = (p + 1) + 1 by omega, Finset.sum_Ico_succ_top hjp, mul_add]
      congr 1; split_ifs <;> ring
    rw [hsum_eq]
    have hodd : 2 * B = (p + 1) * (p + 2) := odd_legendre_weight_sum (p + 1)
    have h2 : 2 * (A + (2 * (p + 1) + 1) * B) ≤ 2 * ((p + 1) * (p + 1 + 1)) ^ 2 := by
      have hmul : (2 * (p + 1) + 1) * (2 * B) =
          (2 * p + 3) * ((p + 1) * (p + 2)) := by rw [hodd]; ring
      nlinarith
    omega

private lemma integral_sum_legendre_sq (n : ℕ) (d : ℕ → ℝ) :
    ∫ t in (-1 : ℝ)..1,
        ((∑ k ∈ Finset.range n, Polynomial.C (d k) * Polynomial.legendre k).eval t) ^ 2 =
      ∑ k ∈ Finset.range n, d k ^ 2 * (2 / (2 * (k : ℝ) + 1)) := by
  have heq : (fun t : ℝ ↦
      ((∑ k ∈ Finset.range n, Polynomial.C (d k) * Polynomial.legendre k).eval t) ^ 2) =
      fun t ↦ ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n,
        (d k * d j) * ((Polynomial.legendre k).eval t * (Polynomial.legendre j).eval t) := by
    ext t; rw [eval_finset_sum_poly, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C]; ring
  have hcont_inner : ∀ k j : ℕ, Continuous fun t : ℝ ↦
      (d k * d j) * ((Polynomial.legendre k).eval t * (Polynomial.legendre j).eval t) :=
    fun k j ↦ continuous_const.mul
      ((continuous_poly_eval (Polynomial.legendre k)).mul
        (continuous_poly_eval (Polynomial.legendre j)))
  rw [heq, intervalIntegral.integral_finsetSum fun k _ ↦
    (continuous_sum_fn _ fun j _ ↦ hcont_inner k j).intervalIntegrable (-1) 1]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hcont_inner k j).intervalIntegrable (-1) 1]
  simp_rw [intervalIntegral.integral_const_mul, Polynomial.integral_legendre_mul_legendre]
  rw [Finset.sum_eq_single k (fun _ _ hjk ↦ by simp [Ne.symm hjk]) (fun hnot ↦ absurd hk hnot)]
  simp [sq]

/-- $L^2([-1, 1])$ Legendre–Markov derivative inequality: for any `Q : ℝ[X]` with `Q.natDegree ≤ p`,
$\int_{-1}^1 Q'(t)^2\,dt \le (p(p+1))^2 \int_{-1}^1 Q(t)^2\,dt$. -/
theorem integral_derivative_poly_sq_le_Icc_neg_one_one {p : ℕ} {Q : ℝ[X]} (hQ : Q.natDegree ≤ p) :
    ∫ t in (-1 : ℝ)..1, ((Polynomial.derivative Q).eval t) ^ 2 ≤
      ((p : ℝ) * (p + 1)) ^ 2 * ∫ t in (-1 : ℝ)..1, (Q.eval t) ^ 2 := by
  have hQ_deg : Q.degree < ((p + 1 : ℕ) : WithBot ℕ) := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · rw [Polynomial.degree_eq_natDegree hQ0, Nat.cast_lt]; omega
  obtain ⟨c, hc⟩ := Polynomial.exists_eq_sum_legendre hQ_deg
  let d : ℕ → ℝ := fun j ↦ (2 * (j : ℝ) + 1) *
    ∑ k ∈ Finset.Ico (j + 1) (p + 1), if Odd (k - j) then c k else 0
  have hdQ : ∀ t : ℝ, (Polynomial.derivative Q).eval t =
      (∑ j ∈ Finset.range (p + 1), Polynomial.C (d j) * Polynomial.legendre j).eval t := by
    intro t
    have hder : Polynomial.derivative Q = ∑ k ∈ Finset.range (p + 1),
        Polynomial.C (c k) * Polynomial.derivative (Polynomial.legendre k) := by
      rw [hc, map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp
    rw [hder, eval_finset_sum_poly, eval_finset_sum_poly]
    simp_rw [Polynomial.eval_mul, Polynomial.eval_C, derivative_legendre_eval, Finset.mul_sum]
    have hsplit : ∀ k ∈ Finset.range (p + 1),
        (∑ j ∈ Finset.range k, c k *
          if Odd (k - j) then (2 * (j : ℝ) + 1) * (Polynomial.legendre j).eval t else 0) =
        ∑ j ∈ Finset.range (p + 1), if j < k then c k *
          (if Odd (k - j) then
            (2 * (j : ℝ) + 1) * (Polynomial.legendre j).eval t else 0) else 0 := by
      intro k hk
      have hfilt : Finset.range k = (Finset.range (p + 1)).filter (· < k) := by
        ext j; simp only [Finset.mem_range, Finset.mem_filter]
        have := Finset.mem_range.mp hk; omega
      rw [hfilt, Finset.sum_filter]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [d]; rw [Finset.mul_sum, Finset.sum_mul]
    have hico : (∑ k ∈ Finset.range (p + 1), if j < k then c k *
        (if Odd (k - j) then (2 * (j : ℝ) + 1) * (Polynomial.legendre j).eval t else 0) else 0) =
        ∑ k ∈ Finset.Ico (j + 1) (p + 1), c k *
          (if Odd (k - j) then (2 * (j : ℝ) + 1) * (Polynomial.legendre j).eval t else 0) := by
      have hfilt : Finset.Ico (j + 1) (p + 1) = (Finset.range (p + 1)).filter (fun k ↦ j < k) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt, Finset.sum_filter]
    rw [hico]; exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  have hL : ∫ t in (-1 : ℝ)..1, ((Polynomial.derivative Q).eval t) ^ 2 =
      ∑ j ∈ Finset.range (p + 1), (2 * (2 * (j : ℝ) + 1)) *
        (∑ k ∈ Finset.Ico (j + 1) (p + 1), if Odd (k - j) then c k else 0) ^ 2 := by
    simp_rw [hdQ]; rw [integral_sum_legendre_sq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [d]
    have hj_pos : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
    field_simp [hj_pos.ne']
  have hR : ∫ t in (-1 : ℝ)..1, (Q.eval t) ^ 2 =
      ∑ k ∈ Finset.range (p + 1), c k ^ 2 * (2 / (2 * (k : ℝ) + 1)) := by
    conv_lhs => rw [hc]; exact integral_sum_legendre_sq (p + 1) c
  rw [hL, hR]
  set I_Q : ℝ := ∑ k ∈ Finset.range (p + 1), c k ^ 2 * (2 / (2 * (k : ℝ) + 1))
  have hI_Q_nn : 0 ≤ I_Q := Finset.sum_nonneg fun k _ ↦ by positivity
  calc
    ∑ j ∈ Finset.range (p + 1), (2 * (2 * (j : ℝ) + 1)) *
        (∑ k ∈ Finset.Ico (j + 1) (p + 1), if Odd (k - j) then c k else 0) ^ 2
      ≤ ∑ j ∈ Finset.range (p + 1), (2 * (2 * (j : ℝ) + 1)) *
          ((∑ k ∈ Finset.Ico (j + 1) (p + 1),
              if Odd (k - j) then (2 * (k : ℝ) + 1) / 2 else 0) * I_Q) := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
        let a : ℕ → ℝ := fun k ↦ if Odd (k - j) then Real.sqrt ((2 * (k : ℝ) + 1) / 2) else 0
        let b : ℕ → ℝ := fun k ↦ c k * Real.sqrt (2 / (2 * (k : ℝ) + 1))
        have hab : ∀ k ∈ Finset.Ico (j + 1) (p + 1),
            (if Odd (k - j) then c k else 0) = a k * b k := fun k _ ↦ by
          dsimp only [a, b]; split_ifs with hodd
          · have hk_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
            rw [← mul_assoc, mul_comm (Real.sqrt _), mul_assoc, ← Real.sqrt_mul (by positivity),
              show ((2 * (k : ℝ) + 1) / 2) * (2 / (2 * (k : ℝ) + 1)) = 1 by field_simp [hk_pos.ne'],
              Real.sqrt_one, mul_one]
          · simp
        have ha_sq : (∑ k ∈ Finset.Ico (j + 1) (p + 1), a k ^ 2) =
            ∑ k ∈ Finset.Ico (j + 1) (p + 1), if Odd (k - j) then (2 * (k : ℝ) + 1) / 2 else 0 :=
          Finset.sum_congr rfl fun k _ ↦ by
            dsimp only [a]; split_ifs <;> [exact Real.sq_sqrt (by positivity); simp]
        have hb_sq : (∑ k ∈ Finset.Ico (j + 1) (p + 1), b k ^ 2) ≤ I_Q := by
          have hsub : Finset.Ico (j + 1) (p + 1) ⊆ Finset.range (p + 1) := by
            intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
          exact (Finset.sum_congr rfl fun k _ ↦ by
            dsimp only [b]; rw [mul_pow, Real.sq_sqrt (by positivity)]).trans_le
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
        rw [Finset.sum_congr rfl hab]
        exact (Finset.sum_mul_sq_le_sq_mul_sq _ a b).trans
          (by rw [ha_sq]; exact mul_le_mul_of_nonneg_left hb_sq (by positivity))
    _ = ∑ j ∈ Finset.range (p + 1),
          ((2 * (j : ℝ) + 1) *
            ∑ k ∈ Finset.Ico (j + 1) (p + 1),
              if Odd (k - j) then 2 * (k : ℝ) + 1 else 0) * I_Q :=
        Finset.sum_congr rfl fun j _ ↦ by
          have h2 : 2 * ∑ k ∈ Finset.Ico (j + 1) (p + 1),
              (if Odd (k - j) then (2 * (k : ℝ) + 1) / 2 else 0) =
              ∑ k ∈ Finset.Ico (j + 1) (p + 1), if Odd (k - j) then 2 * (k : ℝ) + 1 else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> ring
          calc
            2 * (2 * (j : ℝ) + 1) *
                ((∑ k ∈ Finset.Ico (j + 1) (p + 1),
                  if Odd (k - j) then (2 * (k : ℝ) + 1) / 2 else 0) * I_Q)
              = ((2 * (j : ℝ) + 1) * (2 * ∑ k ∈ Finset.Ico (j + 1) (p + 1),
                  if Odd (k - j) then (2 * (k : ℝ) + 1) / 2 else 0)) * I_Q := by ring
            _ = ((2 * (j : ℝ) + 1) * ∑ k ∈ Finset.Ico (j + 1) (p + 1),
                  if Odd (k - j) then 2 * (k : ℝ) + 1 else 0) * I_Q := by rw [h2]
    _ = (∑ j ∈ Finset.range (p + 1), (2 * (j : ℝ) + 1) *
          ∑ k ∈ Finset.Ico (j + 1) (p + 1), if Odd (k - j) then 2 * (k : ℝ) + 1 else 0) * I_Q :=
        (Finset.sum_mul _ _ I_Q).symm
    _ ≤ ((p : ℝ) * (p + 1)) ^ 2 * I_Q :=
        mul_le_mul_of_nonneg_right (legendre_deriv_weight_sum_le p) hI_Q_nn

private lemma integral_derivative_poly_sq_le_unit_of_natDegree_le_one
    {P : ℝ[X]} (hP : P.natDegree ≤ 1) :
    ∫ x in (0 : ℝ)..1, ((Polynomial.derivative P).eval x) ^ 2 ≤
      12 * ∫ x in (0 : ℝ)..1, (P.eval x) ^ 2 := by
  set a : ℝ := P.coeff 0; set b : ℝ := P.coeff 1
  have hP_eval : ∀ x : ℝ, P.eval x = a + b * x := fun x ↦ by
    rw [P.eval_eq_sum_range' (by omega : P.natDegree < 2), Finset.sum_range_succ,
      Finset.sum_range_one]; simp [a, b, mul_comm]
  have hdP_eval : ∀ x : ℝ, (Polynomial.derivative P).eval x = b := fun x ↦ by
    have hhd : HasDerivAt (fun t : ℝ ↦ P.eval t) b x :=
      (((hasDerivAt_const x a).add ((hasDerivAt_id x).const_mul b)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hP_eval)).congr_deriv (by ring)
    rw [← (P.hasDerivAt x).unique hhd]
  have hR : ∫ x in (0 : ℝ)..1, (P.eval x) ^ 2 = (a + b / 2) ^ 2 + b ^ 2 / 12 := by
    let F : ℝ → ℝ := fun x ↦ a ^ 2 * x + a * b * x ^ 2 + (b ^ 2 / 3) * x ^ 3
    have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((P.eval x) ^ 2) x := fun x _ ↦ by
      refine ((((hasDerivAt_const x (a ^ 2)).mul (hasDerivAt_id x)).add
        ((hasDerivAt_const x (a * b)).mul (hasDerivAt_pow 2 x))).add
        ((hasDerivAt_const x (b ^ 2 / 3)).mul (hasDerivAt_pow 3 x))).congr_deriv ?_
      rw [hP_eval]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (((continuous_poly_eval P).pow 2).intervalIntegrable 0 1)]
    dsimp only [F]; ring
  simp only [hdP_eval, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, hR]
  nlinarith [sq_nonneg (a + b / 2)]

/-- $L^2([0, 1])$ Legendre–Markov polynomial inverse inequality: for all `p : ℕ` and `P : ℝ[X]`
with `P.natDegree ≤ p`, $\int_0^1 P'(x)^2\,dx \le 12 p^4 \int_0^1 P(x)^2\,dx$. -/
theorem integral_derivative_poly_sq_le_unit {p : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ p) :
    ∫ x in (0 : ℝ)..1, ((Polynomial.derivative P).eval x) ^ 2 ≤
      12 * (p : ℝ) ^ 4 * ∫ x in (0 : ℝ)..1, (P.eval x) ^ 2 := by
  rcases eq_or_ne p 0 with rfl | hp0
  · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hP); simp
  rcases eq_or_ne p 1 with rfl | hp1
  · simpa using integral_derivative_poly_sq_le_unit_of_natDegree_le_one hP
  have hp2 : 2 ≤ p := by omega
  let Q : ℝ[X] := P.comp (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1))
  have hQ_deg : Q.natDegree ≤ p :=
    Polynomial.natDegree_comp_le.trans
      ((Nat.mul_le_mul_left _ (by compute_degree!)).trans (by simpa))
  have hQ_eval : ∀ t : ℝ, Q.eval t = P.eval ((t + 1) / 2) := fun t ↦ by
    simp only [Q, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]; congr 1; ring
  have hdQ_eval : ∀ t : ℝ, (Polynomial.derivative Q).eval t =
      (1 / 2 : ℝ) * (Polynomial.derivative P).eval ((t + 1) / 2) := fun t ↦ by
    have hcomp : HasDerivAt ((fun x : ℝ ↦ P.eval x) ∘ fun s : ℝ ↦ (s + 1) / 2)
        ((Polynomial.derivative P).eval ((t + 1) / 2) * (1 / 2 : ℝ)) t :=
      (P.hasDerivAt ((t + 1) / 2)).comp t
        (by simpa using ((hasDerivAt_id t).add_const (1 : ℝ)).div_const 2 :
          HasDerivAt (fun s : ℝ ↦ (s + 1) / 2) (1 / 2 : ℝ) t)
    have hd2 := hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall hQ_eval)
    rw [(Q.hasDerivAt t).unique hd2]; ring
  have hchange_dP : ∫ x in (0 : ℝ)..1, ((Polynomial.derivative P).eval x) ^ 2 =
      2 * ∫ t in (-1 : ℝ)..1, ((Polynomial.derivative Q).eval t) ^ 2 := by
    have hsub := intervalIntegral.integral_comp_mul_sub (a := (0 : ℝ)) (b := 1)
      (fun t : ℝ ↦ ((Polynomial.derivative P).eval ((t + 1) / 2)) ^ 2)
      (by norm_num : (2 : ℝ) ≠ 0) 1
    simp only [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by ring, smul_eq_mul,
      show ∀ x : ℝ, (2 * x - 1 + 1) / 2 = x from fun _ ↦ by ring] at hsub
    simp_rw [show ∀ t : ℝ, ((Polynomial.derivative P).eval ((t + 1) / 2)) ^ 2 =
      4 * ((Polynomial.derivative Q).eval t) ^ 2 from fun t ↦ by rw [hdQ_eval t]; ring,
      intervalIntegral.integral_const_mul] at hsub
    linarith
  have hchange_P : ∫ x in (0 : ℝ)..1, (P.eval x) ^ 2 =
      (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, (Q.eval t) ^ 2 := by
    have hsub := intervalIntegral.integral_comp_mul_sub (a := (0 : ℝ)) (b := 1)
      (fun t : ℝ ↦ (P.eval ((t + 1) / 2)) ^ 2) (by norm_num : (2 : ℝ) ≠ 0) 1
    simp only [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by ring, smul_eq_mul,
      show ∀ x : ℝ, (2 * x - 1 + 1) / 2 = x from fun _ ↦ by ring, ← hQ_eval] at hsub
    linarith
  have hQ_int_nn : 0 ≤ ∫ t in (-1 : ℝ)..1, (Q.eval t) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hconst : 4 * ((p : ℝ) * (p + 1)) ^ 2 ≤ 12 * (p : ℝ) ^ 4 := by nlinarith
  rw [hchange_dP, hchange_P]
  have hneg := integral_derivative_poly_sq_le_Icc_neg_one_one hQ_deg
  nlinarith

end LegendreMarkov1D

/-! ### 2. 1D Uniform-Mesh Piecewise Polynomials and B-Spline Piece Degree -/

section UniformPiecewisePoly1D

/-- On any monotone knot sequence `k : ℕ → ℝ`, every Cox–de Boor B-spline `BSpline.basis k p i`
agrees with a real polynomial of degree at most `p` on each open knot span `(k m, k (m + 1))`. -/
theorem exists_poly_eqOn_Ioo_bspline_basis {k : ℕ → ℝ} (hk : Monotone k) (p i m : ℕ) :
    ∃ P : ℝ[X], P.natDegree ≤ p ∧
      ∀ x ∈ Set.Ioo (k m) (k (m + 1)), BSpline.basis k p i x = P.eval x := by
  induction p generalizing i with
  | zero =>
    by_cases hspan : k i ≤ k m ∧ k (m + 1) ≤ k (i + 1)
    · refine ⟨1, by simp, fun x hx ↦ ?_⟩
      simp [BSpline.basis_zero_apply, hspan.1.trans hx.1.le, hx.2.trans_le hspan.2]
    · refine ⟨0, by simp, fun x hx ↦ ?_⟩
      rw [BSpline.basis_zero_apply, Polynomial.eval_zero, ite_eq_right_iff]
      intro hmem; exfalso; apply hspan; refine ⟨?_, ?_⟩
      · by_contra hlt; push Not at hlt
        have him : m < i := by by_contra him'; exact not_le_of_gt hlt (hk (by omega))
        linarith [hx.2, hmem.1, hk (by omega : m + 1 ≤ i)]
      · by_contra hlt; push Not at hlt
        have him : i + 1 ≤ m := by by_contra him'; exact not_le_of_gt hlt (hk (by omega))
        linarith [hx.1, hmem.2, hk him]
  | succ p ih =>
    obtain ⟨P₁, hP₁_deg, hP₁_eq⟩ := ih i
    obtain ⟨P₂, hP₂_deg, hP₂_eq⟩ := ih (i + 1)
    let L₁ : ℝ[X] := if k (i + p + 1) = k i then 0 else
      Polynomial.C ((k (i + p + 1) - k i)⁻¹) * (Polynomial.X - Polynomial.C (k i))
    let L₂ : ℝ[X] := if k (i + p + 2) = k (i + 1) then 0 else
      Polynomial.C ((k (i + p + 2) - k (i + 1))⁻¹) * (Polynomial.C (k (i + p + 2)) - Polynomial.X)
    refine ⟨L₁ * P₁ + L₂ * P₂, ?_, fun x hx ↦ ?_⟩
    · have hL₁ : L₁.natDegree ≤ 1 := by dsimp only [L₁]; split_ifs <;> [simp; compute_degree!]
      have hL₂ : L₂.natDegree ≤ 1 := by dsimp only [L₂]; split_ifs <;> [simp; compute_degree!]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_mul_le).trans (by omega))
        ((Polynomial.natDegree_mul_le).trans (by omega)))
    · rw [BSpline.basis_succ_apply, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
        hP₁_eq x hx, hP₂_eq x hx]
      congr 1
      · dsimp only [L₁]; split_ifs <;> [simp; simp [div_eq_inv_mul, mul_comm]]
      · dsimp only [L₂]; split_ifs <;> [simp; simp [div_eq_inv_mul, mul_comm]]

/-- Scaled polynomial $L^2$ inverse inequality on `[a, a + h]` (`0 < h`):
$\int_a^{a+h} P'(x)^2\,dx \le (12 p^4 / h^2) \int_a^{a+h} P(x)^2\,dx$. -/
theorem interval_poly_deriv_sq_le {a h : ℝ} (hh : 0 < h) {p : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ p) :
    ∫ x in a..(a + h), ((Polynomial.derivative P).eval x) ^ 2 ≤
      (12 * (p : ℝ) ^ 4 / h ^ 2) * ∫ x in a..(a + h), (P.eval x) ^ 2 := by
  let Q : ℝ[X] := P.comp (Polynomial.C a + Polynomial.C h * Polynomial.X)
  have hQ_deg : Q.natDegree ≤ p :=
    Polynomial.natDegree_comp_le.trans
      ((Nat.mul_le_mul_left _ (by compute_degree!)).trans (by simpa))
  have hQ_eval : ∀ u : ℝ, Q.eval u = P.eval (a + h * u) := fun u ↦ by simp [Q]
  have hdQ_eval : ∀ u : ℝ, (Polynomial.derivative Q).eval u =
      h * (Polynomial.derivative P).eval (a + h * u) := fun u ↦ by
    have hcomp : HasDerivAt ((fun x : ℝ ↦ P.eval x) ∘ fun s : ℝ ↦ a + h * s)
        ((Polynomial.derivative P).eval (a + h * u) * h) u :=
      (P.hasDerivAt (a + h * u)).comp u
        (by simpa using ((hasDerivAt_id u).const_mul h).const_add a :
          HasDerivAt (fun s : ℝ ↦ a + h * s) h u)
    have hd2 := hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall hQ_eval)
    rw [(Q.hasDerivAt u).unique hd2]; ring
  have hch1 := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
    (fun x : ℝ ↦ ((Polynomial.derivative P).eval x) ^ 2) hh.ne' a
  have hch2 := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
    (fun x : ℝ ↦ (P.eval x) ^ 2) hh.ne' a
  simp only [mul_zero, zero_add, mul_one, add_comm h a, smul_eq_mul] at hch1 hch2
  have hL : ∫ x in a..(a + h), ((Polynomial.derivative P).eval x) ^ 2 =
      (1 / h) * ∫ u in (0 : ℝ)..1, ((Polynomial.derivative Q).eval u) ^ 2 := by
    simp_rw [show ∀ u : ℝ, ((Polynomial.derivative Q).eval u) ^ 2 =
      h ^ 2 * ((Polynomial.derivative P).eval (h * u + a)) ^ 2 from fun u ↦ by
        rw [hdQ_eval u, show h * u + a = a + h * u by ring]; ring,
      intervalIntegral.integral_const_mul]
    rw [hch1]; field_simp [hh.ne']
  have hR : ∫ x in a..(a + h), (P.eval x) ^ 2 = h * ∫ u in (0 : ℝ)..1, (Q.eval u) ^ 2 := by
    simp_rw [show ∀ u : ℝ, (Q.eval u) ^ 2 = (P.eval (h * u + a)) ^ 2 from fun u ↦ by
      rw [hQ_eval u, show h * u + a = a + h * u by ring]]
    rw [hch2]; field_simp [hh.ne']
  rw [hL, hR]
  refine (mul_le_mul_of_nonneg_left (integral_derivative_poly_sq_le_unit hQ_deg)
    (one_div_nonneg.mpr hh.le)).trans_eq ?_
  field_simp [hh.ne']

/-- Predicate stating that `f : ℝ → ℝ` agrees with a polynomial of degree at most `p` on each
open subinterval `(m / N, (m + 1) / N)` (`m < N`) of `[0, 1]`. -/
def IsUniformPiecewisePoly1D (N p : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ m < N, ∃ P : ℝ[X], P.natDegree ≤ p ∧
    ∀ x ∈ Set.Ioo ((m : ℝ) / N) (((m + 1 : ℕ) : ℝ) / N), f x = P.eval x

/-- Definitional expansion of `IsUniformPiecewisePoly1D`. -/
theorem isUniformPiecewisePoly1D_def (N p : ℕ) (f : ℝ → ℝ) :
    IsUniformPiecewisePoly1D N p f ↔
      ∀ m < N, ∃ P : ℝ[X], P.natDegree ≤ p ∧
        ∀ x ∈ Set.Ioo ((m : ℝ) / N) (((m + 1 : ℕ) : ℝ) / N), f x = P.eval x := Iff.rfl

/-- Every linear combination of clamped uniform B-splines of degree `p` (`p ≤ n`) on `[0, 1]`
satisfies `IsUniformPiecewisePoly1D (n - p + 1) p`. -/
theorem isUniformPiecewisePoly1D_clampedBSpline {n p : ℕ} (hpn : p ≤ n) (c : ℕ → ℝ) :
    IsUniformPiecewisePoly1D (n - p + 1) p
      (fun x ↦ ∑ i ∈ Finset.range (n + 1),
        c i * BSpline.clampedBasis (BSpline.clampedUniformKnot n p 0 1) p n i x) := by
  let N : ℕ := n - p + 1; let ξ := BSpline.clampedUniformKnot n p 0 1
  intro m hm
  have hknot_l : ξ (p + m) = (m : ℝ) / N := by
    dsimp only [ξ]; rw [BSpline.clampedUniformKnot_def]
    split_ifs <;> [simp [show m = 0 by omega]; omega; simp [N]]
  have hknot_r : ξ (p + m + 1) = ((m + 1 : ℕ) : ℝ) / N := by
    dsimp only [ξ]; rw [BSpline.clampedUniformKnot_def]; split_ifs
    · omega
    · have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      rw [show m + 1 = N by omega, div_self hN_pos.ne']
    · simp [N, show p + m + 1 - p = m + 1 by omega]
  have hex : ∀ i : ℕ, ∃ P : ℝ[X], P.natDegree ≤ p ∧
      ∀ x ∈ Set.Ioo ((m : ℝ) / N) (((m + 1 : ℕ) : ℝ) / N),
        BSpline.basis ξ p i x = P.eval x := fun i ↦ by
    obtain ⟨P, hP_deg, hP_eq⟩ := exists_poly_eqOn_Ioo_bspline_basis
      (BSpline.monotone_clampedUniformKnot n p zero_le_one) p i (p + m)
    refine ⟨P, hP_deg, fun x hx ↦ hP_eq x ?_⟩
    change x ∈ Set.Ioo (ξ (p + m)) (ξ (p + m + 1)); rwa [hknot_l, hknot_r]
  choose P hP_deg hP_eq using hex
  refine ⟨∑ i ∈ Finset.range (n + 1), Polynomial.C (c i) * P i,
    (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun i _ ↦
      (Polynomial.natDegree_C_mul_le _ _).trans (hP_deg i)), fun x hx ↦ ?_⟩
  rw [eval_finset_sum_poly]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hx_lt_one : x < ξ (n + 1) := by
    dsimp only [ξ]; rw [BSpline.clampedUniformKnot_of_ge hpn 0 1 le_rfl]
    exact hx.2.trans_le
      ((div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : m + 1 ≤ N)))
  rw [BSpline.clampedBasis_eq_basis_of_lt ξ p n i hx_lt_one, hP_eq i x hx,
    Polynomial.eval_mul, Polynomial.eval_C]

/-- 1D uniform-mesh piecewise polynomial $L^2$ inverse inequality on `[0, 1]`:
for `0 < N`, `h = 1 / N`, and `ContDiff ℝ 1 f` satisfying `IsUniformPiecewisePoly1D N p f`,
$\int_0^1 f'(x)^2\,dx \le (12 p^4 / h^2) \int_0^1 f(x)^2\,dx$. -/
theorem integral_deriv_sq_le_of_isUniformPiecewisePoly1D {N p : ℕ} (hN : 0 < N)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hpw : IsUniformPiecewisePoly1D N p f) :
    let h : ℝ := 1 / (N : ℝ)
    ∫ x in (0 : ℝ)..1, (deriv f x) ^ 2 ≤
      (12 * (p : ℝ) ^ 4 / h ^ 2) * ∫ x in (0 : ℝ)..1, (f x) ^ 2 := by
  intro h
  have hh_pos : 0 < h := one_div_pos.mpr (Nat.cast_pos.mpr hN)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let a : ℕ → ℝ := fun m ↦ (m : ℝ) / (N : ℝ)
  have ha0 : a 0 = 0 := by simp [a]
  have haN : a N = 1 := by simp [a, div_self hN_ne]
  have ha_succ : ∀ m : ℕ, a (m + 1) = a m + h := fun m ↦ by
    simp only [a, h, Nat.cast_add, Nat.cast_one]; ring
  rw [← ha0, ← haN,
    ← intervalIntegral.sum_integral_adjacent_intervals (f := fun x ↦ (deriv f x) ^ 2) (a := a)
      fun m _ ↦ ((hf.continuous_deriv le_rfl).pow 2).intervalIntegrable _ _,
    ← intervalIntegral.sum_integral_adjacent_intervals (f := fun x ↦ (f x) ^ 2) (a := a)
      fun m _ ↦ (hf.continuous.pow 2).intervalIntegrable _ _,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  obtain ⟨P, hP_deg, hP_eq⟩ := hpw m (Finset.mem_range.mp hm)
  have hle_am : a m ≤ a m + h := by linarith
  have hmem_conv : ∀ {y : ℝ}, y ∈ Set.Ioo (a m) (a m + h) →
      y ∈ Set.Ioo ((m : ℝ) / N) (((m + 1 : ℕ) : ℝ) / N) := fun hy ↦ by
    simpa only [a, h, Nat.cast_add, Nat.cast_one, add_div] using hy
  have hcongr_df : ∫ x in a m..(a m + h), (deriv f x) ^ 2 =
      ∫ x in a m..(a m + h), ((Polynomial.derivative P).eval x) ^ 2 := by
    rw [intervalIntegral.integral_of_le hle_am, intervalIntegral.integral_of_le hle_am,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hev : f =ᶠ[𝓝 x] fun y ↦ P.eval y :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ hP_eq y (hmem_conv hy)
    rw [hev.deriv_eq, (P.hasDerivAt x).deriv]
  have hcongr_f : ∫ x in a m..(a m + h), (f x) ^ 2 =
      ∫ x in a m..(a m + h), (P.eval x) ^ 2 := by
    rw [intervalIntegral.integral_of_le hle_am, intervalIntegral.integral_of_le hle_am,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by rw [hP_eq x (hmem_conv hx)]
  rw [ha_succ m, hcongr_df, hcongr_f]
  exact interval_poly_deriv_sq_le hh_pos hP_deg

end UniformPiecewisePoly1D

/-! ### 3. Multi-Dimensional Gradient Inverse Inequality on `(0, 1)^d` and `(0, L)^d` -/

section GradientInverseBox

/-- Closed hypercube `[0, L]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def boxClosed (d : ℕ) (L : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  PDE.euclideanBox 0 (WithLp.toLp 2 fun _ : Fin d ↦ L)

/-- Definitional expansion of `boxClosed`. -/
theorem boxClosed_def (d : ℕ) (L : ℝ) :
    boxClosed d L = PDE.euclideanBox 0 (WithLp.toLp 2 fun _ : Fin d ↦ L) := rfl

@[simp, grind =]
theorem mem_boxClosed_iff {d : ℕ} {L : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ boxClosed d L ↔ ∀ i : Fin d, 0 ≤ x i ∧ x i ≤ L := by
  simp [boxClosed_def, PDE.mem_euclideanBox_iff]

/-- 1D coordinate slice `t ↦ x + (t - x k) • e_k` along coordinate `k : Fin d`. -/
def coordSlice {d : ℕ} (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  x + (t - x k) • EuclideanSpace.single k 1

/-- Definitional expansion of `coordSlice`. -/
theorem coordSlice_def {d : ℕ} (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    coordSlice k x t = x + (t - x k) • EuclideanSpace.single k 1 := rfl

@[simp]
theorem coordSlice_apply_same {d : ℕ} (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    coordSlice k x t k = t := by
  simp [coordSlice_def]

theorem coordSlice_apply_of_ne {d : ℕ} {j k : Fin d} (hjk : j ≠ k)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    coordSlice k x t j = x j := by
  simp [coordSlice_def, hjk]

private lemma contDiff_coordSlice {d : ℕ} (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ (⊤ : ℕ∞) (coordSlice k x) := by
  unfold coordSlice; fun_prop

private lemma deriv_comp_coordSlice {d : ℕ} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : Differentiable ℝ v) (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    deriv (fun s : ℝ ↦ v (coordSlice k x s)) t =
      PDE.partialDeriv k v (coordSlice k x t) := by
  have hline : HasDerivAt (coordSlice k x) (EuclideanSpace.single k 1) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ x + (s - x k) • EuclideanSpace.single k 1)
        ((1 : ℝ) • EuclideanSpace.single k (1 : ℝ)) t :=
      (((hasDerivAt_id t).sub_const (x k)).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add x
    rwa [one_smul] at h1
  exact ((hv (coordSlice k x t)).hasFDerivAt.comp_hasDerivAt t hline).deriv

/-- Predicate stating that `v : EuclideanSpace ℝ (Fin d) → ℝ` is piecewise polynomial of degree
at most `p` on each uniform subinterval `[m * L / N, (m + 1) * L / N]` along every coordinate
axis `k : Fin d`. -/
def IsUniformPiecewisePolyBox {d : ℕ} (L : ℝ) (N p : ℕ) (v : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (k : Fin d) (x : EuclideanSpace ℝ (Fin d)),
    IsUniformPiecewisePoly1D N p (fun t : ℝ ↦ v (coordSlice k x (L * t)))

/-- Definitional expansion of `IsUniformPiecewisePolyBox`. -/
theorem isUniformPiecewisePolyBox_def {d : ℕ} (L : ℝ) (N p : ℕ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsUniformPiecewisePolyBox L N p v ↔
      ∀ (k : Fin d) (x : EuclideanSpace ℝ (Fin d)),
        IsUniformPiecewisePoly1D N p (fun t : ℝ ↦ v (coordSlice k x (L * t))) := Iff.rfl

private lemma setIntegral_finset_sum_box {d : ℕ} {L : ℝ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ x in boxClosed d L, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in boxClosed d L, f i x := by
  classical
  have hbox_comp : IsCompact (boxClosed d L) := PDE.isCompact_euclideanBox 0 _
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add
      ((hf a (Finset.mem_insert_self a s)).continuousOn.integrableOn_compact hbox_comp)
      ((continuous_sum_fn s fun i hi ↦
        hf i (Finset.mem_insert_of_mem hi)).continuousOn.integrableOn_compact hbox_comp),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_pi_Icc_of_continuous {m : ℕ} {f : (Fin m → ℝ) → ℝ} (hf : Continuous f) :
    Integrable f (Measure.pi fun _ : Fin m ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  let μ : Fin m → Measure ℝ := fun _ ↦ volume.restrict (Set.Icc (0 : ℝ) 1)
  have hfin : ∀ i : Fin m, IsFiniteMeasure (μ i) := fun _ ↦ ⟨by simp [μ]⟩
  have hcomp : IsCompact (Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hf.continuousOn
  have hae : ∀ᵐ y ∂(Measure.pi μ), y ∈ Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1 := by
    rw [Filter.Eventually, mem_ae_iff, Set.compl_ofPred]
    have hsub : {y : Fin m → ℝ | ¬ y ∈ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1} ⊆
        ⋃ i : Fin m, {y : Fin m → ℝ | y i ∉ Set.Icc (0 : ℝ) 1} := by
      intro y hy; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left,
        not_forall, Set.mem_iUnion] at hy ⊢; exact hy
    refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
    have hpre : {y : Fin m → ℝ | y i ∉ Set.Icc (0 : ℝ) 1} =
        Set.pi Set.univ (Function.update (fun _ ↦ Set.univ) i (Set.Icc (0 : ℝ) 1)ᶜ) := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
      exact ⟨fun hi j ↦ by
        by_cases hji : j = i
        · subst hji; simpa using hi
        · simp [hji],
        fun h ↦ by simpa using h i⟩
    rw [hpre, Measure.pi_pi, Finset.prod_eq_zero (Finset.mem_univ i)]
    simp [μ]
  exact Integrable.of_bound hf.aestronglyMeasurable C (hae.mono fun y hy ↦ hC y hy)

private lemma integral_boxClosed_one_eq_slice {n : ℕ} (k : Fin (n + 1))
    (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hg : Continuous g) :
    ∫ x in boxClosed (n + 1) 1, g x =
      MeasureTheory.integral
        (Measure.pi fun _ : Fin n ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) fun z ↦
        ∫ t in (0 : ℝ)..1,
          g (coordSlice k ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (k.insertNth 0 z)) t) := by
  let eL := EuclideanSpace.equiv (Fin (n + 1)) ℝ
  have he_vol : MeasurePreserving eL volume volume := PiLp.volume_preserving_ofLp (Fin (n + 1))
  have hbox_eq : eL ⁻¹' (Set.pi Set.univ fun _ : Fin (n + 1) ↦ Set.Icc (0 : ℝ) 1) =
      boxClosed (n + 1) 1 := by
    ext x; simp only [boxClosed_def, PDE.mem_euclideanBox_iff, Set.mem_preimage, Set.mem_pi,
      Set.mem_univ, forall_true_left, Set.mem_Icc]; rfl
  rw [show g = fun x ↦ g (eL.symm (eL x)) from funext fun x ↦ by simp [eL], ← hbox_eq,
    he_vol.setIntegral_preimage_emb eL.toHomeomorph.measurableEmbedding (fun y ↦ g (eL.symm y))
      (Set.pi Set.univ fun _ : Fin (n + 1) ↦ Set.Icc (0 : ℝ) 1)]
  let μ_box : Fin (n + 1) → Measure ℝ := fun _ ↦ volume.restrict (Set.Icc (0 : ℝ) 1)
  have hfin : ∀ i : Fin (n + 1), IsFiniteMeasure (μ_box i) := fun _ ↦ ⟨by simp [μ_box]⟩
  change ∫ y in Set.pi Set.univ fun _ : Fin (n + 1) ↦ Set.Icc (0 : ℝ) 1, g (eL.symm y)
    ∂(Measure.pi fun _ ↦ volume) = _
  rw [Measure.restrict_pi_pi (fun _ ↦ volume) (fun _ ↦ Set.Icc (0 : ℝ) 1)]
  let eSplit := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k
  have hmp := measurePreserving_piFinSuccAbove μ_box k
  have hrew : (fun y : Fin (n + 1) → ℝ ↦ g (eL.symm y)) =
      fun y ↦ (fun p : ℝ × (Fin n → ℝ) ↦ g (eL.symm (eSplit.symm p))) (eSplit y) :=
    funext fun y ↦ by simp
  conv_lhs => rw [hrew]
  change ∫ y : Fin (n + 1) → ℝ,
    (fun p : ℝ × (Fin n → ℝ) ↦ g (eL.symm (eSplit.symm p))) (eSplit y) ∂(Measure.pi μ_box) = _
  have hint_base : Integrable (fun y : Fin (n + 1) → ℝ ↦ g (eL.symm y)) (Measure.pi μ_box) :=
    integrable_pi_Icc_of_continuous (hg.comp eL.symm.continuous)
  have hint_comp : Integrable
      ((fun p : ℝ × (Fin n → ℝ) ↦ g (eL.symm (eSplit.symm p))) ∘ eSplit) (Measure.pi μ_box) := by
    simpa only [Function.comp_def, MeasurableEquiv.symm_apply_apply] using hint_base
  have hint_prod : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ g (eL.symm (eSplit.symm p)))
      ((μ_box k).prod (Measure.pi fun j : Fin n ↦ μ_box (k.succAbove j))) :=
    (hmp.integrable_comp_emb eSplit.measurableEmbedding).mp hint_comp
  refine (hmp.integral_comp eSplit.measurableEmbedding
      (fun p : ℝ × (Fin n → ℝ) ↦ g (eL.symm (eSplit.symm p)))).trans
    ((MeasureTheory.integral_prod_symm _ hint_prod).trans ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only [μ_box]
  rw [intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  congr 1; ext j
  by_cases hjk : j = k
  · subst hjk; simp [eL, eSplit]
  · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hjk
    simp [eL, eSplit, coordSlice_apply_of_ne hjk]

private lemma integral_boxClosed_scale {d : ℕ} {L : ℝ} (hL : 0 < L)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x in boxClosed d L, g x = L ^ d * ∫ y in boxClosed d 1, g (L • y) := by
  let eL := EuclideanSpace.equiv (Fin d) ℝ
  have he_vol : MeasurePreserving eL volume volume := PiLp.volume_preserving_ofLp (Fin d)
  have he_emb : MeasurableEmbedding eL := eL.toHomeomorph.measurableEmbedding
  have hboxL : eL ⁻¹' (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) L) = boxClosed d L := by
    ext x; simp only [boxClosed_def, PDE.mem_euclideanBox_iff, Set.mem_preimage, Set.mem_pi,
      Set.mem_univ, forall_true_left, Set.mem_Icc]; rfl
  have hbox1 : eL ⁻¹' (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) = boxClosed d 1 := by
    ext x; simp only [boxClosed_def, PDE.mem_euclideanBox_iff, Set.mem_preimage, Set.mem_pi,
      Set.mem_univ, forall_true_left, Set.mem_Icc]; rfl
  conv_lhs => rw [show g = fun x ↦ g (eL.symm (eL x)) from funext fun x ↦ by simp [eL], ← hboxL,
    he_vol.setIntegral_preimage_emb he_emb (fun y ↦ g (eL.symm y)) _]
  conv_rhs => rw [show (fun y ↦ g (L • y)) = fun y ↦ g (L • eL.symm (eL y)) from
    funext fun y ↦ by simp [eL], ← hbox1,
    he_vol.setIntegral_preimage_emb he_emb (fun y ↦ g (L • eL.symm y)) _]
  let φ : (Fin d → ℝ) → (Fin d → ℝ) := fun w i ↦ L * w i
  have hφ_emb : MeasurableEmbedding φ :=
    (Homeomorph.piCongrRight fun _ ↦ Homeomorph.mulLeft₀ L hL.ne').measurableEmbedding
  have hmap1d : (volume : Measure ℝ).map (fun t : ℝ ↦ L * t) = ENNReal.ofReal L⁻¹ • volume := by
    rw [Real.map_volume_mul_left hL.ne', abs_of_pos (inv_pos.mpr hL)]
  have hsig_1d : SigmaFinite ((volume : Measure ℝ).map (fun t : ℝ ↦ L * t)) :=
    (Homeomorph.mulLeft₀ L hL.ne').measurableEmbedding.sigmaFinite_map
  have hmap : (volume : Measure (Fin d → ℝ)).map φ =
      (ENNReal.ofReal L⁻¹) ^ d • (volume : Measure (Fin d → ℝ)) := by
    change (Measure.pi fun _ : Fin d ↦ volume).map φ = _
    have : ∀ _ : Fin d, SigmaFinite ((volume : Measure ℝ).map (fun t : ℝ ↦ L * t)) :=
      fun _ ↦ hsig_1d
    rw [Measure.pi_map_pi fun _ ↦ (measurable_const_mul L).aemeasurable]
    refine Measure.pi_eq fun s _ ↦ ?_
    simp only [hmap1d, smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [volume_pi_pi]
  have hvol_eq : (volume : Measure (Fin d → ℝ)) =
      (ENNReal.ofReal L) ^ d • ((volume : Measure (Fin d → ℝ)).map φ) := by
    rw [hmap, smul_smul, ← mul_pow, ← ENNReal.ofReal_mul hL.le, mul_inv_cancel₀ hL.ne',
      ENNReal.ofReal_one, one_pow, one_smul]
  have hpre : φ ⁻¹' (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) L) =
      Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1 := by
    ext w; simp only [φ, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]
    exact forall_congr' fun _ ↦ ⟨fun ⟨h0, h1⟩ ↦ ⟨nonneg_of_mul_nonneg_right h0 hL,
      (mul_le_iff_le_one_right hL).mp h1⟩, fun ⟨h0, h1⟩ ↦ ⟨mul_nonneg hL.le h0,
      mul_le_of_le_one_right hL.le h1⟩⟩
  conv_lhs => rw [hvol_eq]
  rw [Measure.restrict_smul, integral_smul_measure, hφ_emb.setIntegral_map, hpre]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_ofReal hL.le, smul_eq_mul]
  congr 1

/-- Coordinatewise $L^2((0, L)^d)$ inverse inequality: if `0 < N`, `0 < L`, `ContDiff ℝ 1 v`, and
every 1D slice `t ↦ v (coordSlice k x (L * t))` satisfies `IsUniformPiecewisePoly1D N p`, then
$\int_{[0, L]^d} (\partial_k v)^2\,dx \le (12 p^4 / (L / N)^2) \int_{[0, L]^d} v^2\,dx$. -/
theorem integral_partialDeriv_sq_le_boxClosed {d N p : ℕ} (hN : 0 < N) {L : ℝ} (hL : 0 < L)
    (k : Fin d) {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : ContDiff ℝ 1 v)
    (hpw : ∀ x : EuclideanSpace ℝ (Fin d),
      IsUniformPiecewisePoly1D N p (fun t : ℝ ↦ v (coordSlice k x (L * t)))) :
    let h : ℝ := L / (N : ℝ)
    ∫ x in boxClosed d L, (PDE.partialDeriv k v x) ^ 2 ≤
      (12 * (p : ℝ) ^ 4 / h ^ 2) * ∫ x in boxClosed d L, (v x) ^ 2 := by
  intro h
  rcases d with _ | n
  · exact Fin.elim0 k
  let vTilde : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y ↦ v (L • y)
  have hvTilde_cd : ContDiff ℝ 1 vTilde := hv.comp (contDiff_const_smul L)
  have hpd_scale : ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
      PDE.partialDeriv k v (L • y) = (1 / L) * PDE.partialDeriv k vTilde y := by
    intro y
    have hhd : HasFDerivAt vTilde
        ((fderiv ℝ v (L • y)).comp (L • ContinuousLinearMap.id ℝ _)) y :=
      ((hv.differentiable one_ne_zero) (L • y)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).const_smul L)
    have hpdT : PDE.partialDeriv k vTilde y = L * PDE.partialDeriv k v (L • y) := by
      rw [PDE.partialDeriv_apply, hhd.fderiv, ContinuousLinearMap.comp_apply,
        smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul,
        PDE.partialDeriv_apply]
    rw [hpdT]; field_simp [hL.ne']
  have hpdT_cont : Continuous (PDE.partialDeriv k vTilde) :=
    (PDE.ContDiff.partialDeriv hvTilde_cd (m := 0) (by norm_num) k).continuous
  have h1 : ∫ y in boxClosed (n + 1) 1, (PDE.partialDeriv k vTilde y) ^ 2 ≤
      (12 * (p : ℝ) ^ 4 / (1 / (N : ℝ)) ^ 2) * ∫ y in boxClosed (n + 1) 1, (vTilde y) ^ 2 := by
    rw [integral_boxClosed_one_eq_slice k (fun y ↦ (PDE.partialDeriv k vTilde y) ^ 2)
        (Continuous.pow hpdT_cont 2),
      integral_boxClosed_one_eq_slice k (fun y ↦ (vTilde y) ^ 2)
        (Continuous.pow hvTilde_cd.continuous 2),
      ← integral_const_mul]
    have hfin_rem : IsFiniteMeasure
        (Measure.pi fun _ : Fin n ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      Measure.pi.instIsFiniteMeasure _
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z ↦
        intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _) ?_
      (Filter.Eventually.of_forall fun z ↦ ?_)
    · have hcont_z : Continuous (fun z : Fin n → ℝ ↦
          ∫ t in (0 : ℝ)..1, (vTilde (coordSlice k
            ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (k.insertNth 0 z)) t)) ^ 2) := by
        refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
        have h0 : Continuous (fun q : (Fin n → ℝ) × ℝ ↦
            (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (k.insertNth 0 q.1)) :=
          (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.comp
            (continuous_pi fun j ↦ by
              by_cases hjk : j = k
              · subst hjk; simp [continuous_const]
              · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hjk
                simp only [Fin.insertNth_apply_succAbove]
                exact Continuous.comp (X := (Fin n → ℝ) × ℝ) (Y := Fin n → ℝ) (Z := ℝ)
                  ((continuous_pi_iff (A := fun _ : Fin n ↦ ℝ)).mp
                    (continuous_id : Continuous (id : (Fin n → ℝ) → (Fin n → ℝ))) r)
                  continuous_fst)
        have h0_coord : Continuous (fun q : (Fin n → ℝ) × ℝ ↦
            ((EuclideanSpace.equiv (Fin (n + 1)) ℝ)
              ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (k.insertNth 0 q.1))) k) :=
          (continuous_pi_iff (A := fun _ : Fin (n + 1) ↦ ℝ)).mp
            ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).continuous.comp h0) k
        have harg : Continuous (fun q : (Fin n → ℝ) × ℝ ↦
            coordSlice k ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (k.insertNth 0 q.1)) q.2) :=
          h0.add ((continuous_snd.sub h0_coord).smul continuous_const)
        exact Continuous.pow (hvTilde_cd.continuous.comp harg) 2
      exact (integrable_pi_Icc_of_continuous hcont_z).const_mul _
    · let x₀ := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (k.insertNth 0 z)
      change ∫ t in (0 : ℝ)..1, (PDE.partialDeriv k vTilde (coordSlice k x₀ t)) ^ 2 ≤
        (12 * (p : ℝ) ^ 4 / (1 / (N : ℝ)) ^ 2) *
          ∫ t in (0 : ℝ)..1, (vTilde (coordSlice k x₀ t)) ^ 2
      simp_rw [← deriv_comp_coordSlice (v := vTilde) (hvTilde_cd.differentiable one_ne_zero) k x₀]
      have heq_f : (fun t : ℝ ↦ vTilde (coordSlice k x₀ t)) =
          fun t : ℝ ↦ v (coordSlice k (L • x₀) (L * t)) := by
        ext t; dsimp only [vTilde]; congr 1; ext j
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [coordSlice_apply_of_ne hjk]
      exact integral_deriv_sq_le_of_isUniformPiecewisePoly1D hN
        (hvTilde_cd.comp ((contDiff_coordSlice k x₀).of_le (by decide))) (heq_f ▸ hpw (L • x₀))
  rw [integral_boxClosed_scale hL (fun x ↦ (PDE.partialDeriv k v x) ^ 2),
    integral_boxClosed_scale hL (fun x ↦ (v x) ^ 2)]
  have hsq_scale : (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
      (PDE.partialDeriv k v (L • y)) ^ 2) =
      fun y ↦ (1 / L ^ 2) * (PDE.partialDeriv k vTilde y) ^ 2 :=
    funext fun y ↦ by rw [hpd_scale y]; ring
  rw [hsq_scale, integral_const_mul, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ L ^ (n + 1) * (1 / L ^ 2))).trans_eq ?_
  dsimp only [h, vTilde]
  field_simp [hL.ne', Nat.cast_ne_zero.mpr hN.ne']

/-- Gradient $L^2((0, L)^d)$ inverse inequality (`arxiv.tex` lines 868–886):
$\|\nabla v\|_{L^2((0, L)^d)}^2 \le (2\sqrt{3d}\,p^2 / h)^2 \|v\|_{L^2((0, L)^d)}^2$
for `h = L / N`. -/
theorem integral_norm_spatialGrad_sq_le_boxClosed {d N p : ℕ} (hN : 0 < N) {L : ℝ} (hL : 0 < L)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : ContDiff ℝ 1 v)
    (hpw : IsUniformPiecewisePolyBox L N p v) :
    let h : ℝ := L / (N : ℝ)
    ∫ x in boxClosed d L, ‖PDE.spatialGrad v x‖ ^ 2 ≤
      (2 * Real.sqrt (3 * (d : ℝ)) * (p : ℝ) ^ 2 / h) ^ 2 * ∫ x in boxClosed d L, (v x) ^ 2 := by
  intro h
  have hnorm_sq : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖PDE.spatialGrad v x‖ ^ 2 = ∑ k : Fin d, (PDE.partialDeriv k v x) ^ 2 :=
    fun x ↦ by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [sq]
  have hcont_pd : ∀ k : Fin d, Continuous fun x ↦ (PDE.partialDeriv k v x) ^ 2 :=
    fun k ↦ Continuous.pow (PDE.ContDiff.partialDeriv hv (m := 0) (by norm_num) k).continuous 2
  simp_rw [hnorm_sq]
  rw [setIntegral_finset_sum_box _ fun k _ ↦ hcont_pd k]
  calc
    ∑ k : Fin d, ∫ x in boxClosed d L, (PDE.partialDeriv k v x) ^ 2
      ≤ ∑ _k : Fin d, (12 * (p : ℝ) ^ 4 / (L / (N : ℝ)) ^ 2) *
          ∫ x in boxClosed d L, (v x) ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ integral_partialDeriv_sq_le_boxClosed hN hL k hv (hpw k)
    _ = (2 * Real.sqrt (3 * (d : ℝ)) * (p : ℝ) ^ 2 / h) ^ 2 *
          ∫ x in boxClosed d L, (v x) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        congr 1
        have hsq : (Real.sqrt (3 * (d : ℝ))) ^ 2 = 3 * (d : ℝ) := Real.sq_sqrt (by positivity)
        have h1 : (2 * Real.sqrt (3 * (d : ℝ)) * (p : ℝ) ^ 2 / h) ^ 2 =
            4 * (Real.sqrt (3 * (d : ℝ))) ^ 2 * (p : ℝ) ^ 4 / h ^ 2 := by ring
        rw [h1, hsq]; dsimp only [h]; ring

/-- Gradient $L^2((0, 1)^d)$ inverse inequality (`arxiv.tex` line 861):
$\|\nabla v\|_{L^2((0, 1)^d)}^2 \le (2\sqrt{3d}\,p^2 / h)^2 \|v\|_{L^2((0, 1)^d)}^2$. -/
theorem integral_norm_spatialGrad_sq_le_boxClosed_one {d N p : ℕ} (hN : 0 < N)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : ContDiff ℝ 1 v)
    (hpw : IsUniformPiecewisePolyBox 1 N p v) :
    let h : ℝ := 1 / (N : ℝ)
    ∫ x in boxClosed d 1, ‖PDE.spatialGrad v x‖ ^ 2 ≤
      (2 * Real.sqrt (3 * (d : ℝ)) * (p : ℝ) ^ 2 / h) ^ 2 * ∫ x in boxClosed d 1, (v x) ^ 2 :=
  integral_norm_spatialGrad_sq_le_boxClosed hN zero_lt_one hv hpw

end GradientInverseBox

/-! ### 4. Laplacian Inverse Inequality & Erratum 6 Witness -/

section LaplacianInverse

/-- Pointwise Cauchy–Schwarz bound for the Laplacian on `EuclideanSpace ℝ (Fin d)`:
$(\Delta v(x))^2 \le d \sum_{k=1}^d \|\nabla (\partial_k v)(x)\|^2$. -/
theorem laplacian_sq_le_sum_norm_spatialGrad_partialDeriv_sq {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hv : ContDiffAt ℝ 2 v x) :
    (Δ v x) ^ 2 ≤
      (d : ℝ) * ∑ k : Fin d, ‖PDE.spatialGrad (PDE.partialDeriv k v) x‖ ^ 2 := by
  rw [PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt hv]
  have hcs : (∑ k : Fin d, PDE.partialDeriv k (PDE.partialDeriv k v) x) ^ 2 ≤
      (Fintype.card (Fin d) : ℝ) *
        ∑ k : Fin d, (PDE.partialDeriv k (PDE.partialDeriv k v) x) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [Fintype.card_fin] at hcs
  refine hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (Nat.cast_nonneg d))
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hdiag : (PDE.partialDeriv k (PDE.partialDeriv k v) x) ^ 2 =
      star (PDE.spatialGrad (PDE.partialDeriv k v) x k) *
        PDE.spatialGrad (PDE.partialDeriv k v) x k := by simp [sq]
  rw [hdiag]
  exact Finset.single_le_sum
    (f := fun j : Fin d ↦ star (PDE.spatialGrad (PDE.partialDeriv k v) x j) *
      PDE.spatialGrad (PDE.partialDeriv k v) x j)
    (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ k)

/-- Erratum 6 counterexample (`arxiv.tex` line 893): for $d = 2$ and
$v(x) = \frac{1}{2}(x_0^2 + x_1^2)$ on $[0, 1]^2$, $\int_{[0, 1]^2} (\Delta v)^2\,dx = 4$ whereas
$\sum_{k=0}^1 \int_{[0, 1]^2} \|\nabla(\partial_k v)\|^2\,dx = 2$, refuting the unscaled inequality
$\|\Delta v\|_{L^2}^2 \le |\nabla v|_{H^1}^2$. -/
theorem laplacian_sq_le_grad_h1_printed_false_witness :
    let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2)
    (∫ x in boxClosed 2 1, (Δ v x) ^ 2) = 4 ∧
      (∑ k : Fin 2, ∫ x in boxClosed 2 1,
        ‖PDE.spatialGrad (PDE.partialDeriv k v) x‖ ^ 2) = 2 := by
  intro v
  have hp0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have hp1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  have hv_cd : ContDiff ℝ (⊤ : ℕ∞) v := contDiff_const.mul ((hp0.pow 2).add (hp1.pow 2))
  have hpd_first : ∀ k : Fin 2, PDE.partialDeriv k v = fun x ↦ x k := fun k ↦ by
    ext x
    have hself : coordSlice k x (x k) = x := by
      ext j; by_cases hjk : j = k
      · subst hjk; simp
      · simp [coordSlice_apply_of_ne hjk]
    have hder := deriv_comp_coordSlice (hv_cd.differentiable (by decide)) k x (x k)
    rw [hself] at hder
    have h1d : deriv (fun s : ℝ ↦ v (coordSlice k x s)) (x k) = x k := by
      fin_cases k
      · change deriv (fun s : ℝ ↦ v (coordSlice 0 x s)) (x 0) = x 0
        have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (s ^ 2 + (x 1) ^ 2))
            ((1 / 2 : ℝ) * (2 * x 0)) (x 0) := by
          simpa using ((hasDerivAt_pow 2 (x 0)).add_const ((x 1) ^ 2)).const_mul (1 / 2 : ℝ)
        have heq : (fun s : ℝ ↦ v (coordSlice 0 x s)) =
            fun s ↦ (1 / 2 : ℝ) * (s ^ 2 + (x 1) ^ 2) := funext fun s ↦ by
          dsimp only [v]
          rw [coordSlice_apply_same, coordSlice_apply_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        rw [heq, hd.deriv]; ring
      · change deriv (fun s : ℝ ↦ v (coordSlice 1 x s)) (x 1) = x 1
        have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ((x 0) ^ 2 + s ^ 2))
            ((1 / 2 : ℝ) * (2 * x 1)) (x 1) := by
          simpa using ((hasDerivAt_pow 2 (x 1)).const_add ((x 0) ^ 2)).const_mul (1 / 2 : ℝ)
        have heq : (fun s : ℝ ↦ v (coordSlice 1 x s)) =
            fun s ↦ (1 / 2 : ℝ) * ((x 0) ^ 2 + s ^ 2) := funext fun s ↦ by
          dsimp only [v]
          rw [coordSlice_apply_same, coordSlice_apply_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        rw [heq, hd.deriv]; ring
    linarith
  have hpd_second : ∀ (j k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
      PDE.partialDeriv j (PDE.partialDeriv k v) x = if j = k then 1 else 0 := by
    intro j k x
    rw [hpd_first k]
    have hself : coordSlice j x (x j) = x := by
      ext i; by_cases hij : i = j
      · subst hij; simp
      · simp [coordSlice_apply_of_ne hij]
    have hproj_cd :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) k).contDiff (n := (⊤ : WithTop ℕ∞))
    have hder := deriv_comp_coordSlice (v := fun y : EuclideanSpace ℝ (Fin 2) ↦ y k)
      (hproj_cd.differentiable (by decide)) j x (x j)
    rw [hself] at hder
    rw [← hder]
    fin_cases j <;> fin_cases k
    · change deriv (fun s : ℝ ↦ coordSlice 0 x s 0) (x 0) = if (0 : Fin 2) = 0 then 1 else 0
      simp [coordSlice_apply_same]
    · change deriv (fun s : ℝ ↦ coordSlice 0 x s 1) (x 0) = if (0 : Fin 2) = 1 then 1 else 0
      have heq : (fun s : ℝ ↦ coordSlice 0 x s 1) = fun _ ↦ x 1 :=
        funext fun s ↦ coordSlice_apply_of_ne (by decide : (1 : Fin 2) ≠ 0) x s
      rw [heq]; simp
    · change deriv (fun s : ℝ ↦ coordSlice 1 x s 0) (x 1) = if (1 : Fin 2) = 0 then 1 else 0
      have heq : (fun s : ℝ ↦ coordSlice 1 x s 0) = fun _ ↦ x 0 :=
        funext fun s ↦ coordSlice_apply_of_ne (by decide : (0 : Fin 2) ≠ 1) x s
      rw [heq]; simp
    · change deriv (fun s : ℝ ↦ coordSlice 1 x s 1) (x 1) = if (1 : Fin 2) = 1 then 1 else 0
      simp [coordSlice_apply_same]
  have hvol : volume.real (boxClosed 2 1) = 1 := by
    let eL := EuclideanSpace.equiv (Fin 2) ℝ
    have he_vol : MeasurePreserving eL volume volume := PiLp.volume_preserving_ofLp (Fin 2)
    have hbox : boxClosed 2 1 =
        eL ⁻¹' Set.Icc (eL 0) (eL (WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ))) := by
      ext x; simp [boxClosed_def, PDE.mem_euclideanBox_iff, eL, Pi.le_def, forall_and]
    rw [measureReal_def, hbox, he_vol.measure_preimage isClosed_Icc.measurableSet.nullMeasurableSet,
      Real.volume_Icc_pi]
    simp [eL]
  have hlap_val : ∀ x, (Δ v x) ^ 2 = 4 := fun x ↦ by
    rw [PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt (hv_cd.contDiffAt.of_le (by simp)),
      Fin.sum_univ_two, hpd_second 0 0, hpd_second 1 1]; norm_num
  have hgrad_val : ∀ (k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
      ‖PDE.spatialGrad (PDE.partialDeriv k v) x‖ ^ 2 = 1 := fun k x ↦ by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
    fin_cases k <;> simp [hpd_second]
  refine ⟨?_, ?_⟩
  · simp_rw [hlap_val]; simp [hvol]
  · rw [Fin.sum_univ_two]; simp_rw [hgrad_val]; simp [hvol]; norm_num

/-- **Laplacian $L^2((0, L)^d)$ inverse inequality** (`\label{lem:inverse-ineq}`, `arxiv.tex`
lines 851–905): for `0 < N`, `0 < L`, `h = L / N`, and `ContDiff ℝ 2 v` piecewise polynomial of
degree at most `p` along each coordinate direction, the constant
$C = \max(1, 2\sqrt{3}\,d\,(p - 1)^2) > 0$ is independent of $h$ and satisfies
$\|\Delta v\|_{L^2((0, L)^d)}^2 \le (C / h)^2 \|\nabla v\|_{L^2((0, L)^d)}^2$. -/
theorem laplacian_l2_inverse_ineq {d N p : ℕ} (hN : 0 < N) {L : ℝ} (hL : 0 < L)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : ContDiff ℝ 2 v)
    (hpw : IsUniformPiecewisePolyBox L N p v) :
    let h : ℝ := L / (N : ℝ)
    let C : ℝ := max 1 (2 * Real.sqrt 3 * (d : ℝ) * ((p - 1 : ℕ) : ℝ) ^ 2)
    0 < C ∧
      ∫ x in boxClosed d L, (Δ v x) ^ 2 ≤
        (C / h) ^ 2 * ∫ x in boxClosed d L, ‖PDE.spatialGrad v x‖ ^ 2 := by
  intro h C
  refine ⟨lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  have hbox_comp : IsCompact (boxClosed d L) := PDE.isCompact_euclideanBox 0 _
  have hbox_meas : MeasurableSet (boxClosed d L) :=
    (PDE.isClosed_euclideanBox 0 _).measurableSet
  have hdiag_cont : ∀ k : Fin d,
      Continuous (fun x ↦ (PDE.partialDeriv k (PDE.partialDeriv k v) x) ^ 2) :=
    fun k ↦ Continuous.pow
      (PDE.ContDiff.partialDeriv (PDE.ContDiff.partialDeriv hv (m := 1) (by norm_num) k)
        (m := 0) (by norm_num) k).continuous 2
  have hlap_cd : Continuous (Δ v) := by
    have hEq : Δ v = fun x ↦ ∑ k : Fin d,
        PDE.partialDeriv k (PDE.partialDeriv k v) x := funext fun x ↦
      PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt hv.contDiffAt
    rw [hEq]
    exact continuous_sum_fn _ fun k _ ↦
      (PDE.ContDiff.partialDeriv (PDE.ContDiff.partialDeriv hv (m := 1) (by norm_num) k)
        (m := 0) (by norm_num) k).continuous
  have hpt : ∀ x ∈ boxClosed d L,
      (Δ v x) ^ 2 ≤ (d : ℝ) *
        ∑ k : Fin d, (PDE.partialDeriv k (PDE.partialDeriv k v) x) ^ 2 :=
    fun x _ ↦ by
      rw [PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt hv.contDiffAt]
      have hcs : (∑ k : Fin d, PDE.partialDeriv k (PDE.partialDeriv k v) x) ^ 2 ≤
          (Fintype.card (Fin d) : ℝ) *
            ∑ k : Fin d, (PDE.partialDeriv k (PDE.partialDeriv k v) x) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      rwa [Fintype.card_fin] at hcs
  have hpd_pw : ∀ (k : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      IsUniformPiecewisePoly1D N (p - 1)
        (fun t : ℝ ↦ PDE.partialDeriv k v (coordSlice k x (L * t))) := by
    intro k x m hm
    obtain ⟨P, hP_deg, hP_eq⟩ := hpw k x m hm
    refine ⟨Polynomial.C (1 / L) * Polynomial.derivative P,
      (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_derivative_le _).trans (by omega)), fun t ht ↦ ?_⟩
    let g : ℝ → ℝ := fun s ↦ v (coordSlice k x (L * s))
    have hev : g =ᶠ[𝓝 t] fun s ↦ P.eval s :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ hP_eq s hs
    have hline : HasDerivAt (fun s : ℝ ↦ coordSlice k x (L * s))
        (L • EuclideanSpace.single k 1) t := by
      have h1 := ((((hasDerivAt_id t).const_mul L).sub_const (x k)).smul_const
        (EuclideanSpace.single k (1 : ℝ))).const_add x
      simpa [coordSlice_def] using h1
    have hcomp : HasDerivAt g
        ((fderiv ℝ v (coordSlice k x (L * t))) (L • EuclideanSpace.single k 1)) t :=
      ((hv.differentiable (by norm_num))
        (coordSlice k x (L * t))).hasFDerivAt.comp_hasDerivAt t hline
    have hdg2 : deriv g t = L * PDE.partialDeriv k v (coordSlice k x (L * t)) := by
      rw [hcomp.deriv, map_smul, smul_eq_mul, PDE.partialDeriv_apply]
    rw [Polynomial.eval_mul, Polynomial.eval_C, ← (P.hasDerivAt t).deriv, ← hev.deriv_eq, hdg2]
    field_simp [hL.ne']
  have hnorm_sq : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖PDE.spatialGrad v x‖ ^ 2 = ∑ k : Fin d, (PDE.partialDeriv k v x) ^ 2 :=
    fun x ↦ by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [sq]
  have hcont_pd : ∀ k : Fin d, Continuous fun x ↦ (PDE.partialDeriv k v x) ^ 2 :=
    fun k ↦ Continuous.pow (PDE.ContDiff.partialDeriv hv (m := 0) (by norm_num) k).continuous 2
  have hd_le : Real.sqrt (3 * (d : ℝ)) ≤ Real.sqrt 3 * (d : ℝ) := by
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
      rw [Real.sqrt_mul (by norm_num)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 3)
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hC_bound : (2 * Real.sqrt (3 * (d : ℝ)) * ((p - 1 : ℕ) : ℝ) ^ 2 / h) ^ 2 ≤ (C / h) ^ 2 := by
    have hnum : 2 * Real.sqrt (3 * (d : ℝ)) * ((p - 1 : ℕ) : ℝ) ^ 2 ≤ C :=
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_le (by norm_num))
        (sq_nonneg _)).trans_eq (by ring)).trans (le_max_right _ _)
    have hh_pos : 0 < h := div_pos hL (Nat.cast_pos.mpr hN)
    exact pow_le_pow_left₀ (div_nonneg (by positivity) hh_pos.le)
      (div_le_div_of_nonneg_right hnum hh_pos.le) 2
  calc
    ∫ x in boxClosed d L, (Δ v x) ^ 2
      ≤ ∫ x in boxClosed d L, (d : ℝ) *
          ∑ k : Fin d, (PDE.partialDeriv k (PDE.partialDeriv k v) x) ^ 2 :=
        setIntegral_mono_on
          ((Continuous.pow hlap_cd 2).continuousOn.integrableOn_compact hbox_comp)
          ((continuous_const.mul
            (continuous_sum_fn _ fun k _ ↦ hdiag_cont k)).continuousOn.integrableOn_compact
            hbox_comp) hbox_meas hpt
    _ = (d : ℝ) * ∑ k : Fin d,
          ∫ x in boxClosed d L,
            (PDE.partialDeriv k (PDE.partialDeriv k v) x) ^ 2 := by
        rw [integral_const_mul, setIntegral_finset_sum_box _ fun k _ ↦ hdiag_cont k]
    _ ≤ (d : ℝ) * ∑ k : Fin d,
          (12 * ((p - 1 : ℕ) : ℝ) ^ 4 / (L / (N : ℝ)) ^ 2) *
            ∫ x in boxClosed d L, (PDE.partialDeriv k v x) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
          integral_partialDeriv_sq_le_boxClosed hN hL k
            (PDE.ContDiff.partialDeriv hv (m := 1) (by norm_num) k)
            (hpd_pw k)) (Nat.cast_nonneg d)
    _ = (2 * Real.sqrt (3 * (d : ℝ)) * ((p - 1 : ℕ) : ℝ) ^ 2 / h) ^ 2 *
          ∫ x in boxClosed d L, ‖PDE.spatialGrad v x‖ ^ 2 := by
        rw [← Finset.mul_sum]; simp_rw [hnorm_sq]
        rw [setIntegral_finset_sum_box _ fun k _ ↦ hcont_pd k, ← mul_assoc]
        congr 1
        have hsq : (Real.sqrt (3 * (d : ℝ))) ^ 2 = 3 * (d : ℝ) := Real.sq_sqrt (by positivity)
        have h1 : (2 * Real.sqrt (3 * (d : ℝ)) * ((p - 1 : ℕ) : ℝ) ^ 2 / h) ^ 2 =
            4 * (Real.sqrt (3 * (d : ℝ))) ^ 2 * ((p - 1 : ℕ) : ℝ) ^ 4 / h ^ 2 := by ring
        rw [h1, hsq]; dsimp only [h]; ring
    _ ≤ (C / h) ^ 2 * ∫ x in boxClosed d L, ‖PDE.spatialGrad v x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hC_bound
          (setIntegral_nonneg hbox_meas fun _ _ ↦ sq_nonneg _)

/-- Two-dimensional specialization of `laplacian_l2_inverse_ineq` on `box2DClosed L` using
`boxL2NormSq` and `boxGradNormSq`:
$\|\Delta v\|_{L^2((0, L)^2)}^2 \le (C / h)^2 \|\nabla v\|_{L^2((0, L)^2)}^2$
with $C = \max(1, 4\sqrt{3}\,(p - 1)^2)$. -/
theorem boxL2NormSq_laplacian_le_inverse {N p : ℕ} (hN : 0 < N) {L : ℝ} (hL : 0 < L)
    {v : EuclideanSpace ℝ (Fin 2) → ℝ} (hv : ContDiff ℝ 2 v)
    (hpw : IsUniformPiecewisePolyBox L N p v) :
    let h : ℝ := L / (N : ℝ)
    let C : ℝ := max 1 (4 * Real.sqrt 3 * ((p - 1 : ℕ) : ℝ) ^ 2)
    0 < C ∧ boxL2NormSq L (Δ v) ≤ (C / h) ^ 2 * boxGradNormSq L v := by
  have hmain := laplacian_l2_inverse_ineq (d := 2) hN hL hv hpw
  have hC_eq : max 1 (2 * Real.sqrt 3 * ((2 : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ) ^ 2) =
      max 1 (4 * Real.sqrt 3 * ((p - 1 : ℕ) : ℝ) ^ 2) := by
    congr 1; push_cast; ring
  have hL2 : boxL2NormSq L (Δ v) = ∫ x in boxClosed 2 L, (Δ v x) ^ 2 := by
    simp only [boxL2NormSq_def, boxL2Inner_def, sq]; rfl
  have hH1 : boxGradNormSq L v = ∫ x in boxClosed 2 L, ‖PDE.spatialGrad v x‖ ^ 2 := by
    simp only [boxGradNormSq_def, boxGradInner_def, real_inner_self_eq_norm_sq]; rfl
  simpa only [hC_eq, hL2, hH1] using hmain

end LaplacianInverse

end Papers.arxiv_2411_15565

end
