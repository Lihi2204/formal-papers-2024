module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Asadi, Krishnendu Chatterjee, Raimundo
   Saona, Jakub Svoboda, "Deterministic Sub-exponential Algorithm for Discounted-sum Games with
   Unary Weights", arXiv:2405.02479, https://arxiv.org/abs/2405.02479. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bounds on Roots of Integer Polynomials Near 1

Formalizes Section 4.1 of Asadi, Chatterjee, Saona, and
Svoboda (`arXiv:2405.02479`), establishing sub-exponential lower bounds on `|1 - α|` for real
roots `α ≠ 1` of integer polynomials with bounded degree and coefficients.

## Main definitions

* `Papers.arxiv_2405_02479.IsCoeffBounded`: integer polynomial whose coefficients satisfy
  `|P.coeff i| ≤ W`.
* `Papers.arxiv_2405_02479.chebyshevKernelPoly`: Dirichlet-type Chebyshev kernel
  `g(x) = (1/2) T_0(x) + ∑_{t=1}^μ T_t(x)`.

## Main results

* `Papers.arxiv_2405_02479.abs_eval_one_iterate_derivative_le` (`Eq. (1)`): derivative bound
  `|P^(j)(1)| ≤ W (N + 1)^(j + 1)`.
* `Papers.arxiv_2405_02479.abs_one_sub_gt_of_rootMultiplicity_eq`,
  `Papers.arxiv_2405_02479.abs_one_sub_gt_of_rootMultiplicity_le` (`Lemma 4.3`,
  ): lower bound on `|1 - α|` given
  the root multiplicity at `1`, with counterexample `root_bound_with_order_counterexample` showing
  that monotonicity in the upper bound `k` requires `k ≤ N`.
* `Papers.arxiv_2405_02479.chebyshev_T_eval_cos` (`Lemma 4.4`,
  ).
* `Papers.arxiv_2405_02479.exists_chebyshev_test_poly` (`Lemma 4.5`,
  ).
* `Papers.arxiv_2405_02479.rootMultiplicity_one_le` (`Lemma 4.6`,
  ).
* `Papers.arxiv_2405_02479.subexp_root_lower_bound`,
  `Papers.arxiv_2405_02479.subexp_root_lower_bound_factorial` (`Theorem 4.2(1)`,
  ), with counterexample
  `subexp_root_lower_bound_factorial_counterexample` for the regime where
  `⌊(16/7) W^(1/4) √N⌋ > N`.
-/

public section

namespace Papers.arxiv_2405_02479

open Polynomial
open scoped BigOperators

/-- A polynomial `P : ℤ[X]` has integer coefficients bounded in absolute value by `W : ℕ`. -/
def IsCoeffBounded (P : ℤ[X]) (W : ℕ) : Prop :=
  ∀ i : ℕ, |P.coeff i| ≤ (W : ℤ)

theorem isCoeffBounded_iff (P : ℤ[X]) (W : ℕ) :
    IsCoeffBounded P W ↔ ∀ i : ℕ, |P.coeff i| ≤ (W : ℤ) :=
  Iff.rfl

theorem isCoeffBounded_mono {P : ℤ[X]} {W₁ W₂ : ℕ} (h : IsCoeffBounded P W₁) (hW : W₁ ≤ W₂) :
    IsCoeffBounded P W₂ :=
  fun i ↦ (h i).trans (by exact_mod_cast hW)

theorem isCoeffBounded_neg {P : ℤ[X]} {W : ℕ} (h : IsCoeffBounded P W) :
    IsCoeffBounded (-P) W := by
  intro i
  simpa [Polynomial.coeff_neg] using h i

theorem isCoeffBounded_add {P Q : ℤ[X]} {W₁ W₂ : ℕ}
    (hP : IsCoeffBounded P W₁) (hQ : IsCoeffBounded Q W₂) :
    IsCoeffBounded (P + Q) (W₁ + W₂) := by
  intro i
  rw [Polynomial.coeff_add, Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (hP i) (hQ i))

theorem isCoeffBounded_sub {P Q : ℤ[X]} {W₁ W₂ : ℕ}
    (hP : IsCoeffBounded P W₁) (hQ : IsCoeffBounded Q W₂) :
    IsCoeffBounded (P - Q) (W₁ + W₂) := by
  rw [sub_eq_add_neg]
  exact isCoeffBounded_add hP (isCoeffBounded_neg hQ)

theorem isCoeffBounded_mul_X_pow {P : ℤ[X]} {W : ℕ} (h : IsCoeffBounded P W) (k : ℕ) :
    IsCoeffBounded (Polynomial.X ^ k * P) W := by
  intro i
  rw [Polynomial.coeff_X_pow_mul']
  split_ifs
  · exact h (i - k)
  · simp

theorem isCoeffBounded_X_pow_mul {P : ℤ[X]} {W : ℕ} (h : IsCoeffBounded P W) (k : ℕ) :
    IsCoeffBounded (P * Polynomial.X ^ k) W := by
  rw [mul_comm]
  exact isCoeffBounded_mul_X_pow h k

private lemma natDegree_linear_eq_one {R : Type*} [CommRing R]
    {a b : R} (ha : a ≠ 0) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree = 1 := by
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact Polynomial.natDegree_C_mul_X a ha
  · rw [Polynomial.natDegree_C_mul_X a ha, Polynomial.natDegree_C]
    exact Nat.zero_lt_one

/-! ### Derivative Bounds and Taylor Expansion at `1` -/

/-- The `j`-th Hasse derivative of `P : ℤ[X]` evaluated at `1` equals
`∑ i ∈ range (N + 1), C(i, j) * a_i` when `natDegree P ≤ N`. -/
theorem eval_one_hasseDeriv_eq_sum {P : ℤ[X]} {N : ℕ} (hdeg : P.natDegree ≤ N) (j : ℕ) :
    (Polynomial.hasseDeriv j P).eval 1 =
      ∑ i ∈ Finset.range (N + 1), ((i.choose j : ℕ) : ℤ) * P.coeff i := by
  rw [Polynomial.hasseDeriv_apply, Polynomial.sum_def]
  change (Polynomial.evalRingHom (1 : ℤ))
      (∑ i ∈ P.support, Polynomial.monomial (i - j) (((i.choose j : ℕ) : ℤ) * P.coeff i)) = _
  rw [map_sum]
  have hsub : P.support ⊆ Finset.range (N + 1) := by
    intro i hi
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp i hi).trans hdeg)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Polynomial.eval_monomial]
  · intro i _ hi
    rw [Polynomial.notMem_support_iff] at hi
    simp [hi]

/-- Upper bound on the `j`-th Hasse derivative at `1` for polynomials of degree at most `N` and
coefficients bounded by `W`. -/
theorem abs_eval_one_hasseDeriv_le {P : ℤ[X]} {N W : ℕ}
    (hdeg : P.natDegree ≤ N) (hW : IsCoeffBounded P W) (j : ℕ) :
    |(((Polynomial.hasseDeriv j P).eval 1 : ℤ) : ℝ)| ≤
      (W : ℝ) * ((N : ℝ) + 1) ^ (j + 1) / (j.factorial : ℝ) := by
  have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := by positivity
  rw [le_div_iff₀ hfac_pos, eval_one_hasseDeriv_eq_sum hdeg j]
  have hsum_int :
      (|∑ i ∈ Finset.range (N + 1), ((i.choose j : ℕ) : ℤ) * P.coeff i| : ℤ) * (j.factorial : ℤ) ≤
        (W : ℤ) * ((N + 1 : ℕ) : ℤ) ^ (j + 1) := by
    calc
      (|∑ i ∈ Finset.range (N + 1), ((i.choose j : ℕ) : ℤ) * P.coeff i| : ℤ) *
          (j.factorial : ℤ)
        ≤ (∑ i ∈ Finset.range (N + 1), |((i.choose j : ℕ) : ℤ) * P.coeff i|) *
            (j.factorial : ℤ) := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.range (N + 1),
            ((j.factorial * i.choose j : ℕ) : ℤ) * |P.coeff i| := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_mul]
          ring
      _ ≤ ∑ _i ∈ Finset.range (N + 1), ((N + 1 : ℕ) : ℤ) ^ j * (W : ℤ) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hiN : i ≤ N + 1 := le_of_lt (Finset.mem_range.mp hi)
          have hdesc : j.factorial * i.choose j ≤ (N + 1) ^ j := by
            rw [← Nat.descFactorial_eq_factorial_mul_choose]
            exact (Nat.descFactorial_le_pow i j).trans (Nat.pow_le_pow_left hiN j)
          exact mul_le_mul (by exact_mod_cast hdesc) (hW i) (abs_nonneg _) (by positivity)
      _ = (W : ℤ) * ((N + 1 : ℕ) : ℤ) ^ (j + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ]
          ring
  have hreal :
      ((|(∑ i ∈ Finset.range (N + 1), ((i.choose j : ℕ) : ℤ) * P.coeff i)| : ℤ) : ℝ) *
        (j.factorial : ℝ) ≤ (W : ℝ) * ((N : ℝ) + 1) ^ (j + 1) := by
    exact_mod_cast hsum_int
  simpa only [Int.cast_abs] using hreal

/-- Equation (1): for a polynomial `P` of
degree at most `N` with integer coefficients bounded by `W`,
`|P^(j)(1)| ≤ W * (N + 1)^(j + 1)`. -/
theorem abs_eval_one_iterate_derivative_le {P : ℤ[X]} {N W : ℕ}
    (hdeg : P.natDegree ≤ N) (hW : IsCoeffBounded P W) (j : ℕ) :
    |(((Polynomial.derivative^[j] P).eval 1 : ℤ) : ℝ)| ≤ (W : ℝ) * ((N : ℝ) + 1) ^ (j + 1) := by
  have hderiv : Polynomial.derivative^[j] P = j.factorial • Polynomial.hasseDeriv j P := by
    have := congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℤ) j) P
    simpa [LinearMap.smul_apply] using this.symm
  rw [hderiv, nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_natCast]
  have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := by positivity
  have h := abs_eval_one_hasseDeriv_le hdeg hW j
  rw [le_div_iff₀ hfac_pos] at h
  have hmul :
      |(((j.factorial : ℤ) * (Polynomial.hasseDeriv j P).eval 1 : ℤ) : ℝ)| =
        |(((Polynomial.hasseDeriv j P).eval 1 : ℤ) : ℝ)| * (j.factorial : ℝ) := by
    rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_comm]
  simpa [mul_comm] using h

/-- Harmonic-factorial tail bound: `∑ j ∈ Icc (k + 1) N, 1 / j! < 2 / (k + 1)!`. -/
theorem sum_inv_factorial_lt (k N : ℕ) :
    ∑ j ∈ Finset.Icc (k + 1) N, (1 : ℝ) / (j.factorial : ℝ) < 2 / ((k + 1).factorial : ℝ) := by
  have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by positivity
  by_cases hle : k + 1 ≤ N
  · have hterm : ∀ r : ℕ, ((k + 1).factorial : ℝ) / ((k + 1 + r).factorial : ℝ) ≤
        (1 / 2 : ℝ) ^ r := by
      intro r
      induction r with
      | zero =>
        simp [div_self hfac_pos.ne']
      | succ r ih =>
        have hstep : ((k + 1 + (r + 1)).factorial : ℝ) =
            ((k + 1 + r).factorial : ℝ) * ((k + 1 + r + 1 : ℕ) : ℝ) := by
          rw [show k + 1 + (r + 1) = (k + 1 + r) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
            mul_comm]
        have h2 : (2 : ℝ) ≤ ((k + 1 + r + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 2 ≤ k + 1 + r + 1 by omega)
        rw [hstep, pow_succ, ← div_div]
        calc
          ((k + 1).factorial : ℝ) / ((k + 1 + r).factorial : ℝ) / ((k + 1 + r + 1 : ℕ) : ℝ)
            ≤ (1 / 2 : ℝ) ^ r / ((k + 1 + r + 1 : ℕ) : ℝ) := by gcongr
          _ ≤ (1 / 2 : ℝ) ^ r / 2 := by gcongr
          _ = (1 / 2 : ℝ) ^ r * (1 / 2) := by ring
    have hsum_le :
        ∑ j ∈ Finset.Icc (k + 1) N, ((k + 1).factorial : ℝ) / (j.factorial : ℝ) ≤
          ∑ r ∈ Finset.range (N - k), (1 / 2 : ℝ) ^ r := by
      have hbij :
          ∑ j ∈ Finset.Icc (k + 1) N, ((k + 1).factorial : ℝ) / (j.factorial : ℝ) =
            ∑ r ∈ Finset.range (N - k),
              ((k + 1).factorial : ℝ) / ((k + 1 + r).factorial : ℝ) := by
        refine Finset.sum_nbij (fun j ↦ j - (k + 1)) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_Icc] at hj
          rw [Finset.mem_range]
          omega
        · intro j₁ hj₁ j₂ hj₂ h
          simp only [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
          dsimp only at h
          omega
        · intro r hr
          simp only [Finset.mem_coe, Finset.mem_range] at hr
          refine ⟨k + 1 + r, ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_Icc]
            omega
          · dsimp only
            omega
        · intro j hj
          rw [Finset.mem_Icc] at hj
          have hadd : k + 1 + (j - (k + 1)) = j := by omega
          rw [hadd]
      rw [hbij]
      exact Finset.sum_le_sum fun r _ ↦ hterm r
    have hgeom : ∑ r ∈ Finset.range (N - k), (1 / 2 : ℝ) ^ r < 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (N - k) := by positivity
      have halg : ((1 / 2 : ℝ) ^ (N - k) - 1) / (1 / 2 - 1) =
          2 - 2 * (1 / 2 : ℝ) ^ (N - k) := by ring
      linarith
    have hmul :
        ((k + 1).factorial : ℝ) *
            ∑ j ∈ Finset.Icc (k + 1) N, (1 : ℝ) / (j.factorial : ℝ) < 2 := by
      rw [Finset.mul_sum]
      calc
        ∑ j ∈ Finset.Icc (k + 1) N, ((k + 1).factorial : ℝ) * ((1 : ℝ) / (j.factorial : ℝ))
          = ∑ j ∈ Finset.Icc (k + 1) N, ((k + 1).factorial : ℝ) / (j.factorial : ℝ) := by
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ ∑ r ∈ Finset.range (N - k), (1 / 2 : ℝ) ^ r := hsum_le
        _ < 2 := hgeom
    rwa [lt_div_iff₀' hfac_pos]
  · have hemp : Finset.Icc (k + 1) N = ∅ := Finset.Icc_eq_empty hle
    rw [hemp, Finset.sum_empty]
    positivity

private lemma hasseDeriv_eval_one_eq_zero_of_lt_rootMultiplicity {P : ℤ[X]} {j : ℕ}
    (hj : j < P.rootMultiplicity 1) :
    (Polynomial.hasseDeriv j P).eval 1 = 0 := by
  set k := P.rootMultiplicity 1
  by_cases hP : P = 0
  · simp [hP]
  · have hdvd : (Polynomial.X - Polynomial.C (1 : ℤ)) ^ k ∣ P :=
      Polynomial.pow_rootMultiplicity_dvd P 1
    rcases hdvd with ⟨Q, hQ⟩
    have htay : Polynomial.taylor 1 P = Polynomial.X ^ k * Polynomial.taylor 1 Q := by
      rw [hQ, Polynomial.taylor_mul, Polynomial.taylor_pow, Polynomial.taylor_X_sub_C]
    rw [← Polynomial.taylor_coeff, htay, Polynomial.coeff_X_pow_mul']
    simp [Nat.not_le.mpr hj]

private lemma hasseDeriv_eval_one_ne_zero_at_rootMultiplicity {P : ℤ[X]} (hP : P ≠ 0) :
    (Polynomial.hasseDeriv (P.rootMultiplicity 1) P).eval 1 ≠ 0 := by
  intro hzero
  set k := P.rootMultiplicity 1
  have hlt : ∀ j < k + 1, (Polynomial.taylor 1 P).coeff j = 0 := by
    intro j hj
    rw [Polynomial.taylor_coeff]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · exact hasseDeriv_eval_one_eq_zero_of_lt_rootMultiplicity h
    · exact hzero
  have hdvdX : Polynomial.X ^ (k + 1) ∣ Polynomial.taylor 1 P := by
    rw [Polynomial.X_pow_dvd_iff]
    exact hlt
  rcases hdvdX with ⟨R, hR⟩
  have hdvd : (Polynomial.X - Polynomial.C (1 : ℤ)) ^ (k + 1) ∣ P := by
    refine ⟨Polynomial.taylor (-1) R, ?_⟩
    have hback := congrArg (Polynomial.taylor (-1)) hR
    rw [Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero,
      Polynomial.taylor_mul, Polynomial.taylor_pow, Polynomial.taylor_X, map_neg, map_one,
      ← sub_eq_add_neg] at hback
    simpa [Polynomial.C_1] using hback
  exact (Polynomial.rootMultiplicity_le_iff hP 1 k).mp le_rfl hdvd

/-- The real evaluation of `P : ℤ[X]` at `α` via its Taylor expansion around `1`. -/
private lemma eval_map_real_eq_taylor_sum {P : ℤ[X]} {N : ℕ} (hdeg : P.natDegree ≤ N) (α : ℝ) :
    (P.map (Int.castRingHom ℝ)).eval α =
      ∑ j ∈ Finset.range (N + 1),
        (((Polynomial.hasseDeriv j P).eval 1 : ℤ) : ℝ) * (α - 1) ^ j := by
  have h1 : (P.map (Int.castRingHom ℝ)).eval α =
      ((P.map (Int.castRingHom ℝ)).taylor 1).eval (α - 1) := by
    rw [Polynomial.taylor_eval_sub]
  rw [h1]
  have hdeg_tay : ((P.map (Int.castRingHom ℝ)).taylor 1).natDegree ≤ N := by
    rw [Polynomial.natDegree_taylor]
    exact Polynomial.natDegree_map_le.trans hdeg
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_tay)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_map, ← map_one (Int.castRingHom ℝ),
    Polynomial.eval_map_apply]
  simp

private lemma rootMultiplicity_lt_of_ne_one_root {P : ℤ[X]} {N : ℕ}
    (hP : P ≠ 0) (hdeg : P.natDegree ≤ N) {α : ℝ}
    (hroot : (P.map (Int.castRingHom ℝ)).eval α = 0) (hα : α ≠ 1) :
    P.rootMultiplicity 1 < N := by
  set Pℝ := P.map (Int.castRingHom ℝ)
  have hPℝ : Pℝ ≠ 0 := by
    intro h0
    apply hP
    exact Polynomial.map_injective _ Int.cast_injective (by simpa [Pℝ] using h0)
  have hdvd1 : (Polynomial.X - Polynomial.C (1 : ℝ)) ^ P.rootMultiplicity 1 ∣ Pℝ := by
    rcases Polynomial.pow_rootMultiplicity_dvd P 1 with ⟨Q, hQ⟩
    refine ⟨Q.map (Int.castRingHom ℝ), ?_⟩
    have := congrArg (Polynomial.map (Int.castRingHom ℝ)) hQ
    simpa [Pℝ] using this
  rcases hdvd1 with ⟨Qℝ, hQℝ⟩
  have hQℝ_ne : Qℝ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hQℝ
    exact hPℝ hQℝ
  have hQℝ_root : Qℝ.eval α = 0 := by
    have hev := congrArg (Polynomial.eval α) hQℝ
    rw [hroot, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] at hev
    have hpow_ne : (α - 1) ^ P.rootMultiplicity 1 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hα)
    exact (mul_eq_zero.mp hev.symm).resolve_left hpow_ne
  have hQℝ_deg : 1 ≤ Qℝ.natDegree := by
    have hdvdα : Polynomial.X - Polynomial.C α ∣ Qℝ := Polynomial.dvd_iff_isRoot.mpr hQℝ_root
    have hle := Polynomial.natDegree_le_of_dvd hdvdα hQℝ_ne
    simpa [Polynomial.natDegree_X_sub_C] using hle
  have hdeg_eq : Pℝ.natDegree = P.rootMultiplicity 1 + Qℝ.natDegree := by
    rw [hQℝ, Polynomial.natDegree_mul (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero 1)) hQℝ_ne,
      Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hdeg_le : Pℝ.natDegree ≤ N := Polynomial.natDegree_map_le.trans hdeg
  omega

/-- Monotonicity of `k ↦ (k + 1)! / (N + 1)^(k + 2)` on `0 ≤ k ≤ N`. -/
theorem factorial_div_pow_antitone {N m k : ℕ} (hmk : m ≤ k) (hkN : k ≤ N) :
    (((k + 1).factorial : ℝ) / ((N : ℝ) + 1) ^ (k + 2)) ≤
      (((m + 1).factorial : ℝ) / ((N : ℝ) + 1) ^ (m + 2)) := by
  induction k, hmk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hmk ih =>
    have hstep :
        (((k + 1 + 1).factorial : ℝ) / ((N : ℝ) + 1) ^ (k + 1 + 2)) ≤
          (((k + 1).factorial : ℝ) / ((N : ℝ) + 1) ^ (k + 2)) := by
      have hpos : (0 : ℝ) < ((N : ℝ) + 1) ^ (k + 2) := by positivity
      have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hle : ((k + 2 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
        exact_mod_cast (show k + 2 ≤ N + 1 by omega)
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ,
        Nat.factorial_succ (k + 1), Nat.cast_mul, show k + 1 + 1 = k + 2 by omega]
      calc
        ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) / (((N : ℝ) + 1) ^ (k + 2) * ((N : ℝ) + 1))
          = (((k + 1).factorial : ℝ) / ((N : ℝ) + 1) ^ (k + 2)) *
              (((k + 2 : ℕ) : ℝ) / ((N : ℝ) + 1)) := by
            field_simp
        _ ≤ (((k + 1).factorial : ℝ) / ((N : ℝ) + 1) ^ (k + 2)) * 1 := by
            gcongr
            exact (div_le_one hN1).mpr hle
        _ = ((k + 1).factorial : ℝ) / ((N : ℝ) + 1) ^ (k + 2) := mul_one _
    exact hstep.trans (ih (Nat.le_of_succ_le hkN))

/-- Lemma 4.3 (exact-order form, ):
if `P : ℤ[X]` is nonzero of degree at most `N` with integer coefficients bounded by `W > 0`, and
`k = P.rootMultiplicity 1`, then every real root `α ≠ 1` satisfies
`|1 - α| > (k + 1)! / (2 W (N + 1)^(k + 2))`. -/
theorem abs_one_sub_gt_of_rootMultiplicity_eq {P : ℤ[X]} {N W : ℕ}
    (hP : P ≠ 0) (hdeg : P.natDegree ≤ N) (hW : IsCoeffBounded P W) (hWpos : 0 < W)
    {α : ℝ} (hroot : (P.map (Int.castRingHom ℝ)).eval α = 0) (hα : α ≠ 1) :
    (((P.rootMultiplicity 1 + 1).factorial : ℝ) /
        (2 * (W : ℝ) * ((N : ℝ) + 1) ^ (P.rootMultiplicity 1 + 2))) < |1 - α| := by
  set k := P.rootMultiplicity 1
  have hkN : k < N := rootMultiplicity_lt_of_ne_one_root hP hdeg hroot hα
  have hWreal : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hWpos
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  by_cases hclose : |α - 1| ≤ 1 / ((N : ℝ) + 1)
  · have htay := eval_map_real_eq_taylor_sum hdeg α
    rw [hroot] at htay
    have hsplit :
        ∑ j ∈ Finset.range (N + 1),
            (((Polynomial.hasseDeriv j P).eval 1 : ℤ) : ℝ) * (α - 1) ^ j =
          (((Polynomial.hasseDeriv k P).eval 1 : ℤ) : ℝ) * (α - 1) ^ k +
            ∑ j ∈ Finset.Icc (k + 1) N,
              (((Polynomial.hasseDeriv j P).eval 1 : ℤ) : ℝ) * (α - 1) ^ j := by
      have hdecomp : Finset.range (N + 1) = Finset.range (k + 1) ∪ Finset.Icc (k + 1) N := by
        ext j
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
        omega
      have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Icc (k + 1) N) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        rw [Finset.mem_range] at hj1
        rw [Finset.mem_Icc] at hj2
        omega
      rw [hdecomp, Finset.sum_union hdisj, Finset.sum_range_succ]
      have hzero :
          ∑ j ∈ Finset.range k,
            (((Polynomial.hasseDeriv j P).eval 1 : ℤ) : ℝ) * (α - 1) ^ j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [hasseDeriv_eval_one_eq_zero_of_lt_rootMultiplicity (Finset.mem_range.mp hj)]
        simp
      rw [hzero, zero_add]
    have hlin :
        (((Polynomial.hasseDeriv k P).eval 1 : ℤ) : ℝ) * (α - 1) ^ k =
          -∑ j ∈ Finset.Icc (k + 1) N,
            (((Polynomial.hasseDeriv j P).eval 1 : ℤ) : ℝ) * (α - 1) ^ j := by
      linarith
    have hpow_pos : (0 : ℝ) < |α - 1| ^ k := pow_pos (abs_pos.mpr (sub_ne_zero.mpr hα)) k
    have hge1 : (1 : ℝ) ≤ |(((Polynomial.hasseDeriv k P).eval 1 : ℤ) : ℝ)| := by
      have hne := hasseDeriv_eval_one_ne_zero_at_rootMultiplicity hP
      have hint : (1 : ℤ) ≤ |(Polynomial.hasseDeriv k P).eval 1| :=
        Int.one_le_abs hne
      exact_mod_cast hint
    have hdiv_sum :
        |(((Polynomial.hasseDeriv k P).eval 1 : ℤ) : ℝ)| ≤
          ∑ j ∈ Finset.Icc (k + 1) N,
            |(((Polynomial.hasseDeriv j P).eval 1 : ℤ) : ℝ)| * |α - 1| ^ (j - k) := by
      have hmul :
          |(((Polynomial.hasseDeriv k P).eval 1 : ℤ) : ℝ)| * |α - 1| ^ k ≤
            (∑ j ∈ Finset.Icc (k + 1) N,
              |(((Polynomial.hasseDeriv j P).eval 1 : ℤ) : ℝ)| * |α - 1| ^ (j - k)) *
              |α - 1| ^ k := by
        have hLHS :
            |(((Polynomial.hasseDeriv k P).eval 1 : ℤ) : ℝ)| * |α - 1| ^ k =
              |(((Polynomial.hasseDeriv k P).eval 1 : ℤ) : ℝ) * (α - 1) ^ k| := by
          rw [abs_mul, abs_pow]
        rw [hLHS, hlin, abs_neg]
        calc
          |∑ j ∈ Finset.Icc (k + 1) N,
              (((Polynomial.hasseDeriv j P).eval 1 : ℤ) : ℝ) * (α - 1) ^ j|
            ≤ ∑ j ∈ Finset.Icc (k + 1) N,
                |(((Polynomial.hasseDeriv j P).eval 1 : ℤ) : ℝ) * (α - 1) ^ j| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = (∑ j ∈ Finset.Icc (k + 1) N,
                |(((Polynomial.hasseDeriv j P).eval 1 : ℤ) : ℝ)| * |α - 1| ^ (j - k)) *
                |α - 1| ^ k := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hkj : k ≤ j := by
                rw [Finset.mem_Icc] at hj
                omega
              rw [abs_mul, abs_pow, mul_assoc, ← pow_add, Nat.sub_add_cancel hkj]
      exact le_of_mul_le_mul_right hmul hpow_pos
    have hupper :
        ∑ j ∈ Finset.Icc (k + 1) N,
            |(((Polynomial.hasseDeriv j P).eval 1 : ℤ) : ℝ)| * |α - 1| ^ (j - k) <
          (2 * (W : ℝ) * ((N : ℝ) + 1) ^ (k + 2) / ((k + 1).factorial : ℝ)) * |α - 1| := by
      have hterm : ∀ j ∈ Finset.Icc (k + 1) N,
          |(((Polynomial.hasseDeriv j P).eval 1 : ℤ) : ℝ)| * |α - 1| ^ (j - k) ≤
            (W : ℝ) * ((N : ℝ) + 1) ^ (k + 2) * |α - 1| * (1 / (j.factorial : ℝ)) := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        have hhd := abs_eval_one_hasseDeriv_le hdeg hW j
        have hpow_le :
            ((N : ℝ) + 1) ^ (j + 1) * |α - 1| ^ (j - k) ≤
              ((N : ℝ) + 1) ^ (k + 2) * |α - 1| := by
          have hexp1 : j + 1 = (k + 2) + (j - (k + 1)) := by omega
          have hexp2 : j - k = 1 + (j - (k + 1)) := by omega
          rw [hexp1, hexp2, pow_add ((N : ℝ) + 1) (k + 2), pow_add |α - 1| 1, pow_one]
          have hprod : ((N : ℝ) + 1) * |α - 1| ≤ 1 := by
            have := mul_le_mul_of_nonneg_left hclose hN1.le
            rwa [mul_one_div_cancel hN1.ne'] at this
          have hprod_pow : (((N : ℝ) + 1) * |α - 1|) ^ (j - (k + 1)) ≤ 1 :=
            pow_le_one₀ (by positivity) hprod
          calc
            ((N : ℝ) + 1) ^ (k + 2) * ((N : ℝ) + 1) ^ (j - (k + 1)) *
                (|α - 1| * |α - 1| ^ (j - (k + 1)))
              = ((N : ℝ) + 1) ^ (k + 2) * |α - 1| *
                  (((N : ℝ) + 1) * |α - 1|) ^ (j - (k + 1)) := by
                rw [mul_pow]; ring
            _ ≤ ((N : ℝ) + 1) ^ (k + 2) * |α - 1| * 1 := by gcongr
            _ = ((N : ℝ) + 1) ^ (k + 2) * |α - 1| := mul_one _
        calc
          |(((Polynomial.hasseDeriv j P).eval 1 : ℤ) : ℝ)| * |α - 1| ^ (j - k)
            ≤ ((W : ℝ) * ((N : ℝ) + 1) ^ (j + 1) / (j.factorial : ℝ)) * |α - 1| ^ (j - k) := by
              gcongr
          _ = (W : ℝ) * (((N : ℝ) + 1) ^ (j + 1) * |α - 1| ^ (j - k)) / (j.factorial : ℝ) := by
              ring
          _ ≤ (W : ℝ) * (((N : ℝ) + 1) ^ (k + 2) * |α - 1|) / (j.factorial : ℝ) := by
              gcongr
          _ = (W : ℝ) * ((N : ℝ) + 1) ^ (k + 2) * |α - 1| * (1 / (j.factorial : ℝ)) := by
              ring
      calc
        ∑ j ∈ Finset.Icc (k + 1) N,
            |(((Polynomial.hasseDeriv j P).eval 1 : ℤ) : ℝ)| * |α - 1| ^ (j - k)
          ≤ ∑ j ∈ Finset.Icc (k + 1) N,
              (W : ℝ) * ((N : ℝ) + 1) ^ (k + 2) * |α - 1| * (1 / (j.factorial : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = (W : ℝ) * ((N : ℝ) + 1) ^ (k + 2) * |α - 1| *
              ∑ j ∈ Finset.Icc (k + 1) N, (1 : ℝ) / (j.factorial : ℝ) := by
            rw [Finset.mul_sum]
        _ < (W : ℝ) * ((N : ℝ) + 1) ^ (k + 2) * |α - 1| * (2 / ((k + 1).factorial : ℝ)) := by
            have hpos : (0 : ℝ) < (W : ℝ) * ((N : ℝ) + 1) ^ (k + 2) * |α - 1| := by
              have : (0 : ℝ) < |α - 1| := abs_pos.mpr (sub_ne_zero.mpr hα)
              positivity
            exact mul_lt_mul_of_pos_left (sum_inv_factorial_lt k N) hpos
        _ = (2 * (W : ℝ) * ((N : ℝ) + 1) ^ (k + 2) / ((k + 1).factorial : ℝ)) * |α - 1| := by
            ring
    have h1lt : (1 : ℝ) <
        (2 * (W : ℝ) * ((N : ℝ) + 1) ^ (k + 2) / ((k + 1).factorial : ℝ)) * |α - 1| :=
      lt_of_le_of_lt (hge1.trans hdiv_sum) hupper
    have hden_pos : (0 : ℝ) < 2 * (W : ℝ) * ((N : ℝ) + 1) ^ (k + 2) := by positivity
    have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by positivity
    rw [abs_sub_comm]
    rw [div_lt_iff₀ hden_pos]
    have h1lt' := mul_lt_mul_of_pos_right h1lt hfac_pos
    have hsimp :
        2 * (W : ℝ) * ((N : ℝ) + 1) ^ (k + 2) / ((k + 1).factorial : ℝ) * |α - 1| *
          ((k + 1).factorial : ℝ) =
        |α - 1| * (2 * (W : ℝ) * ((N : ℝ) + 1) ^ (k + 2)) := by
      field_simp
    linarith
  · push Not at hclose
    have hfac_le : ((k + 1).factorial : ℝ) ≤ ((N : ℝ) + 1) ^ (k + 1) := by
      have hnat : (k + 1).factorial ≤ (N + 1) ^ (k + 1) :=
        (Nat.factorial_le_pow (k + 1)).trans (Nat.pow_le_pow_left (by omega) (k + 1))
      exact_mod_cast hnat
    have h2W : (1 : ℝ) < 2 * (W : ℝ) := by
      have : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hWpos
      linarith
    have hden_pos : (0 : ℝ) < 2 * (W : ℝ) * ((N : ℝ) + 1) ^ (k + 2) := by positivity
    have hbound :
        (((k + 1).factorial : ℝ) / (2 * (W : ℝ) * ((N : ℝ) + 1) ^ (k + 2))) <
          1 / ((N : ℝ) + 1) := by
      rw [div_lt_div_iff₀ hden_pos hN1]
      rw [one_mul, pow_succ ((N : ℝ) + 1) (k + 1)]
      have h1 : ((k + 1).factorial : ℝ) * ((N : ℝ) + 1) ≤
          ((N : ℝ) + 1) ^ (k + 1) * ((N : ℝ) + 1) := by gcongr
      have hprod_pos : (0 : ℝ) < ((N : ℝ) + 1) ^ (k + 1) * ((N : ℝ) + 1) :=
        mul_pos (pow_pos hN1 (k + 1)) hN1
      have h2 : ((N : ℝ) + 1) ^ (k + 1) * ((N : ℝ) + 1) <
          2 * (W : ℝ) * (((N : ℝ) + 1) ^ (k + 1) * ((N : ℝ) + 1)) := by
        nlinarith
      linarith
    rw [abs_sub_comm]
    exact hbound.trans hclose

/-- Lemma 4.3 (, sharp repaired form
with `k ≤ N`): if `P` has a root of order at most `k ≤ N` at `1`, then
`|1 - α| > (k + 1)! / (2 W (N + 1)^(k + 2))`. -/
theorem abs_one_sub_gt_of_rootMultiplicity_le {P : ℤ[X]} {N W k : ℕ}
    (hP : P ≠ 0) (hdeg : P.natDegree ≤ N) (hW : IsCoeffBounded P W) (hWpos : 0 < W)
    (hord : P.rootMultiplicity 1 ≤ k) (hkN : k ≤ N)
    {α : ℝ} (hroot : (P.map (Int.castRingHom ℝ)).eval α = 0) (hα : α ≠ 1) :
    (((k + 1).factorial : ℝ) / (2 * (W : ℝ) * ((N : ℝ) + 1) ^ (k + 2))) < |1 - α| := by
  have hmain := abs_one_sub_gt_of_rootMultiplicity_eq hP hdeg hW hWpos hroot hα
  have hmono := factorial_div_pow_antitone hord hkN
  have h2W : (0 : ℝ) < 2 * (W : ℝ) := by positivity
  calc
    (((k + 1).factorial : ℝ) / (2 * (W : ℝ) * ((N : ℝ) + 1) ^ (k + 2)))
      = (((k + 1).factorial : ℝ) / ((N : ℝ) + 1) ^ (k + 2)) / (2 * (W : ℝ)) := by
        rw [div_div, mul_comm (2 * (W : ℝ))]
    _ ≤ (((P.rootMultiplicity 1 + 1).factorial : ℝ) /
          ((N : ℝ) + 1) ^ (P.rootMultiplicity 1 + 2)) / (2 * (W : ℝ)) := by gcongr
    _ = (((P.rootMultiplicity 1 + 1).factorial : ℝ) /
          (2 * (W : ℝ) * ((N : ℝ) + 1) ^ (P.rootMultiplicity 1 + 2))) := by
        rw [div_div, mul_comm (2 * (W : ℝ))]
    _ < |1 - α| := hmain

/-- Unconditional version of Lemma 4.3 valid for all `k : ℕ` (including `k > N`), obtained by
capping the order bound at `min k N`. -/
theorem abs_one_sub_gt_of_rootMultiplicity_le_min {P : ℤ[X]} {N W k : ℕ}
    (hP : P ≠ 0) (hdeg : P.natDegree ≤ N) (hW : IsCoeffBounded P W) (hWpos : 0 < W)
    (hord : P.rootMultiplicity 1 ≤ k)
    {α : ℝ} (hroot : (P.map (Int.castRingHom ℝ)).eval α = 0) (hα : α ≠ 1) :
    (((min k N + 1).factorial : ℝ) /
        (2 * (W : ℝ) * ((N : ℝ) + 1) ^ (min k N + 2))) < |1 - α| := by
  have hkN : P.rootMultiplicity 1 < N := rootMultiplicity_lt_of_ne_one_root hP hdeg hroot hα
  exact abs_one_sub_gt_of_rootMultiplicity_le hP hdeg hW hWpos
    (le_min hord hkN.le) (min_le_right k N) hroot hα

/-- Case-1 counterexample to the literal statement of Lemma 4.3 when `k > N`:
for `N = 1`, `W = 1`, `k = 10`, `P(x) = x`, and `α = 0 ≠ 1`, all hypotheses hold while
`(11!)/(2 * 1 * 2^12) > 1 = |1 - 0|`. -/
theorem root_bound_with_order_counterexample :
    ∃ (P : ℤ[X]) (N W k : ℕ) (α : ℝ),
      P ≠ 0 ∧ P.natDegree ≤ N ∧ IsCoeffBounded P W ∧ 0 < W ∧
      P.rootMultiplicity 1 ≤ k ∧
      (P.map (Int.castRingHom ℝ)).eval α = 0 ∧ α ≠ 1 ∧
      |1 - α| < (((k + 1).factorial : ℝ) / (2 * (W : ℝ) * ((N : ℝ) + 1) ^ (k + 2))) := by
  refine ⟨Polynomial.X, 1, 1, 10, 0, Polynomial.X_ne_zero, by simp, ?_, by decide, ?_,
    by simp, by norm_num, ?_⟩
  · intro i
    rw [Polynomial.coeff_X]
    split_ifs <;> norm_num
  · have hnotroot : ¬Polynomial.IsRoot (Polynomial.X : ℤ[X]) 1 := by
      simp [Polynomial.IsRoot]
    rw [Polynomial.rootMultiplicity_eq_zero hnotroot]
    omega
  · norm_num [Nat.factorial]

/-! ### Chebyshev Polynomials and Root Multiplicity Bound at `1` -/

/-- Lemma 4.4 (Folklore, ):
for every integer `t`, `T_t(cos θ) = cos (t θ)`. -/
theorem chebyshev_T_eval_cos (t : ℕ) (θ : ℝ) :
    (Polynomial.Chebyshev.T ℝ (t : ℤ)).eval (Real.cos θ) = Real.cos ((t : ℝ) * θ) := by
  simp

/-- The Chebyshev Dirichlet kernel polynomial `g(x) = (1/2) T_0(x) + ∑_{t=1}^μ T_t(x)`. -/
noncomputable def chebyshevKernelPoly (μ : ℕ) : ℝ[X] :=
  Polynomial.C (1 / 2 : ℝ) * Polynomial.Chebyshev.T ℝ 0 +
    ∑ t ∈ Finset.Icc 1 μ, Polynomial.Chebyshev.T ℝ (t : ℤ)

theorem chebyshevKernelPoly_eval_one (μ : ℕ) :
    (chebyshevKernelPoly μ).eval 1 = (μ : ℝ) + 1 / 2 := by
  unfold chebyshevKernelPoly
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.Chebyshev.T_eval_one,
    mul_one]
  have hsum : (∑ t ∈ Finset.Icc 1 μ, Polynomial.Chebyshev.T ℝ (t : ℤ)).eval 1 = (μ : ℝ) := by
    change (Polynomial.evalRingHom (1 : ℝ))
        (∑ t ∈ Finset.Icc 1 μ, Polynomial.Chebyshev.T ℝ (t : ℤ)) = (μ : ℝ)
    rw [map_sum]
    simp [Finset.sum_const]
  rw [hsum]
  ring

theorem chebyshevKernelPoly_natDegree_le (μ : ℕ) :
    (chebyshevKernelPoly μ).natDegree ≤ μ := by
  unfold chebyshevKernelPoly
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact Polynomial.natDegree_C_mul_le _ _ |>.trans (by simp)
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun t ht ↦ by
      simp [Polynomial.Chebyshev.natDegree_T, (Finset.mem_Icc.mp ht).2]

theorem chebyshevKernelPoly_natDegree (μ : ℕ) (hμ : 1 ≤ μ) :
    (chebyshevKernelPoly μ).natDegree = μ := by
  apply le_antisymm (chebyshevKernelPoly_natDegree_le μ)
  have hcoeff : (chebyshevKernelPoly μ).coeff μ = (2 : ℝ) ^ (μ - 1) := by
    unfold chebyshevKernelPoly
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.Chebyshev.T_zero,
      Polynomial.coeff_one, ite_eq_right (by omega : μ ≠ 0), mul_zero, zero_add]
    change (Polynomial.lcoeff ℝ μ)
        (∑ t ∈ Finset.Icc 1 μ, Polynomial.Chebyshev.T ℝ (t : ℤ)) = _
    rw [map_sum]
    rw [Finset.sum_eq_single μ]
    · have hnd : (Polynomial.Chebyshev.T ℝ (μ : ℤ)).natDegree = μ := by
        simp [Polynomial.Chebyshev.natDegree_T]
      have hlc := Polynomial.Chebyshev.leadingCoeff_T ℝ (μ : ℤ)
      rw [Polynomial.leadingCoeff, hnd] at hlc
      simpa using hlc
    · intro t ht htne
      have hlt : t < μ := lt_of_le_of_ne (Finset.mem_Icc.mp ht).2 htne
      change (Polynomial.Chebyshev.T ℝ (t : ℤ)).coeff μ = 0
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      simpa [Polynomial.Chebyshev.natDegree_T] using hlt
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨hμ, le_rfl⟩) hnot
  have hne : (chebyshevKernelPoly μ).coeff μ ≠ 0 := by
    rw [hcoeff]
    positivity
  exact Polynomial.le_natDegree_of_ne_zero hne

/-- Trigonometric identity for `chebyshevKernelPoly`:
`2 sin(θ/2) * g(cos θ) = sin((μ + 1/2) θ)`. -/
theorem two_mul_sin_half_mul_chebyshevKernelPoly_eval_cos (μ : ℕ) (θ : ℝ) :
    2 * Real.sin (θ / 2) * (chebyshevKernelPoly μ).eval (Real.cos θ) =
      Real.sin (((μ : ℝ) + 1 / 2) * θ) := by
  induction μ with
  | zero =>
    simp [chebyshevKernelPoly]
    ring_nf
  | succ μ ih =>
    have hsplit :
        (chebyshevKernelPoly (μ + 1)).eval (Real.cos θ) =
          (chebyshevKernelPoly μ).eval (Real.cos θ) + Real.cos (((μ + 1 : ℕ) : ℝ) * θ) := by
      have hIcc : Finset.Icc 1 (μ + 1) = insert (μ + 1) (Finset.Icc 1 μ) := by
        ext t
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : μ + 1 ∉ Finset.Icc 1 μ := by simp
      unfold chebyshevKernelPoly
      rw [hIcc, Finset.sum_insert hnotmem, Polynomial.eval_add, Polynomial.eval_add,
        Polynomial.eval_add, chebyshev_T_eval_cos]
      ring
    rw [hsplit, mul_add, ih]
    have htrig :
        Real.sin (((μ + 1 : ℕ) : ℝ) * θ + θ / 2) - Real.sin (((μ + 1 : ℕ) : ℝ) * θ - θ / 2) =
          2 * Real.sin (θ / 2) * Real.cos (((μ + 1 : ℕ) : ℝ) * θ) := by
      rw [Real.sin_add, Real.sin_sub]
      ring
    have harg1 : (((μ + 1 : ℕ) : ℝ) + 1 / 2) * θ = ((μ + 1 : ℕ) : ℝ) * θ + θ / 2 := by
      push_cast; ring
    have harg2 : ((μ : ℝ) + 1 / 2) * θ = ((μ + 1 : ℕ) : ℝ) * θ - θ / 2 := by
      push_cast; ring
    rw [harg1, harg2]
    linarith

/-- Uniform pointwise bound on `chebyshevKernelPoly μ` over `[-1, 1)`:
`|g(x)| ≤ 1 / √(2 (1 - x))`. -/
theorem abs_chebyshevKernelPoly_le {μ : ℕ} {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x < 1) :
    |(chebyshevKernelPoly μ).eval x| ≤ 1 / Real.sqrt (2 * (1 - x)) := by
  set θ := Real.arccos x
  have hcos : Real.cos θ = x := Real.cos_arccos hx1 hx2.le
  have hθ_pos : 0 < θ := by
    have h0le : 0 ≤ θ := Real.arccos_nonneg x
    refine lt_of_le_of_ne h0le (fun h0 ↦ ?_)
    have : x = 1 := by rw [← hcos, ← h0, Real.cos_zero]
    linarith
  have hθ_le : θ ≤ Real.pi := Real.arccos_le_pi x
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h2sin_sq : (2 * Real.sin (θ / 2)) ^ 2 = 2 * (1 - x) := by
    have hcos2 := Real.cos_two_mul (θ / 2)
    rw [mul_div_cancel₀ _ two_ne_zero, hcos] at hcos2
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    nlinarith
  have h2sin_eq : 2 * Real.sin (θ / 2) = Real.sqrt (2 * (1 - x)) := by
    rw [← h2sin_sq, Real.sqrt_sq (by linarith)]
  have hid := two_mul_sin_half_mul_chebyshevKernelPoly_eval_cos μ θ
  rw [hcos, h2sin_eq] at hid
  have hsqrt_pos : 0 < Real.sqrt (2 * (1 - x)) := Real.sqrt_pos.mpr (by linarith)
  have heq : (chebyshevKernelPoly μ).eval x =
      Real.sin (((μ : ℝ) + 1 / 2) * θ) / Real.sqrt (2 * (1 - x)) :=
    eq_div_of_mul_eq hsqrt_pos.ne' (by linarith)
  rw [heq, abs_div, abs_of_pos hsqrt_pos]
  gcongr
  exact Real.abs_sin_le_one _

/-- Elementary telescoping bound for the Basel partial sum:
`∑ i ∈ Icc 1 N, 1 / i^2 < 241 / 144 < 16 * (4/7)^4`. -/
private lemma sum_Icc_inv_sq_lt_const (N : ℕ) :
    ∑ i ∈ Finset.Icc 1 N, (1 : ℝ) / (i : ℝ) ^ 2 < 241 / 144 := by
  have haux : ∀ n : ℕ, 4 ≤ n →
      ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (i : ℝ) ^ 2 ≤
        1 + 1 / 4 + 1 / 9 + 1 / 16 + (1 / 4 - 1 / (n : ℝ)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have hset : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
      rw [hset]
      norm_num
    | succ n hn ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
        rw [div_sub_div _ _ hn_pos.ne' hn1_pos.ne', one_mul, mul_one, Nat.cast_add, Nat.cast_one,
          add_sub_cancel_left]
        gcongr
        nlinarith
      linarith
  by_cases h4 : 4 ≤ N
  · have hle := haux N h4
    have hpos : (0 : ℝ) < 1 / (N : ℝ) := by
      have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      positivity
    linarith
  · have hsub : Finset.Icc 1 N ⊆ Finset.Icc 1 4 :=
      Finset.Icc_subset_Icc_right (by omega)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun (i : ℕ) _ _ ↦ (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (i : ℝ) ^ 2))
    have h4val : ∑ i ∈ Finset.Icc (1 : ℕ) 4, (1 : ℝ) / (i : ℝ) ^ 2 = 205 / 144 := by
      have hset : Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} := by decide
      rw [hset]
      norm_num
    linarith

/-- Concrete Chebyshev test polynomial `F(x) = (g(1 - 2x/N))^4` used in Lemma 4.5. -/
noncomputable def chebyshevTestPoly (N μ : ℕ) : ℝ[X] :=
  ((chebyshevKernelPoly μ).comp (Polynomial.C 1 - Polynomial.C (2 / (N : ℝ)) * Polynomial.X)) ^ 4

private lemma chebyshevTestPoly_eval_zero (N μ : ℕ) :
    (chebyshevTestPoly N μ).eval 0 = ((μ : ℝ) + 1 / 2) ^ 4 := by
  simp [chebyshevTestPoly, chebyshevKernelPoly_eval_one]

private lemma chebyshevTestPoly_natDegree {N μ : ℕ} (hN : 0 < N) (hμ : 1 ≤ μ) :
    (chebyshevTestPoly N μ).natDegree = 4 * μ := by
  unfold chebyshevTestPoly
  have hlin_deg :
      (Polynomial.C (1 : ℝ) - Polynomial.C (2 / (N : ℝ)) * Polynomial.X).natDegree = 1 := by
    have hcoeff_ne : -(2 / (N : ℝ)) ≠ 0 := by
      have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      exact neg_ne_zero.mpr (by positivity)
    have heq : Polynomial.C (1 : ℝ) - Polynomial.C (2 / (N : ℝ)) * Polynomial.X =
        Polynomial.C (-(2 / (N : ℝ))) * Polynomial.X + Polynomial.C 1 := by
      simp [sub_eq_add_neg, add_comm]
    rw [heq]
    exact natDegree_linear_eq_one hcoeff_ne
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_comp, chebyshevKernelPoly_natDegree μ hμ,
    hlin_deg, mul_one]

private lemma chebyshevTestPoly_dominates {N W μ : ℕ} (hN : 0 < N) (hW : 0 < W)
    (hμ : (4 / 7 : ℝ) * (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt N < (μ : ℝ)) :
    (W : ℝ) * ∑ i ∈ Finset.Icc 1 N, |(chebyshevTestPoly N μ).eval (i : ℝ)| <
      (chebyshevTestPoly N μ).eval 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  have hterm : ∀ i ∈ Finset.Icc 1 N,
      |(chebyshevTestPoly N μ).eval (i : ℝ)| ≤ (N : ℝ) ^ 2 / (16 * (i : ℝ) ^ 2) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hipos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi.1
    have hiN : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hi.2
    set x := (1 : ℝ) - 2 * (i : ℝ) / (N : ℝ)
    have hx1 : -1 ≤ x := by
      have : 2 * (i : ℝ) / (N : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hNpos]; linarith
      linarith
    have hx2 : x < 1 := by
      have : 0 < 2 * (i : ℝ) / (N : ℝ) := by positivity
      linarith
    have hg := abs_chebyshevKernelPoly_le (μ := μ) hx1 hx2
    have heval : (chebyshevTestPoly N μ).eval (i : ℝ) = ((chebyshevKernelPoly μ).eval x) ^ 4 := by
      simp [chebyshevTestPoly, x, div_mul_eq_mul_div]
    rw [heval, abs_pow]
    have h2x : 2 * (1 - x) = 4 * (i : ℝ) / (N : ℝ) := by
      simp only [x]; ring
    have h4i : (0 : ℝ) < 4 * (i : ℝ) / (N : ℝ) := by positivity
    calc
      |(chebyshevKernelPoly μ).eval x| ^ 4
        ≤ (1 / Real.sqrt (2 * (1 - x))) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hg 4
      _ = 1 / ((Real.sqrt (4 * (i : ℝ) / (N : ℝ))) ^ 2) ^ 2 := by
          rw [h2x, div_pow, one_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
      _ = 1 / (4 * (i : ℝ) / (N : ℝ)) ^ 2 := by
          rw [Real.sq_sqrt h4i.le]
      _ = (N : ℝ) ^ 2 / (16 * (i : ℝ) ^ 2) := by
          field_simp
          ring
  have hconst : (241 / 144 : ℝ) / 16 < (4 / 7 : ℝ) ^ 4 := by norm_num
  have hmu4 : (4 / 7 : ℝ) ^ 4 * (W : ℝ) * (N : ℝ) ^ 2 < (μ : ℝ) ^ 4 := by
    have hbase_nonneg : 0 ≤ (4 / 7 : ℝ) * (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt N := by positivity
    have hpow := pow_lt_pow_left₀ hμ hbase_nonneg (by decide : 4 ≠ 0)
    have hW4 : ((W : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (W : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hWpos.le]
      norm_num
    have hN4 : (Real.sqrt N) ^ 4 = (N : ℝ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hNpos.le]
    have hmul4 :
        ((4 / 7 : ℝ) * (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt N) ^ 4 =
          (4 / 7 : ℝ) ^ 4 * (W : ℝ) * (N : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, hW4, hN4]
    linarith
  have hF0 : (μ : ℝ) ^ 4 < (chebyshevTestPoly N μ).eval 0 := by
    rw [chebyshevTestPoly_eval_zero]
    have hμ0 : (0 : ℝ) ≤ (μ : ℝ) := Nat.cast_nonneg μ
    have : (μ : ℝ) < (μ : ℝ) + 1 / 2 := by linarith
    exact pow_lt_pow_left₀ this hμ0 (by decide : 4 ≠ 0)
  calc
    (W : ℝ) * ∑ i ∈ Finset.Icc 1 N, |(chebyshevTestPoly N μ).eval (i : ℝ)|
      ≤ (W : ℝ) * ∑ i ∈ Finset.Icc 1 N, ((N : ℝ) ^ 2 / (16 * (i : ℝ) ^ 2)) := by
        gcongr with i hi
        exact hterm i hi
    _ = ((W : ℝ) * (N : ℝ) ^ 2 / 16) * ∑ i ∈ Finset.Icc 1 N, (1 : ℝ) / (i : ℝ) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ < ((W : ℝ) * (N : ℝ) ^ 2 / 16) * (241 / 144 : ℝ) := by
        have hfac_pos : 0 < (W : ℝ) * (N : ℝ) ^ 2 / 16 := by positivity
        exact mul_lt_mul_of_pos_left (sum_Icc_inv_sq_lt_const N) hfac_pos
    _ = ((241 / 144 : ℝ) / 16) * (W : ℝ) * (N : ℝ) ^ 2 := by ring
    _ < (4 / 7 : ℝ) ^ 4 * (W : ℝ) * (N : ℝ) ^ 2 := by
        have hWN2 : 0 < (W : ℝ) * (N : ℝ) ^ 2 := by positivity
        nlinarith
    _ < (μ : ℝ) ^ 4 := hmu4
    _ < (chebyshevTestPoly N μ).eval 0 := hF0

/-- Lemma 4.5 (, degree upper-bound form as
proved in lines 708–746 and applied in Lemma 4.6): for all positive integers `N` and `W`, there
exists a polynomial `F : ℝ[X]` of degree `k ≤ ⌊(16/7) W^(1/4) √N⌋ + 4` such that
`F(0) > W ∑_{i=1}^N |F(i)|`. -/
theorem exists_chebyshev_test_poly {N W : ℕ} (hN : 0 < N) (hW : 0 < W) :
    ∃ F : ℝ[X],
      F.natDegree ≤ ⌊(16 / 7 : ℝ) * (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt N⌋₊ + 4 ∧
      (W : ℝ) * ∑ i ∈ Finset.Icc 1 N, |F.eval (i : ℝ)| < F.eval 0 := by
  set μ := ⌊(4 / 7 : ℝ) * (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt N⌋₊ + 1
  refine ⟨chebyshevTestPoly N μ, ?_, ?_⟩
  · rw [chebyshevTestPoly_natDegree hN (by omega)]
    have h4 : 4 * ⌊(4 / 7 : ℝ) * (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt N⌋₊ ≤
        ⌊(16 / 7 : ℝ) * (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt N⌋₊ := by
      refine Nat.le_floor ?_
      have hnn : 0 ≤ (4 / 7 : ℝ) * (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt N := by positivity
      have hle := Nat.floor_le hnn
      push_cast
      linarith
    omega
  · refine chebyshevTestPoly_dominates hN hW ?_
    have hlt := Nat.lt_floor_add_one ((4 / 7 : ℝ) * (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt N)
    simpa [μ] using hlt

/-- Companion to Lemma 4.5 matching the literal printed `≥` sign in line 703 of `main.tex`:
choosing a larger parameter `μ` also yields a polynomial `F` of degree at least
`⌊(16/7) W^(1/4) √N⌋ + 4` satisfying `F(0) > W ∑_{i=1}^N |F(i)|`. -/
theorem exists_chebyshev_test_poly_ge {N W : ℕ} (hN : 0 < N) (hW : 0 < W) :
    ∃ F : ℝ[X],
      ⌊(16 / 7 : ℝ) * (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt N⌋₊ + 4 ≤ F.natDegree ∧
      (W : ℝ) * ∑ i ∈ Finset.Icc 1 N, |F.eval (i : ℝ)| < F.eval 0 := by
  set μ := ⌊(16 / 7 : ℝ) * (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt N⌋₊ + 1
  refine ⟨chebyshevTestPoly N μ, ?_, ?_⟩
  · rw [chebyshevTestPoly_natDegree hN (by omega)]
    omega
  · refine chebyshevTestPoly_dominates hN hW ?_
    have hlt := Nat.lt_floor_add_one ((16 / 7 : ℝ) * (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt N)
    have hnn : (0 : ℝ) ≤ (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt N := by positivity
    have hcast : ((μ : ℕ) : ℝ) =
        (⌊(16 / 7 : ℝ) * (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt N⌋₊ : ℝ) + 1 := by
      simp [μ]
    linarith

/-! ### Euler Differential Operator and Lemma 4.6 -/

/-- The Euler operator `P ↦ X * P'` on `ℝ[X]`. -/
private noncomputable def eulerOp (P : ℝ[X]) : ℝ[X] :=
  Polynomial.X * Polynomial.derivative P

private lemma eulerOp_coeff (P : ℝ[X]) (i : ℕ) :
    (eulerOp P).coeff i = (i : ℝ) * P.coeff i := by
  unfold eulerOp
  cases i with
  | zero => simp
  | succ i =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast
    ring

private lemma eulerOp_iterate_coeff (P : ℝ[X]) (j i : ℕ) :
    (eulerOp^[j] P).coeff i = (i : ℝ) ^ j * P.coeff i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', eulerOp_coeff, ih, pow_succ']
    ring

private lemma eulerOp_natDegree_le (P : ℝ[X]) : (eulerOp P).natDegree ≤ P.natDegree := by
  by_cases hP : P = 0
  · simp [eulerOp, hP]
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
    rw [eulerOp_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hi, mul_zero]

private lemma eulerOp_iterate_natDegree_le (P : ℝ[X]) (j : ℕ) :
    (eulerOp^[j] P).natDegree ≤ P.natDegree := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (eulerOp_natDegree_le _).trans ih

private lemma pow_sub_dvd_eulerOp {P : ℝ[X]} {m : ℕ}
    (hdvd : (Polynomial.X - Polynomial.C (1 : ℝ)) ^ (m + 1) ∣ P) :
    (Polynomial.X - Polynomial.C (1 : ℝ)) ^ m ∣ eulerOp P := by
  rcases hdvd with ⟨Q, rfl⟩
  unfold eulerOp
  rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one, Nat.add_sub_cancel]
  refine ⟨Polynomial.X *
      (Polynomial.C ((m + 1 : ℕ) : ℝ) * Q + (Polynomial.X - Polynomial.C 1) * Q.derivative), ?_⟩
  rw [pow_succ (Polynomial.X - Polynomial.C (1 : ℝ)) m]
  ring

private lemma pow_sub_dvd_eulerOp_iterate {P : ℝ[X]} {k j : ℕ} (hjk : j ≤ k)
    (hdvd : (Polynomial.X - Polynomial.C (1 : ℝ)) ^ k ∣ P) :
    (Polynomial.X - Polynomial.C (1 : ℝ)) ^ (k - j) ∣ eulerOp^[j] P := by
  induction j with
  | zero => simpa using hdvd
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hprev := ih (Nat.le_of_succ_le hjk)
    have hsub : k - j = (k - (j + 1)) + 1 := by omega
    rw [hsub] at hprev
    exact pow_sub_dvd_eulerOp hprev

/-- Equation (2): if `(X - 1)^k ∣ P` and
`deg F < k`, then `∑_{i=0}^N a_i F(i) = 0`. -/
theorem sum_coeff_mul_eval_eq_zero {P : ℤ[X]} {N k : ℕ}
    (hdeg : P.natDegree ≤ N) (hdvd : (Polynomial.X - Polynomial.C (1 : ℤ)) ^ k ∣ P)
    {F : ℝ[X]} (hFdeg : F.natDegree < k) :
    ∑ i ∈ Finset.range (N + 1), (P.coeff i : ℝ) * F.eval (i : ℝ) = 0 := by
  set Pℝ := P.map (Int.castRingHom ℝ)
  have hdvdℝ : (Polynomial.X - Polynomial.C (1 : ℝ)) ^ k ∣ Pℝ := by
    rcases hdvd with ⟨Q, hQ⟩
    refine ⟨Q.map (Int.castRingHom ℝ), ?_⟩
    have := congrArg (Polynomial.map (Int.castRingHom ℝ)) hQ
    simpa [Pℝ] using this
  have hPℝ_deg : Pℝ.natDegree ≤ N := Polynomial.natDegree_map_le.trans hdeg
  have hpow_zero : ∀ j < k, ∑ i ∈ Finset.range (N + 1), (P.coeff i : ℝ) * (i : ℝ) ^ j = 0 := by
    intro j hjk
    have hdvdj := pow_sub_dvd_eulerOp_iterate hjk.le hdvdℝ
    have hev0 : (eulerOp^[j] Pℝ).eval 1 = 0 := by
      rcases hdvdj with ⟨Q, hQ⟩
      rw [hQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_pow (by omega), zero_mul]
    have hdegj : (eulerOp^[j] Pℝ).natDegree ≤ N :=
      (eulerOp_iterate_natDegree_le Pℝ j).trans hPℝ_deg
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdegj)] at hev0
    rw [← hev0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eulerOp_iterate_coeff, one_pow, mul_one, Polynomial.coeff_map]
    simp [mul_comm]
  calc
    ∑ i ∈ Finset.range (N + 1), (P.coeff i : ℝ) * F.eval (i : ℝ)
      = ∑ i ∈ Finset.range (N + 1),
          (P.coeff i : ℝ) * ∑ j ∈ Finset.range (F.natDegree + 1), F.coeff j * (i : ℝ) ^ j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Polynomial.eval_eq_sum_range]
    _ = ∑ j ∈ Finset.range (F.natDegree + 1),
          F.coeff j * ∑ i ∈ Finset.range (N + 1), (P.coeff i : ℝ) * (i : ℝ) ^ j := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [hpow_zero j (lt_of_lt_of_le (Finset.mem_range.mp hj) hFdeg), mul_zero]

/-- Factor out all powers of `X` from a nonzero `P : ℤ[X]`, preserving degree bound, coefficient
bound, and root multiplicity at `1`, while guaranteeing nonzero constant term. -/
private lemma exists_const_ne_zero_with_same_rootMultiplicity {P : ℤ[X]} {N W : ℕ}
    (hP : P ≠ 0) (hdeg : P.natDegree ≤ N) (hW : IsCoeffBounded P W) :
    ∃ Q : ℤ[X], Q ≠ 0 ∧ Q.coeff 0 ≠ 0 ∧ Q.natDegree ≤ N ∧ IsCoeffBounded Q W ∧
      Q.rootMultiplicity 1 = P.rootMultiplicity 1 := by
  set r := P.rootMultiplicity 0
  have hdvd : Polynomial.X ^ r ∣ P := by
    simpa [Polynomial.C_0, sub_zero] using Polynomial.pow_rootMultiplicity_dvd P 0
  rcases hdvd with ⟨Q, hQ⟩
  have hQne : Q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hQ
    exact hP hQ
  have hQ0 : Q.coeff 0 ≠ 0 := by
    intro h0
    have hX : Polynomial.X ∣ Q := Polynomial.X_dvd_iff.mpr h0
    rcases hX with ⟨R, rfl⟩
    have hdvd' : (Polynomial.X - Polynomial.C (0 : ℤ)) ^ (r + 1) ∣ P := by
      refine ⟨R, ?_⟩
      rw [map_zero, sub_zero, hQ, pow_succ]
      ring
    exact (Polynomial.rootMultiplicity_le_iff hP 0 r).mp le_rfl hdvd'
  have hQdeg : Q.natDegree ≤ N := by
    have hdeg_eq : P.natDegree = r + Q.natDegree := by
      rw [hQ, Polynomial.natDegree_mul (pow_ne_zero r Polynomial.X_ne_zero) hQne,
        Polynomial.natDegree_X_pow]
    omega
  have hQW : IsCoeffBounded Q W := by
    intro i
    have hcoeff : Q.coeff i = P.coeff (i + r) := by
      rw [hQ, Polynomial.coeff_X_pow_mul]
    rw [hcoeff]
    exact hW (i + r)
  have hQmult : Q.rootMultiplicity 1 = P.rootMultiplicity 1 := by
    rw [hQ, Polynomial.rootMultiplicity_mul (by rw [← hQ]; exact hP)]
    have hnot : ¬Polynomial.IsRoot ((Polynomial.X : ℤ[X]) ^ r) 1 := by
      simp [Polynomial.IsRoot]
    rw [Polynomial.rootMultiplicity_eq_zero hnot, zero_add]
  exact ⟨Q, hQne, hQ0, hQdeg, hQW, hQmult⟩

/-- Lemma 4.6: for every polynomial `P : ℤ[X]` of
degree at most `N` with integer coefficients bounded by `W`, the order of `1` as a root of `P` is
at most `⌊(16/7) W^(1/4) √N⌋ + 4`. -/
theorem rootMultiplicity_one_le {P : ℤ[X]} {N W : ℕ}
    (hdeg : P.natDegree ≤ N) (hW : IsCoeffBounded P W) :
    P.rootMultiplicity 1 ≤ ⌊(16 / 7 : ℝ) * (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt N⌋₊ + 4 := by
  by_cases hP : P = 0
  · simp [hP]
  · by_cases hW0 : W = 0
    · exfalso
      apply hP
      ext i
      have hi := hW i
      rw [hW0] at hi
      simpa using hi
    · by_cases hN0 : N = 0
      · rw [hN0] at hdeg
        have hconst : P = Polynomial.C (P.coeff 0) :=
          Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
        have hnotroot : ¬Polynomial.IsRoot P 1 := by
          rw [Polynomial.IsRoot, hconst, Polynomial.eval_C]
          intro h0
          rw [h0, map_zero] at hconst
          exact hP hconst
        rw [Polynomial.rootMultiplicity_eq_zero hnotroot]
        omega
      · obtain ⟨Q, hQne, hQ0, hQdeg, hQW, hQmult⟩ :=
          exists_const_ne_zero_with_same_rootMultiplicity hP hdeg hW
        rw [← hQmult]
        by_contra hgt
        push Not at hgt
        obtain ⟨F, hFdeg, hFdom⟩ :=
          exists_chebyshev_test_poly (Nat.pos_of_ne_zero hN0) (Nat.pos_of_ne_zero hW0)
        have hFlt : F.natDegree < Q.rootMultiplicity 1 := lt_of_le_of_lt hFdeg hgt
        have hsum0 :=
          sum_coeff_mul_eval_eq_zero hQdeg (Polynomial.pow_rootMultiplicity_dvd Q 1) hFlt
        have hsplit :
            (Q.coeff 0 : ℝ) * F.eval 0 +
              ∑ i ∈ Finset.Icc 1 N, (Q.coeff i : ℝ) * F.eval (i : ℝ) = 0 := by
          have hdecomp : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
            ext i
            simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
            omega
          rw [hdecomp, Finset.sum_insert (by simp)] at hsum0
          simpa using hsum0
        have hF0_pos : 0 < F.eval 0 := by
          have hnn : 0 ≤ (W : ℝ) * ∑ i ∈ Finset.Icc 1 N, |F.eval (i : ℝ)| := by positivity
          linarith
        have hQ0_ge : (1 : ℝ) ≤ |(Q.coeff 0 : ℝ)| := by
          have : (1 : ℤ) ≤ |Q.coeff 0| := Int.one_le_abs hQ0
          exact_mod_cast this
        have hcontra : F.eval 0 ≤ (W : ℝ) * ∑ i ∈ Finset.Icc 1 N, |F.eval (i : ℝ)| := by
          calc
            F.eval 0
              = 1 * |F.eval 0| := by rw [one_mul, abs_of_pos hF0_pos]
            _ ≤ |(Q.coeff 0 : ℝ)| * |F.eval 0| := by gcongr
            _ = |(Q.coeff 0 : ℝ) * F.eval 0| := (abs_mul _ _).symm
            _ = |-∑ i ∈ Finset.Icc 1 N, (Q.coeff i : ℝ) * F.eval (i : ℝ)| := by
                congr 1; linarith
            _ = |∑ i ∈ Finset.Icc 1 N, (Q.coeff i : ℝ) * F.eval (i : ℝ)| := abs_neg _
            _ ≤ ∑ i ∈ Finset.Icc 1 N, |(Q.coeff i : ℝ) * F.eval (i : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i ∈ Finset.Icc 1 N, (W : ℝ) * |F.eval (i : ℝ)| := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [abs_mul]
                have hi : |(Q.coeff i : ℝ)| ≤ (W : ℝ) := by exact_mod_cast hQW i
                gcongr
            _ = (W : ℝ) * ∑ i ∈ Finset.Icc 1 N, |F.eval (i : ℝ)| := by
                rw [Finset.mul_sum]
        linarith

/-! ### Theorem 4.2(1): Sub-exponential Lower Bound on Roots Near `1` -/

/-- Theorem 4.2(1) (, unconditional form
valid for all `N, W ≥ 1` and used in Section 5): every real root `α ≠ 1` of a nonzero `P : ℤ[X]`
of degree at most `N` and coefficients bounded by `W` satisfies
`|1 - α| > 1 / (2 W (N + 1)^((16/7) W^(1/4) √N + 6))`. -/
theorem subexp_root_lower_bound {P : ℤ[X]} {N W : ℕ}
    (hP : P ≠ 0) (hdeg : P.natDegree ≤ N) (hW : IsCoeffBounded P W) (hWpos : 0 < W)
    {α : ℝ} (hroot : (P.map (Int.castRingHom ℝ)).eval α = 0) (hα : α ≠ 1) :
    1 / (2 * (W : ℝ) * ((N : ℝ) + 1) ^ ((16 / 7 : ℝ) * (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt N + 6)) <
      |1 - α| := by
  set B := (16 / 7 : ℝ) * (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt N
  have hBnn : 0 ≤ B := by positivity
  have hord : P.rootMultiplicity 1 ≤ ⌊B⌋₊ + 4 := rootMultiplicity_one_le hdeg hW
  have hmain := abs_one_sub_gt_of_rootMultiplicity_le_min hP hdeg hW hWpos hord hroot hα
  set m := min (⌊B⌋₊ + 4) N
  have hfac_ge : (1 : ℝ) ≤ ((m + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (m + 1)
  have hm_le : (m : ℝ) + 2 ≤ B + 6 := by
    have h1 : m ≤ ⌊B⌋₊ + 4 := min_le_left _ _
    have h2 : (⌊B⌋₊ : ℝ) ≤ B := Nat.floor_le hBnn
    have h1' : (m : ℝ) ≤ (⌊B⌋₊ : ℝ) + 4 := by exact_mod_cast h1
    linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hpow_le : ((N : ℝ) + 1) ^ (m + 2) ≤ ((N : ℝ) + 1) ^ (B + 6) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; exact hm_le)
  have hWreal : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hWpos
  have hden1 : 0 < 2 * (W : ℝ) * ((N : ℝ) + 1) ^ (m + 2) := by positivity
  have hden2 : 0 < 2 * (W : ℝ) * ((N : ℝ) + 1) ^ (B + 6) := by positivity
  calc
    1 / (2 * (W : ℝ) * ((N : ℝ) + 1) ^ (B + 6))
      ≤ 1 / (2 * (W : ℝ) * ((N : ℝ) + 1) ^ (m + 2)) := by gcongr
    _ ≤ (((m + 1).factorial : ℝ) / (2 * (W : ℝ) * ((N : ℝ) + 1) ^ (m + 2))) := by gcongr
    _ < |1 - α| := hmain

/-- Theorem 4.2(1) (, sharp factorial form
matching line 600 of `main.tex` under the regime `⌊(16/7) W^(1/4) √N⌋ + 4 ≤ N`). -/
theorem subexp_root_lower_bound_factorial {P : ℤ[X]} {N W : ℕ}
    (hP : P ≠ 0) (hdeg : P.natDegree ≤ N) (hW : IsCoeffBounded P W) (hWpos : 0 < W)
    (hreg : ⌊(16 / 7 : ℝ) * (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt N⌋₊ + 4 ≤ N)
    {α : ℝ} (hroot : (P.map (Int.castRingHom ℝ)).eval α = 0) (hα : α ≠ 1) :
    ((⌊(16 / 7 : ℝ) * (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt N⌋₊.factorial : ℝ) /
        (2 * (W : ℝ) * ((N : ℝ) + 1) ^ ((16 / 7 : ℝ) * (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt N + 6))) <
      |1 - α| := by
  set B := (16 / 7 : ℝ) * (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt N
  have hBnn : 0 ≤ B := by positivity
  have hord : P.rootMultiplicity 1 ≤ ⌊B⌋₊ + 4 := rootMultiplicity_one_le hdeg hW
  have hmain := abs_one_sub_gt_of_rootMultiplicity_le hP hdeg hW hWpos hord hreg hroot hα
  have hfac_le : (⌊B⌋₊.factorial : ℝ) ≤ ((⌊B⌋₊ + 4 + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hpow_le : ((N : ℝ) + 1) ^ (⌊B⌋₊ + 4 + 2) ≤ ((N : ℝ) + 1) ^ (B + 6) := by
    rw [← Real.rpow_natCast]
    have hfl : (⌊B⌋₊ : ℝ) ≤ B := Nat.floor_le hBnn
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith)
  have hWreal : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hWpos
  have hden1 : 0 < 2 * (W : ℝ) * ((N : ℝ) + 1) ^ (⌊B⌋₊ + 4 + 2) := by positivity
  calc
    (⌊B⌋₊.factorial : ℝ) / (2 * (W : ℝ) * ((N : ℝ) + 1) ^ (B + 6))
      ≤ (⌊B⌋₊.factorial : ℝ) / (2 * (W : ℝ) * ((N : ℝ) + 1) ^ (⌊B⌋₊ + 4 + 2)) := by gcongr
    _ ≤ ((⌊B⌋₊ + 4 + 1).factorial : ℝ) / (2 * (W : ℝ) * ((N : ℝ) + 1) ^ (⌊B⌋₊ + 4 + 2)) := by
        gcongr
    _ < |1 - α| := hmain

/-- Case-1 counterexample to the literal factorial numerator of Theorem 4.2(1) when
`⌊(16/7) W^(1/4) √N⌋ > N`: for `N = 1`, `W = 10000`, `P(x) = 10000 x - 9999`, and
`α = 9999 / 10000 ≠ 1`, `deg P = 1 = N`, `max |a_i| = 10000 = W`, yet
`⌊(16/7) W^(1/4) √N⌋! / (2 W (N + 1)^((16/7) W^(1/4) √N + 6)) > 1 > |1 - α|`. -/
theorem subexp_root_lower_bound_factorial_counterexample :
    ∃ (P : ℤ[X]) (N W : ℕ) (α : ℝ),
      P ≠ 0 ∧ P.natDegree = N ∧ 0 < N ∧ IsCoeffBounded P W ∧ 0 < W ∧
      (P.map (Int.castRingHom ℝ)).eval α = 0 ∧ α ≠ 1 ∧
      |1 - α| <
        ((⌊(16 / 7 : ℝ) * (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt N⌋₊.factorial : ℝ) /
          (2 * (W : ℝ) * ((N : ℝ) + 1) ^
            ((16 / 7 : ℝ) * (W : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt N + 6))) := by
  refine ⟨Polynomial.C 10000 * Polynomial.X - Polynomial.C 9999, 1, 10000, 9999 / 10000,
    ?_, ?_, by decide, ?_, by decide, ?_, by norm_num, ?_⟩
  · intro h0
    have := congrArg (fun q : ℤ[X] ↦ q.coeff 1) h0
    simp at this
  · rw [sub_eq_add_neg, ← map_neg]
    exact natDegree_linear_eq_one (by decide : (10000 : ℤ) ≠ 0)
  · intro i
    rcases i with _ | _ | i
    · simp
    · simp
    · simp [Polynomial.coeff_X]
  · simp
    ring
  · have h10000 : ((10000 : ℕ) : ℝ) ^ (1 / 4 : ℝ) = 10 := by
      have h10 : ((10000 : ℕ) : ℝ) = (10 : ℝ) ^ (4 : ℝ) := by norm_num
      rw [h10, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
      norm_num
    have hsqrt1 : Real.sqrt (1 : ℕ) = 1 := by simp
    have hB : (16 / 7 : ℝ) * ((10000 : ℕ) : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (1 : ℕ) = 160 / 7 := by
      rw [h10000, hsqrt1]
      norm_num
    have hfl : ⌊(160 / 7 : ℝ)⌋₊ = 22 := by
      rw [Nat.floor_eq_iff (by norm_num)]
      norm_num
    rw [hB, hfl]
    have hpow : (((1 : ℕ) : ℝ) + 1) ^ ((160 / 7 : ℝ) + 6) ≤ (2 : ℝ) ^ (29 : ℕ) := by
      rw [← Real.rpow_natCast]
      have hbase : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
      rw [hbase]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hden_pos : 0 < 2 * ((10000 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) ^ ((160 / 7 : ℝ) + 6) := by
      positivity
    have hden_le : 2 * ((10000 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) ^ ((160 / 7 : ℝ) + 6) ≤
        2 * 10000 * (2 : ℝ) ^ (29 : ℕ) := by
      have : ((10000 : ℕ) : ℝ) = 10000 := by norm_num
      linarith [mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 2 * 10000)]
    have hnum : (22 : ℕ).factorial = 1124000727777607680000 := by decide
    calc
      |1 - (9999 / 10000 : ℝ)| < ((22 : ℕ).factorial : ℝ) / (2 * 10000 * (2 : ℝ) ^ (29 : ℕ)) := by
        rw [hnum]
        norm_num
      _ ≤ ((22 : ℕ).factorial : ℝ) /
            (2 * ((10000 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) ^ ((160 / 7 : ℝ) + 6)) := by
        gcongr

end Papers.arxiv_2405_02479

end
