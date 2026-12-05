module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yves Grandati, Christiane Quesne, "$m$-step
   rational extensions of the trigonometric Darboux-Pöschl-Teller potential based on para-Jacobi
   polynomials", arXiv:2410.05003, https://arxiv.org/abs/2410.05003. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CrumDarboux
public import PaperLib.Analysis.OrthogonalPolynomials.ParaJacobi
public import Papers.arxiv_2410_05003.Basic
public import Papers.arxiv_2410_05003.SpectralTools
public import Papers.arxiv_2410_05003.OneStep
public import Papers.arxiv_2410_05003.ExplicitExample

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Seed Normalization, Right-Endpoint Parameter Order, and Gauge Prefactor Discrepancies

Formal counterexamples (each satisfying all standing hypotheses of `arXiv:2410.05003v2`,
J. Math. Phys. 66 (2025) 102101) and sharp repaired identities for
Discrepancies 1, 2, and 3 in Grandati and Quesne (*"$m$-step rational extensions of the
trigonometric Darboux–Pöschl–Teller potential based on para-Jacobi polynomials"*,
`arXiv:2410.05003v2`):

1. **Discrepancy 1 — Ground-state trigonometric prefactor in Eq. (3.5)**:
   Substituting `1 - z = 2 sin² x` and `1 + z = 2 cos² x` into
   `ψ₀(x; α, β) = (1 - z)^((α + 1/2)/2) (1 + z)^((β + 1/2)/2)` yields the prefactor
   `2^((α + β + 1)/2)` rather than the printed `2^(α + β + 1)`
   (`erratum1_ground_norm_counterexample`, `erratum1_ground_norm_repaired`).
2. **Discrepancy 2 — Parameter order `(M, N)` vs `(N, M)` at `z = +1` in Eq. (3.23),
   Eqs. (5.10) & (5.12), and Eqs. (6.16), (6.20), & (6.21)**:
   Evaluating the reflection symmetry Eq. (3.20) at `z = -1` via Eq. (3.16) gives
   `p_n^{(-N,-M)}(1; λ) = b_n^{(M,N)} g_n^{(N,M)}(λ)` with swapped superscripts `(M, N)` in `b_n`,
   propagating to `b_{n_j}^{(M,N)}` in Eqs. (5.10) & (5.12) and to both `b_{n_j}^{(M,N)}` and the
   falling-factorial denominator `(N - 1)_k` in Eqs. (6.16), (6.20), & (6.21)
   (`erratum2a_eval_one_counterexample`, `erratum2a_eval_one_repaired`,
   `erratum2b_twoStep_wronskian_one_repaired`, `erratum2b_twoStep_wronskian_one_counterexample`,
   `repairedDetD`, `erratum2c_multiStep_wronskian_one_repaired`,
   `erratum2c_multiStep_wronskian_one_counterexample`, including explicit verification of the
   `(-1)^(n₁ + ⋯ + n_m - m M)` sign factor in Eq. (6.21)).
3. **Discrepancy 3 — Omitted `(dz/dx)` prefactors in Eq. (4.6) & Eqs. (6.37), (6.39),
   (6.41), and open- vs. closed-interval nodelessness in Sec. IV (Eq. (4.1))**:
   Absorbing `sin(2x)` from `dz/dx = -2 sin(2x)` into `ψ_{-1}(x; N, M)` leaves numerical factors
   `-2` in Eq. (4.6), `(-2)^m` in Eqs. (6.37) & (6.39), and `(-2)^(-(m - 1))` in Eq. (6.41);
   moreover, Eq. (4.1) characterizes nodelessness on the closed interval `z ∈ [-1, 1]` rather than
   the open interval `x ∈ (0, π/2)` (`erratum3a_*`, `erratum3b_*`, `erratum3c_*`).
-/

public section

noncomputable section

open Finset Filter Polynomial Set
open scoped ContDiff Nat Real Topology

namespace Papers.arxiv_2410_05003

/-! ### Internal Algebraic and Polynomial Evaluation Helpers -/

private lemma polyWronskian_two_eq (P Q : ℝ[X]) :
    polyWronskian ![P, Q] = P * Q.derivative - P.derivative * Q := by
  rw [polyWronskian_def, polyWronskianMatrix_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Function.iterate_zero,
    Function.iterate_one, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma det_mul_row_col {m : ℕ} (r c : Fin m → ℝ) (A : Fin m → Fin m → ℝ) :
    (Matrix.of fun i j ↦ r i * c j * A i j).det =
      (∏ i : Fin m, r i) * (∏ j : Fin m, c j) * (Matrix.of A).det := by
  simp only [Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Finset.prod_mul_distrib]
  rw [Fintype.prod_equiv σ (fun i ↦ r (σ i)) r (fun _ ↦ rfl)]
  ring

private lemma two_mul_sum_fin : ∀ m : ℕ, 2 * (∑ k : Fin m, k.val) = m * (m - 1)
  | 0 => by simp
  | d + 1 => by
      rw [Fin.sum_univ_castSucc, mul_add]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel]
      rw [two_mul_sum_fin d]
      rcases d with _ | d
      · simp
      · simp; ring

private lemma prod_two_pow_fin (m : ℕ) :
    (∏ k : Fin m, (2 : ℝ) ^ k.val) = (2 : ℝ) ^ (m * (m - 1) / 2) := by
  have hpow : ∀ r : ℕ, (∏ k : Fin r, (2 : ℝ) ^ k.val) = (2 : ℝ) ^ (∑ k : Fin r, k.val) := by
    intro r
    induction r with
    | zero => simp
    | succ d ih =>
        rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, pow_add]
        simp only [Fin.val_castSucc, ih]
  have hsum : (∑ k : Fin m, k.val) = m * (m - 1) / 2 := by
    have h2 := two_mul_sum_fin m
    omega
  rw [hpow, hsum]

private lemma sum_sub_const_fin :
    ∀ (m M : ℕ) (n : Fin m → ℕ), (∀ j, M ≤ n j) →
      (∑ j : Fin m, (n j - M)) = (∑ j : Fin m, n j) - m * M
  | 0, M, n, _ => by simp
  | d + 1, M, n, hM => by
      have hadd : ∀ (r : ℕ) (f : Fin r → ℕ), (∀ j, M ≤ f j) →
          (∑ j : Fin r, (f j - M)) + r * M = ∑ j : Fin r, f j := by
        intro r
        induction r with
        | zero => simp
        | succ s ih =>
            intro f hf
            rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
            have ihs := ih (fun j ↦ f j.castSucc) (fun j ↦ hf j.castSucc)
            have hlast := hf (Fin.last s)
            have hmul : (s + 1) * M = s * M + M := Nat.succ_mul s M
            omega
      have htot := hadd (d + 1) n hM
      omega

private lemma prod_neg_one_pow_sub_fin (m M : ℕ) (n : Fin m → ℕ) (hM : ∀ j, M ≤ n j) :
    (∏ j : Fin m, (-1 : ℝ) ^ (n j - M)) = (-1 : ℝ) ^ ((∑ j : Fin m, n j) - m * M) := by
  have hpow : ∀ (r : ℕ) (f : Fin r → ℕ),
      (∏ j : Fin r, (-1 : ℝ) ^ f j) = (-1 : ℝ) ^ (∑ j : Fin r, f j) := by
    intro r
    induction r with
    | zero => simp
    | succ d ih =>
        intro f
        rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, pow_add, ← ih]
  rw [hpow m (fun j ↦ n j - M), sum_sub_const_fin m M n hM]

private lemma jacobiPoly_1_1_2 :
    Polynomial.jacobiPoly ℝ 1 1 2 = C (15 / 4 : ℝ) * X ^ 2 - C (3 / 4 : ℝ) := by
  have hc1 : Ring.choose (3 : ℝ) 2 = 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) from rfl, Ring.choose_natCast]
    norm_num [Nat.choose]
  have hc2 : Ring.choose (6 : ℝ) 2 = 15 := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) from rfl, Ring.choose_natCast]
    norm_num [Nat.choose]
  rw [Polynomial.jacobiPoly_eq_sum_sub_one]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Ring.choose_zero_right]
  refine Polynomial.funext fun z ↦ ?_
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one]
  norm_num [Ring.choose_one_right]
  rw [hc1, hc2]
  ring

/-! ### 1. Discrepancy 1: Ground-State Trigonometric Prefactor in Eq. (3.5) -/

/-- Counterexample to the printed trigonometric normalization in Eq. (3.5)
(`arXiv:2410.05003v2`, Section III.A) at `(α, β, x) = (1, 1, π / 4) ∈ (0, π / 2)` in the
confining regime `α, β > 1 / 2`: `tdptGround 1 1 (π / 4) = 1`, whereas the printed expression
`2^(α + β + 1) (sin x)^(α + 1/2) (cos x)^(β + 1/2)` evaluates to `2 * √2 ≠ 1`, and the repaired
expression with `2^((α + β + 1) / 2)` evaluates to `1`. -/
theorem erratum1_ground_norm_counterexample :
    (1 / 2 : ℝ) < 1 ∧ (π / 4 : ℝ) ∈ Ioo 0 (π / 2) ∧
      tdptGround 1 1 (π / 4) = 1 ∧
      (2 : ℝ) ^ (1 + 1 + 1 : ℝ) * Real.sin (π / 4) ^ (1 + 1 / 2 : ℝ) *
        Real.cos (π / 4) ^ (1 + 1 / 2 : ℝ) = 2 * Real.sqrt 2 ∧
      tdptGround 1 1 (π / 4) ≠
        (2 : ℝ) ^ (1 + 1 + 1 : ℝ) * Real.sin (π / 4) ^ (1 + 1 / 2 : ℝ) *
          Real.cos (π / 4) ^ (1 + 1 / 2 : ℝ) ∧
      (2 : ℝ) ^ ((1 + 1 + 1 : ℝ) / 2) * Real.sin (π / 4) ^ (1 + 1 / 2 : ℝ) *
        Real.cos (π / 4) ^ (1 + 1 / 2 : ℝ) = 1 := by
  have hx : (π / 4 : ℝ) ∈ Ioo 0 (π / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hg : tdptGround 1 1 (π / 4) = 1 := by
    rw [tdptGround_def, show 2 * (π / 4 : ℝ) = π / 2 by ring, Real.cos_pi_div_two, sub_zero,
      add_zero, Real.one_rpow, one_mul]
  have hrep := (tdptGround_eq_sin_cos 1 1 hx).symm
  rw [hg] at hrep
  have h2 :
      (2 : ℝ) ^ (1 + 1 + 1 : ℝ) = 2 ^ ((1 + 1 + 1 : ℝ) / 2) * 2 ^ ((1 + 1 + 1 : ℝ) / 2) := by
    rw [← Real.rpow_add two_pos]
    norm_num
  have hsqrt : (2 : ℝ) ^ ((1 + 1 + 1 : ℝ) / 2) = 2 * Real.sqrt 2 := by
    rw [show (1 + 1 + 1 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add two_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hpr : (2 : ℝ) ^ (1 + 1 + 1 : ℝ) * Real.sin (π / 4) ^ (1 + 1 / 2 : ℝ) *
      Real.cos (π / 4) ^ (1 + 1 / 2 : ℝ) = 2 * Real.sqrt 2 := by
    calc (2 : ℝ) ^ (1 + 1 + 1 : ℝ) * Real.sin (π / 4) ^ (1 + 1 / 2 : ℝ) *
          Real.cos (π / 4) ^ (1 + 1 / 2 : ℝ)
        = (2 : ℝ) ^ ((1 + 1 + 1 : ℝ) / 2) * ((2 : ℝ) ^ ((1 + 1 + 1 : ℝ) / 2) *
            Real.sin (π / 4) ^ (1 + 1 / 2 : ℝ) * Real.cos (π / 4) ^ (1 + 1 / 2 : ℝ)) := by
          rw [h2]; ring
      _ = 2 * Real.sqrt 2 * 1 := by rw [hrep, hsqrt]
      _ = 2 * Real.sqrt 2 := mul_one _
  have hne : (1 : ℝ) ≠ 2 * Real.sqrt 2 := by
    have hgt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    linarith
  exact ⟨by norm_num, hx, hg, hpr, by rw [hg, hpr]; exact hne, hrep⟩

/-- Repaired identity for Eq. (3.5) (`arXiv:2410.05003v2`, Section III.A) on `(0, π / 2)`,
together with pointwise inequality against the printed `2^(α + β + 1)` normalization whenever
`α + β + 1 ≠ 0`. -/
theorem erratum1_ground_norm_repaired (α β : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    tdptGround α β x =
      (2 : ℝ) ^ ((α + β + 1) / 2) * Real.sin x ^ (α + 1 / 2) * Real.cos x ^ (β + 1 / 2) ∧
    (α + β + 1 ≠ 0 →
      tdptGround α β x ≠
        (2 : ℝ) ^ (α + β + 1) * Real.sin x ^ (α + 1 / 2) * Real.cos x ^ (β + 1 / 2)) := by
  have hrep := tdptGround_eq_sin_cos α β hx
  refine ⟨hrep, fun hsum heq ↦ ?_⟩
  have hpos := tdptGround_pos α β hx
  have h2 : (2 : ℝ) ^ (α + β + 1) =
      (2 : ℝ) ^ ((α + β + 1) / 2) * (2 : ℝ) ^ ((α + β + 1) / 2) := by
    rw [← Real.rpow_add two_pos]
    ring_nf
  have hmul : tdptGround α β x = (2 : ℝ) ^ ((α + β + 1) / 2) * tdptGround α β x := by
    calc tdptGround α β x
        = (2 : ℝ) ^ (α + β + 1) * Real.sin x ^ (α + 1 / 2) * Real.cos x ^ (β + 1 / 2) := heq
      _ = (2 : ℝ) ^ ((α + β + 1) / 2) *
            ((2 : ℝ) ^ ((α + β + 1) / 2) * Real.sin x ^ (α + 1 / 2) *
              Real.cos x ^ (β + 1 / 2)) := by rw [h2]; ring
      _ = (2 : ℝ) ^ ((α + β + 1) / 2) * tdptGround α β x := by rw [hrep]
  have hpow1 : (2 : ℝ) ^ ((α + β + 1) / 2) = 1 := by
    have h1 : (1 : ℝ) * tdptGround α β x = (2 : ℝ) ^ ((α + β + 1) / 2) * tdptGround α β x := by
      linarith
    exact (mul_right_cancel₀ hpos.ne' h1).symm
  rcases lt_trichotomy ((α + β + 1) / 2) 0 with hlt | hzero | hgt
  · linarith [Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hlt]
  · exact hsum (by linarith)
  · linarith [Real.one_lt_rpow one_lt_two hgt]

/-! ### 2. Discrepancy 2: Parameter Order `(M, N)` vs `(N, M)` at `z = +1` -/

/-- Counterexample to the printed right-endpoint identity Eq. (3.23) (Section III.B) at
`(N, M, n, λ) = (4, 3, 4, 0)`:
`p_4^{(-4,-3)}(1; 0) = -48`, whereas the printed expression `b_4^{(4,3)} g_4^{(4,3)}(0)` evaluates
to `-16 ≠ -48`, and the repaired expression `b_4^{(3,4)} g_4^{(4,3)}(0)` equals `-48`. -/
theorem erratum2a_eval_one_counterexample :
    1 ≤ 4 ∧ 1 ≤ 3 ∧ max 4 3 ≤ 4 ∧ 4 < 4 + 3 ∧
      (Polynomial.paraJacobiPoly ℝ 4 3 4 0).eval 1 = -48 ∧
      Polynomial.paraJacobiBoundaryConst ℝ 4 3 4 *
        Polynomial.paraJacobiReflectMap ℝ 4 3 4 0 = -16 ∧
      (Polynomial.paraJacobiPoly ℝ 4 3 4 0).eval 1 ≠
        Polynomial.paraJacobiBoundaryConst ℝ 4 3 4 *
          Polynomial.paraJacobiReflectMap ℝ 4 3 4 0 ∧
      (Polynomial.paraJacobiPoly ℝ 4 3 4 0).eval 1 =
        Polynomial.paraJacobiBoundaryConst ℝ 3 4 4 *
          Polynomial.paraJacobiReflectMap ℝ 4 3 4 0 := by
  have hev := Polynomial.eval_one_paraJacobiPoly ℝ 4 3 4 (by decide) (by decide) (by decide)
    (by decide) 0
  have hb43 : Polynomial.paraJacobiBoundaryConst ℝ 4 3 4 = 8 / 3 := by
    rw [Polynomial.paraJacobiBoundaryConst_def]
    norm_num [Nat.factorial]
  have hb34 : Polynomial.paraJacobiBoundaryConst ℝ 3 4 4 = 8 := by
    rw [Polynomial.paraJacobiBoundaryConst_def]
    norm_num [Nat.factorial]
  have hg : Polynomial.paraJacobiReflectMap ℝ 4 3 4 0 = -6 := by
    rw [Polynomial.paraJacobiReflectMap_def, Polynomial.paraJacobiCritParam_def]
    norm_num [Nat.factorial]
  have hev_val : (Polynomial.paraJacobiPoly ℝ 4 3 4 0).eval 1 = -48 := by
    rw [hev, hb34, hg]
    norm_num
  have hpr_val : Polynomial.paraJacobiBoundaryConst ℝ 4 3 4 *
      Polynomial.paraJacobiReflectMap ℝ 4 3 4 0 = -16 := by
    rw [hb43, hg]
    norm_num
  exact ⟨by decide, by decide, by decide, by decide, hev_val, hpr_val,
    by rw [hev_val, hpr_val]; norm_num, hev⟩

/-- Repaired identity for Eq. (3.23) (Section III.B):
`p_n^{(-N,-M)}(1; λ) = b_n^{(M,N)} g_n^{(N,M)}(λ)` with swapped parameters `(M, N)` in `b_n`. -/
theorem erratum2a_eval_one_repaired (N M n : ℕ) (hN1 : 1 ≤ N) (hN : N ≤ n) (hM : M ≤ n)
    (hnm : n < N + M) (lam : ℝ) :
    (Polynomial.paraJacobiPoly ℝ N M n lam).eval 1 =
      Polynomial.paraJacobiBoundaryConst ℝ M N n *
        Polynomial.paraJacobiReflectMap ℝ N M n lam := by
  rw [show (1 : ℝ) = -(-1) by norm_num,
    Polynomial.paraJacobiPoly_eval_neg ℝ N M n hN1 hN hM hnm lam (-1),
    Polynomial.eval_neg_one_paraJacobiPoly ℝ M N n hN1 hM hN (by omega)]
  have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  linear_combination (Polynomial.paraJacobiBoundaryConst ℝ M N n *
    Polynomial.paraJacobiReflectMap ℝ N M n lam) * hsq

private lemma eval_one_iterate_deriv_paraJacobiPoly (N M n k : ℕ)
    (hkN : k + 1 ≤ N) (hkM : k + 1 ≤ M) (hN : N ≤ n) (hM : M ≤ n) (hnm : n < N + M)
    (lam : ℝ) :
    (derivative^[k] (Polynomial.paraJacobiPoly ℝ N M n lam)).eval 1 =
      (1 / ((2 : ℝ) ^ k * Polynomial.paraJacobiFalling ℝ (N - 1) k)) *
        (Polynomial.paraJacobiBoundaryConst ℝ M N n *
          Polynomial.paraJacobiReflectMap ℝ N M n lam) *
        (Polynomial.paraJacobiFalling ℝ n k *
          Polynomial.paraJacobiFalling ℝ (N + M - n - 1) k) := by
  rw [Polynomial.iterate_derivative_paraJacobiPoly ℝ k N M n hkN hkM hN hM lam, eval_mul, eval_C]
  have hfall_N : Polynomial.paraJacobiFalling ℝ (N - 1) k ≠ 0 := by
    rw [Polynomial.paraJacobiFalling_def]
    exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.descFactorial_pos.mpr (by omega)))
  have hfall_n : Polynomial.paraJacobiFalling ℝ n k ≠ 0 := by
    rw [Polynomial.paraJacobiFalling_def]
    exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.descFactorial_pos.mpr (by omega)))
  have hpow2 : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  rcases lt_or_ge (n + k) (N + M) with _ | hle
  · rw [Polynomial.eval_one_paraJacobiPoly ℝ (N - k) (M - k) (n - k) (by omega)
        (by omega) (by omega) (by omega),
      Polynomial.paraJacobiBoundaryConst_sub ℝ k M N n hkM hkN hM hN,
      Polynomial.paraJacobiReflectMap_def, Polynomial.paraJacobiReflectMap_def,
      Polynomial.paraJacobiCritParam_sub ℝ k N M n hkN hkM hN hM (by omega),
      show (n - k) - (M - k) = n - M by omega,
      show (n - k) - (N - k) + 1 = n - N + 1 by omega,
      Polynomial.paraJacobiMultiShiftCoeff_def]
    field_simp [hfall_N, hfall_n, hpow2]
  · rw [Polynomial.paraJacobiPoly_eq_jacobiPoly_of_le ℝ (N - k) (M - k) (n - k) (by omega)
        (by omega) (by omega),
      eval_mul, eval_mul, eval_pow, eval_add, eval_X, eval_one,
      Polynomial.eval_one_jacobiPoly]
    have hch : Ring.choose (-((N - k : ℕ) : ℝ) + (((n - k) - (M - k) : ℕ) : ℝ))
        ((n - k) - (M - k)) = 0 := by
      have harg : -((N - k : ℕ) : ℝ) + (((n - k) - (M - k) : ℕ) : ℝ) =
          (((n + k - (N + M) : ℕ) : ℝ)) := by
        rw [Nat.cast_sub (by omega : k ≤ N), Nat.cast_sub (by omega : M - k ≤ n - k),
          Nat.cast_sub (by omega : k ≤ n), Nat.cast_sub (by omega : k ≤ M),
          Nat.cast_sub hle]
        push_cast
        ring
      rw [harg, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
      simp
    have hzero : Polynomial.paraJacobiFalling ℝ (N + M - n - 1) k = 0 := by
      rw [Polynomial.paraJacobiFalling_def, Nat.descFactorial_of_lt (by omega)]
      simp
    simp [hch, hzero]

/-- Repaired identity for Eqs. (5.10) & (5.12) (Section V.A): the `2 × 2` para-Jacobi Wronskian
at `z = 1` carries swapped parameters `(M, N)` in `b_{n₁}^{(M,N)} b_{n₂}^{(M,N)} / (8(N - 1))`. -/
theorem erratum2b_twoStep_wronskian_one_repaired (N M n₁ n₂ : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hn1N : N ≤ n₁) (hn1M : M ≤ n₁) (hn1 : n₁ < N + M)
    (hn2N : N ≤ n₂) (hn2M : M ≤ n₂) (hn2 : n₂ < N + M) (lam₁ lam₂ : ℝ) :
    (polyWronskian ![Polynomial.paraJacobiPoly ℝ N M n₁ lam₁,
      Polynomial.paraJacobiPoly ℝ N M n₂ lam₂]).eval 1 =
      (Polynomial.paraJacobiBoundaryConst ℝ M N n₁ *
        Polynomial.paraJacobiBoundaryConst ℝ M N n₂ / (8 * ((N : ℝ) - 1))) *
        (lam₁ + (-1 : ℝ) ^ (n₁ - N + 1) * Polynomial.paraJacobiCritParam ℝ N M n₁) *
        (lam₂ + (-1 : ℝ) ^ (n₂ - N + 1) * Polynomial.paraJacobiCritParam ℝ N M n₂) *
        (tdptNegEnergy N M n₁ - tdptNegEnergy N M n₂) := by
  rw [polyWronskian_two_eq, eval_sub, eval_mul, eval_mul]
  have h1_0 := Polynomial.eval_one_paraJacobiPoly ℝ N M n₁ (by omega) hn1N hn1M hn1 lam₁
  have h2_0 := Polynomial.eval_one_paraJacobiPoly ℝ N M n₂ (by omega) hn2N hn2M hn2 lam₂
  have h1_1 := eval_one_iterate_deriv_paraJacobiPoly N M n₁ 1 hN hM hn1N hn1M hn1 lam₁
  have h2_1 := eval_one_iterate_deriv_paraJacobiPoly N M n₂ 1 hN hM hn2N hn2M hn2 lam₂
  simp only [Function.iterate_one, pow_one, Polynomial.paraJacobiFalling_def, Nat.descFactorial_one,
    Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : 1 ≤ N + M - n₁),
    Nat.cast_sub (by omega : 1 ≤ N + M - n₂), Nat.cast_sub (by omega : n₁ ≤ N + M),
    Nat.cast_sub (by omega : n₂ ≤ N + M), Nat.cast_add, Nat.cast_one] at h1_1 h2_1
  rw [h1_0, h2_0, h1_1, h2_1, Polynomial.paraJacobiReflectMap_def,
    Polynomial.paraJacobiReflectMap_def, tdptNegEnergy_sub_tdptNegEnergy]
  have hsq : ∀ k : ℕ, (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := fun k ↦ by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hsign : (-1 : ℝ) ^ (n₁ - M) * (-1 : ℝ) ^ (n₁ - N + 1) *
      ((-1 : ℝ) ^ (n₂ - M) * (-1 : ℝ) ^ (n₂ - N + 1)) = 1 := by
    rw [← pow_add, ← pow_add, ← pow_add]
    exact Even.neg_one_pow ⟨n₁ + n₂ - M - N + 1, by omega⟩
  have hN1 : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : N ≠ 1))
  have hfac1 : (-1 : ℝ) ^ (n₁ - N + 1) * lam₁ + Polynomial.paraJacobiCritParam ℝ N M n₁ =
      (-1 : ℝ) ^ (n₁ - N + 1) *
        (lam₁ + (-1 : ℝ) ^ (n₁ - N + 1) * Polynomial.paraJacobiCritParam ℝ N M n₁) := by
    rw [mul_add, ← mul_assoc, hsq _, one_mul]
  have hfac2 : (-1 : ℝ) ^ (n₂ - N + 1) * lam₂ + Polynomial.paraJacobiCritParam ℝ N M n₂ =
      (-1 : ℝ) ^ (n₂ - N + 1) *
        (lam₂ + (-1 : ℝ) ^ (n₂ - N + 1) * Polynomial.paraJacobiCritParam ℝ N M n₂) := by
    rw [mul_add, ← mul_assoc, hsq _, one_mul]
  rw [hfac1, hfac2]
  calc _ = (Polynomial.paraJacobiBoundaryConst ℝ M N n₁ *
            Polynomial.paraJacobiBoundaryConst ℝ M N n₂) *
          ((-1 : ℝ) ^ (n₁ - M) * (-1 : ℝ) ^ (n₁ - N + 1) *
            ((-1 : ℝ) ^ (n₂ - M) * (-1 : ℝ) ^ (n₂ - N + 1))) *
          (lam₁ + (-1 : ℝ) ^ (n₁ - N + 1) * Polynomial.paraJacobiCritParam ℝ N M n₁) *
          (lam₂ + (-1 : ℝ) ^ (n₂ - N + 1) * Polynomial.paraJacobiCritParam ℝ N M n₂) *
          (((n₂ : ℝ) * ((N : ℝ) + (M : ℝ) - (n₂ : ℝ) - 1) -
            (n₁ : ℝ) * ((N : ℝ) + (M : ℝ) - (n₁ : ℝ) - 1)) / (2 * ((N : ℝ) - 1))) := by ring
    _ = _ := by rw [hsign, mul_one]; field_simp [hN1]; ring

/-- Counterexample to the printed `z = +1` Wronskian formula in Eq. (5.12) (Section V.A) at
`(N, M, n₁, n₂, λ₁, λ₂) = (4, 3, 5, 4, 0, 0)`:
the `2 × 2` Wronskian at `z = 1` equals `-768`, whereas the printed expression with unswapped
`b_{n₁}^{(4,3)} b_{n₂}^{(4,3)} / (8(4 - 1))` evaluates to `-512 / 3 ≠ -768`. -/
theorem erratum2b_twoStep_wronskian_one_counterexample :
    2 ≤ 4 ∧ 2 ≤ 3 ∧ max 4 3 ≤ 4 ∧ 4 < 5 ∧ 5 < 4 + 3 ∧
      (polyWronskian ![Polynomial.paraJacobiPoly ℝ 4 3 5 0,
        Polynomial.paraJacobiPoly ℝ 4 3 4 0]).eval 1 = -768 ∧
      (Polynomial.paraJacobiBoundaryConst ℝ 4 3 5 *
        Polynomial.paraJacobiBoundaryConst ℝ 4 3 4 / (8 * ((4 : ℝ) - 1))) *
        (0 + (-1 : ℝ) ^ (5 - 4 + 1) * Polynomial.paraJacobiCritParam ℝ 4 3 5) *
        (0 + (-1 : ℝ) ^ (4 - 4 + 1) * Polynomial.paraJacobiCritParam ℝ 4 3 4) *
        (tdptNegEnergy 4 3 5 - tdptNegEnergy 4 3 4) = -512 / 3 ∧
      (polyWronskian ![Polynomial.paraJacobiPoly ℝ 4 3 5 0,
        Polynomial.paraJacobiPoly ℝ 4 3 4 0]).eval 1 ≠
        (Polynomial.paraJacobiBoundaryConst ℝ 4 3 5 *
          Polynomial.paraJacobiBoundaryConst ℝ 4 3 4 / (8 * ((4 : ℝ) - 1))) *
          (0 + (-1 : ℝ) ^ (5 - 4 + 1) * Polynomial.paraJacobiCritParam ℝ 4 3 5) *
          (0 + (-1 : ℝ) ^ (4 - 4 + 1) * Polynomial.paraJacobiCritParam ℝ 4 3 4) *
          (tdptNegEnergy 4 3 5 - tdptNegEnergy 4 3 4) := by
  have hrep := erratum2b_twoStep_wronskian_one_repaired 4 3 5 4 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 0 0
  have hb543 : Polynomial.paraJacobiBoundaryConst ℝ 4 3 5 = 64 / 5 := by
    rw [Polynomial.paraJacobiBoundaryConst_def]; norm_num [Nat.factorial]
  have hb443 : Polynomial.paraJacobiBoundaryConst ℝ 4 3 4 = 8 / 3 := by
    rw [Polynomial.paraJacobiBoundaryConst_def]; norm_num [Nat.factorial]
  have hb534 : Polynomial.paraJacobiBoundaryConst ℝ 3 4 5 = 96 / 5 := by
    rw [Polynomial.paraJacobiBoundaryConst_def]; norm_num [Nat.factorial]
  have hb434 : Polynomial.paraJacobiBoundaryConst ℝ 3 4 4 = 8 := by
    rw [Polynomial.paraJacobiBoundaryConst_def]; norm_num [Nat.factorial]
  have hc5 : Polynomial.paraJacobiCritParam ℝ 4 3 5 = 5 / 3 := by
    rw [Polynomial.paraJacobiCritParam_def]; norm_num [Nat.factorial]
  have hc4 : Polynomial.paraJacobiCritParam ℝ 4 3 4 = 6 := by
    rw [Polynomial.paraJacobiCritParam_def]; norm_num [Nat.factorial]
  have hE : tdptNegEnergy 4 3 5 - tdptNegEnergy 4 3 4 = 12 := by
    rw [tdptNegEnergy_sub_tdptNegEnergy]; norm_num
  have htrue : (polyWronskian ![Polynomial.paraJacobiPoly ℝ 4 3 5 0,
      Polynomial.paraJacobiPoly ℝ 4 3 4 0]).eval 1 = -768 := by
    rw [hrep, hb534, hb434, hc5, hc4, hE]; norm_num
  have hprint : (Polynomial.paraJacobiBoundaryConst ℝ 4 3 5 *
      Polynomial.paraJacobiBoundaryConst ℝ 4 3 4 / (8 * ((4 : ℝ) - 1))) *
      (0 + (-1 : ℝ) ^ (5 - 4 + 1) * Polynomial.paraJacobiCritParam ℝ 4 3 5) *
      (0 + (-1 : ℝ) ^ (4 - 4 + 1) * Polynomial.paraJacobiCritParam ℝ 4 3 4) *
      (tdptNegEnergy 4 3 5 - tdptNegEnergy 4 3 4) = -512 / 3 := by
    rw [hb543, hb443, hc5, hc4, hE]; norm_num
  exact ⟨by decide, by decide, by decide, by decide, by decide, htrue, hprint,
    by rw [htrue, hprint]; norm_num⟩

/-- Falling-factorial determinant `D(n₁, …, n_m)` appearing in Eqs. (6.14), (6.15), and (6.21)
(Section VI.A):
`det_{0 ≤ k, j < m} ((n_j)_k * (N + M - n_j - 1)_k)`. -/
def repairedDetD (m N M : ℕ) (n : Fin m → ℕ) : ℝ :=
  (Matrix.of fun k j : Fin m ↦
    Polynomial.paraJacobiFalling ℝ (n j) k.val *
      Polynomial.paraJacobiFalling ℝ (N + M - n j - 1) k.val).det

/-- Definitional formula for `repairedDetD`. -/
theorem repairedDetD_def (m N M : ℕ) (n : Fin m → ℕ) :
    repairedDetD m N M n =
      (Matrix.of fun k j : Fin m ↦
        Polynomial.paraJacobiFalling ℝ (n j) k.val *
          Polynomial.paraJacobiFalling ℝ (N + M - n j - 1) k.val).det := by
  unfold repairedDetD
  rfl

/-- Repaired identities for Eqs. (6.20) & (6.21) (Section VI.A): the `m × m` para-Jacobi Wronskian
at `z = 1` carries swapped parameters `(M, N)`
in `b_{n_j}^{(M,N)}` and `(N - 1)_k` in the denominator, together with the explicit sign factor
`(-1)^((∑ j, n_j) - m M)` of Eq. (6.21). -/
theorem erratum2c_multiStep_wronskian_one_repaired (m N M : ℕ) (hmN : m ≤ N) (hmM : m ≤ M)
    (n : Fin m → ℕ) (hn : ∀ j, max N M ≤ n j ∧ n j < N + M) (lam : Fin m → ℝ) :
    (polyWronskian (fun j : Fin m ↦ Polynomial.paraJacobiPoly ℝ N M (n j) (lam j))).eval 1 =
      (∏ k : Fin m, (1 / ((2 : ℝ) ^ k.val * Polynomial.paraJacobiFalling ℝ (N - 1) k.val))) *
        (∏ j : Fin m, Polynomial.paraJacobiBoundaryConst ℝ M N (n j) *
          Polynomial.paraJacobiReflectMap ℝ N M (n j) (lam j)) *
        repairedDetD m N M n ∧
    (polyWronskian (fun j : Fin m ↦ Polynomial.paraJacobiPoly ℝ N M (n j) (lam j))).eval 1 =
      (-1 : ℝ) ^ ((∑ j : Fin m, n j) - m * M) *
        (∏ j : Fin m,
          ((-1 : ℝ) ^ (n j - N + 1) * lam j + Polynomial.paraJacobiCritParam ℝ N M (n j))) *
        ((∏ j : Fin m, Polynomial.paraJacobiBoundaryConst ℝ M N (n j)) /
          ((2 : ℝ) ^ (m * (m - 1) / 2) *
            ∏ k : Fin m, Polynomial.paraJacobiFalling ℝ (N - 1) k.val)) *
        repairedDetD m N M n := by
  have hfirst :
      (polyWronskian (fun j : Fin m ↦ Polynomial.paraJacobiPoly ℝ N M (n j) (lam j))).eval 1 =
        (∏ k : Fin m, (1 / ((2 : ℝ) ^ k.val * Polynomial.paraJacobiFalling ℝ (N - 1) k.val))) *
          (∏ j : Fin m, Polynomial.paraJacobiBoundaryConst ℝ M N (n j) *
            Polynomial.paraJacobiReflectMap ℝ N M (n j) (lam j)) *
          repairedDetD m N M n := by
    let Mpoly := polyWronskianMatrix fun j : Fin m ↦
      Polynomial.paraJacobiPoly ℝ N M (n j) (lam j)
    rw [polyWronskian_def, show Mpoly.det.eval (1 : ℝ) = evalRingHom (1 : ℝ) Mpoly.det from rfl,
      RingHom.map_det]
    have hmat : (evalRingHom (1 : ℝ)).mapMatrix Mpoly =
        Matrix.of fun k j : Fin m ↦
          (1 / ((2 : ℝ) ^ k.val * Polynomial.paraJacobiFalling ℝ (N - 1) k.val)) *
            (Polynomial.paraJacobiBoundaryConst ℝ M N (n j) *
              Polynomial.paraJacobiReflectMap ℝ N M (n j) (lam j)) *
            (Polynomial.paraJacobiFalling ℝ (n j) k.val *
              Polynomial.paraJacobiFalling ℝ (N + M - n j - 1) k.val) := by
      ext k j
      simp only [Mpoly, RingHom.mapMatrix_apply, polyWronskianMatrix_def, Matrix.of_apply,
        coe_evalRingHom]
      have hNj := le_trans (le_max_left N M) (hn j).1
      have hMj := le_trans (le_max_right N M) (hn j).1
      exact eval_one_iterate_deriv_paraJacobiPoly N M (n j) k.val
        (by omega) (by omega) hNj hMj (hn j).2 (lam j)
    rw [hmat, det_mul_row_col, ← repairedDetD_def]
  refine ⟨hfirst, ?_⟩
  rw [hfirst]
  have hden : (∏ k : Fin m,
        (1 / ((2 : ℝ) ^ k.val * Polynomial.paraJacobiFalling ℝ (N - 1) k.val))) =
      1 / ((2 : ℝ) ^ (m * (m - 1) / 2) *
        ∏ k : Fin m, Polynomial.paraJacobiFalling ℝ (N - 1) k.val) := by
    simp only [one_div, Finset.prod_inv_distrib, Finset.prod_mul_distrib, prod_two_pow_fin]
  have hnum : (∏ j : Fin m, Polynomial.paraJacobiBoundaryConst ℝ M N (n j) *
        Polynomial.paraJacobiReflectMap ℝ N M (n j) (lam j)) =
      (∏ j : Fin m, Polynomial.paraJacobiBoundaryConst ℝ M N (n j)) *
        ((-1 : ℝ) ^ ((∑ j : Fin m, n j) - m * M) *
          ∏ j : Fin m,
            ((-1 : ℝ) ^ (n j - N + 1) * lam j + Polynomial.paraJacobiCritParam ℝ N M (n j))) := by
    simp only [Polynomial.paraJacobiReflectMap_def, Finset.prod_mul_distrib]
    rw [prod_neg_one_pow_sub_fin m M n (fun j ↦ le_trans (le_max_right N M) (hn j).1)]
  rw [hden, hnum]
  ring

/-- Counterexample to the printed `m`-step Wronskian formula at `z = +1` in Eq. (6.21)
(Section VI.A) at
`(m, N, M, n, λ) = (2, 4, 3, ![5, 4], ![0, 0])`: the `2 × 2` Wronskian at `z = 1` equals `-768`
and the sign factor `(-1)^(n₁ + n₂ - 2 M)` equals `-1`, whereas the printed Eq. (6.21) formula
with unswapped `b_{n_j}^{(4,3)}` and `(M - 1)_k` evaluates to `-256 ≠ -768`. -/
theorem erratum2c_multiStep_wronskian_one_counterexample :
    2 ≤ 4 ∧ 2 ≤ 3 ∧
      (∀ j : Fin 2, max 4 3 ≤ ![5, 4] j ∧ ![5, 4] j < 4 + 3) ∧
      (![5, 4] : Fin 2 → ℕ) 1 < (![5, 4] : Fin 2 → ℕ) 0 ∧
      (polyWronskian (fun j : Fin 2 ↦
        Polynomial.paraJacobiPoly ℝ 4 3 (![5, 4] j) (![0, 0] j))).eval 1 = -768 ∧
      (-1 : ℝ) ^ (((∑ j : Fin 2, (![5, 4] : Fin 2 → ℕ) j) - 2 * 3)) = -1 ∧
      (-1 : ℝ) ^ (((∑ j : Fin 2, (![5, 4] : Fin 2 → ℕ) j) - 2 * 3)) *
        (∏ j : Fin 2,
          ((-1 : ℝ) ^ ((![5, 4] : Fin 2 → ℕ) j - 4 + 1) * (![0, 0] : Fin 2 → ℝ) j +
            Polynomial.paraJacobiCritParam ℝ 4 3 ((![5, 4] : Fin 2 → ℕ) j))) *
        ((∏ j : Fin 2, Polynomial.paraJacobiBoundaryConst ℝ 4 3 ((![5, 4] : Fin 2 → ℕ) j)) /
          ((2 : ℝ) ^ (2 * (2 - 1) / 2) *
            ∏ k : Fin 2, Polynomial.paraJacobiFalling ℝ (3 - 1) k.val)) *
        repairedDetD 2 4 3 ![5, 4] = -256 ∧
      (polyWronskian (fun j : Fin 2 ↦
        Polynomial.paraJacobiPoly ℝ 4 3 (![5, 4] j) (![0, 0] j))).eval 1 ≠
        (-1 : ℝ) ^ (((∑ j : Fin 2, (![5, 4] : Fin 2 → ℕ) j) - 2 * 3)) *
          (∏ j : Fin 2,
            ((-1 : ℝ) ^ ((![5, 4] : Fin 2 → ℕ) j - 4 + 1) * (![0, 0] : Fin 2 → ℝ) j +
              Polynomial.paraJacobiCritParam ℝ 4 3 ((![5, 4] : Fin 2 → ℕ) j))) *
          ((∏ j : Fin 2, Polynomial.paraJacobiBoundaryConst ℝ 4 3 ((![5, 4] : Fin 2 → ℕ) j)) /
            ((2 : ℝ) ^ (2 * (2 - 1) / 2) *
              ∏ k : Fin 2, Polynomial.paraJacobiFalling ℝ (3 - 1) k.val)) *
          repairedDetD 2 4 3 ![5, 4] := by
  have hdom : ∀ j : Fin 2, max 4 3 ≤ ![5, 4] j ∧ ![5, 4] j < 4 + 3 := fun j ↦ by
    fin_cases j <;> decide
  have hvec : (fun j : Fin 2 ↦ Polynomial.paraJacobiPoly ℝ 4 3 (![5, 4] j) (![0, 0] j)) =
      ![Polynomial.paraJacobiPoly ℝ 4 3 5 0, Polynomial.paraJacobiPoly ℝ 4 3 4 0] := by
    ext j; fin_cases j <;> rfl
  have htrue : (polyWronskian (fun j : Fin 2 ↦
      Polynomial.paraJacobiPoly ℝ 4 3 (![5, 4] j) (![0, 0] j))).eval 1 = -768 := by
    rw [hvec]
    exact erratum2b_twoStep_wronskian_one_counterexample.2.2.2.2.2.1
  have hsign : (-1 : ℝ) ^ (((∑ j : Fin 2, (![5, 4] : Fin 2 → ℕ) j) - 2 * 3)) = -1 := by
    rw [Fin.sum_univ_two]
    norm_num
  have hdet : repairedDetD 2 4 3 ![5, 4] = 3 := by
    rw [repairedDetD_def, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Polynomial.paraJacobiFalling_def]
    norm_num [Nat.descFactorial]
  have hb5 : Polynomial.paraJacobiBoundaryConst ℝ 4 3 5 = 64 / 5 := by
    rw [Polynomial.paraJacobiBoundaryConst_def]; norm_num [Nat.factorial]
  have hb4 : Polynomial.paraJacobiBoundaryConst ℝ 4 3 4 = 8 / 3 := by
    rw [Polynomial.paraJacobiBoundaryConst_def]; norm_num [Nat.factorial]
  have hc5 : Polynomial.paraJacobiCritParam ℝ 4 3 5 = 5 / 3 := by
    rw [Polynomial.paraJacobiCritParam_def]; norm_num [Nat.factorial]
  have hc4 : Polynomial.paraJacobiCritParam ℝ 4 3 4 = 6 := by
    rw [Polynomial.paraJacobiCritParam_def]; norm_num [Nat.factorial]
  have hpr :
      (-1 : ℝ) ^ (((∑ j : Fin 2, (![5, 4] : Fin 2 → ℕ) j) - 2 * 3)) *
        (∏ j : Fin 2,
          ((-1 : ℝ) ^ ((![5, 4] : Fin 2 → ℕ) j - 4 + 1) * (![0, 0] : Fin 2 → ℝ) j +
            Polynomial.paraJacobiCritParam ℝ 4 3 ((![5, 4] : Fin 2 → ℕ) j))) *
        ((∏ j : Fin 2, Polynomial.paraJacobiBoundaryConst ℝ 4 3 ((![5, 4] : Fin 2 → ℕ) j)) /
          ((2 : ℝ) ^ (2 * (2 - 1) / 2) *
            ∏ k : Fin 2, Polynomial.paraJacobiFalling ℝ (3 - 1) k.val)) *
        repairedDetD 2 4 3 ![5, 4] = -256 := by
    rw [hsign, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.paraJacobiFalling_def]
    rw [hb5, hb4, hc5, hc4, hdet]
    norm_num [Nat.descFactorial]
  exact ⟨by decide, by decide, hdom, by decide, htrue, hsign, hpr,
    by rw [htrue, hpr]; norm_num⟩

/-! ### 3. Discrepancy 3: Omitted `(dz/dx)` Prefactors and Open vs. Closed Nodelessness -/

/-- Counterexamples to Eq. (4.6) (Section IV), where
the `-2` prefactor from `dz/dx = -2 sin(2x)` is omitted:
1. At `(N, M, n, k, λ, x) = (2, 2, 2, 1, 1, π / 4)`: `oneStepRegCond 2 2 2 1` holds and
   `oneStepExcitedWave = -6`, whereas the printed Eq. (4.6) formula evaluates to `3 ≠ -6`.
2. At `(N, M, n, k, λ, x) = (3, 3, 4, 0, -1 / 2, π / 4)` (ground excited mode `k = 0`):
   `oneStepExcitedWave = 8 / 3`, whereas the printed Eq. (4.6) formula gives `-4 / 3 ≠ 8 / 3`.
3. At `(N, M, n, k, λ, x) = (3, 3, 4, 1, -1, π / 4)`: `oneStepRegCond 3 3 4 (-1)` holds and
   `oneStepExcitedWave = -8`, whereas the printed Eq. (4.6) formula evaluates to `4 ≠ -8`. -/
theorem erratum3a_oneStep_excited_counterexample :
    (oneStepRegCond 2 2 2 1 ∧ (π / 4 : ℝ) ∈ Ioo 0 (π / 2) ∧
      oneStepExcitedWave 2 2 2 1 1 (π / 4) = -6 ∧
      tdptGround 1 1 (π / 4) * ((oneStepPolyQ 2 2 2 1 (1 : ℤ)).eval (Real.cos (2 * (π / 4))) /
        (Polynomial.paraJacobiPoly ℝ 2 2 2 1).eval (Real.cos (2 * (π / 4)))) = 3 ∧
      oneStepExcitedWave 2 2 2 1 1 (π / 4) ≠
        tdptGround 1 1 (π / 4) * ((oneStepPolyQ 2 2 2 1 (1 : ℤ)).eval (Real.cos (2 * (π / 4))) /
          (Polynomial.paraJacobiPoly ℝ 2 2 2 1).eval (Real.cos (2 * (π / 4))))) ∧
    (oneStepRegCond 3 3 4 (-1 / 2) ∧ (π / 4 : ℝ) ∈ Ioo 0 (π / 2) ∧
      oneStepExcitedWave 3 3 4 0 (-1 / 2) (π / 4) = 8 / 3 ∧
      tdptGround 2 2 (π / 4) *
        ((oneStepPolyQ 3 3 4 (-1 / 2) (0 : ℤ)).eval (Real.cos (2 * (π / 4))) /
          (Polynomial.paraJacobiPoly ℝ 3 3 4 (-1 / 2)).eval (Real.cos (2 * (π / 4)))) = -4 / 3 ∧
      oneStepExcitedWave 3 3 4 0 (-1 / 2) (π / 4) ≠
        tdptGround 2 2 (π / 4) *
          ((oneStepPolyQ 3 3 4 (-1 / 2) (0 : ℤ)).eval (Real.cos (2 * (π / 4))) /
            (Polynomial.paraJacobiPoly ℝ 3 3 4 (-1 / 2)).eval (Real.cos (2 * (π / 4))))) ∧
    (oneStepRegCond 3 3 4 (-1) ∧ (π / 4 : ℝ) ∈ Ioo 0 (π / 2) ∧
      oneStepExcitedWave 3 3 4 1 (-1) (π / 4) = -8 ∧
      tdptGround 2 2 (π / 4) * ((oneStepPolyQ 3 3 4 (-1) (1 : ℤ)).eval (Real.cos (2 * (π / 4))) /
        (Polynomial.paraJacobiPoly ℝ 3 3 4 (-1)).eval (Real.cos (2 * (π / 4)))) = 4 ∧
      oneStepExcitedWave 3 3 4 1 (-1) (π / 4) ≠
        tdptGround 2 2 (π / 4) * ((oneStepPolyQ 3 3 4 (-1) (1 : ℤ)).eval (Real.cos (2 * (π / 4))) /
          (Polynomial.paraJacobiPoly ℝ 3 3 4 (-1)).eval (Real.cos (2 * (π / 4))))) := by
  have hreg222 : oneStepRegCond 2 2 2 1 := oneStep_concrete_witness.1
  have hpi4 : (π / 4 : ℝ) ∈ Ioo 0 (π / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hcos4 : Real.cos (2 * (π / 4 : ℝ)) = 0 := by
    rw [show 2 * (π / 4 : ℝ) = π / 2 by ring, Real.cos_pi_div_two]
  have hp222 : (Polynomial.paraJacobiPoly ℝ 2 2 2 1).eval 0 = 1 := by
    rw [Polynomial.paraJacobiPoly_eq_jacobiPoly_of_lt ℝ 2 2 2
      (by decide) (by decide) (by decide) 1]
    norm_num [Nat.factorial]
    rw [Polynomial.jacobiPoly_one]
    simp only [eval_add, eval_mul, eval_X, eval_C]
    norm_num
  have hg11_4 : tdptGround 1 1 (π / 4) = 1 := by
    rw [tdptGround_def, hcos4]; norm_num
  have hpr1 : tdptGround 1 1 (π / 4) *
      ((oneStepPolyQ 2 2 2 1 (1 : ℤ)).eval (Real.cos (2 * (π / 4))) /
        (Polynomial.paraJacobiPoly ℝ 2 2 2 1).eval (Real.cos (2 * (π / 4)))) = 3 := by
    rw [hg11_4, hcos4, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, oneStepPolyQ_nat,
      Polynomial.paraJacobiShiftCoeff_def]
    norm_num
    rw [hp222, jacobiPoly_1_1_2, Polynomial.jacobiPoly_one]
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    norm_num
  have hexc1 : oneStepExcitedWave 2 2 2 1 1 (π / 4) = -6 := by
    have heq := oneStepExcitedWave_eq 2 2 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) hreg222 1 hpi4
    simp only [Nat.reduceSub, Nat.cast_one] at heq
    linarith [heq, hpr1]
  have hreg334_half : oneStepRegCond 3 3 4 (-1 / 2) := by
    rw [oneStepRegCond_def]
    refine Or.inr (Or.inr (Or.inr ⟨by decide, by decide, ?_, by norm_num⟩))
    rw [example_critParams.2.1]; norm_num
  have hreg334 : oneStepRegCond 3 3 4 (-1) := by
    rw [oneStepRegCond_def]
    refine Or.inr (Or.inr (Or.inr ⟨by decide, by decide, ?_, by norm_num⟩))
    rw [example_critParams.2.1]; norm_num
  have hp223_eval : (Polynomial.paraJacobiPoly ℝ 2 2 3 (-(1 / 8))).eval 0 = -1 := by
    rw [Polynomial.paraJacobiPoly_eq_jacobiPoly_of_lt ℝ 2 2 3
      (by decide) (by decide) (by decide) (-(1 / 8))]
    norm_num [Nat.factorial]
    rw [Polynomial.jacobiPoly_one]
    simp only [eval_add, eval_mul, eval_X, eval_C]
    norm_num
  have hj222 : Polynomial.jacobiPoly ℝ 2 2 2 = 7 * X ^ 2 - 1 := by
    have hc1 : Ring.choose (4 : ℝ) 2 = 6 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl, Ring.choose_natCast]
      norm_num [Nat.choose]
    have hc2 : Ring.choose (8 : ℝ) 2 = 28 := by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) from rfl, Ring.choose_natCast]
      norm_num [Nat.choose]
    rw [Polynomial.jacobiPoly_eq_sum_sub_one]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Ring.choose_zero_right]
    refine Polynomial.funext fun z ↦ ?_
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one]
    norm_num [Ring.choose_one_right]
    rw [hc1, hc2]
    ring
  have hg22_4 : tdptGround 2 2 (π / 4) = 1 := by
    rw [tdptGround_def, hcos4]; norm_num
  have hpr2 : tdptGround 2 2 (π / 4) *
      ((oneStepPolyQ 3 3 4 (-1 / 2) (0 : ℤ)).eval (Real.cos (2 * (π / 4))) /
        (Polynomial.paraJacobiPoly ℝ 3 3 4 (-1 / 2)).eval (Real.cos (2 * (π / 4)))) = -4 / 3 := by
    rw [hg22_4, hcos4, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, oneStepPolyQ_nat,
      Polynomial.paraJacobiShiftCoeff_def]
    norm_num
    rw [example_paraJacobi_p4, hp223_eval, Polynomial.jacobiPoly_one]
    simp only [eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_ofNat]
    norm_num
  have hexc2 : oneStepExcitedWave 3 3 4 0 (-1 / 2) (π / 4) = 8 / 3 := by
    have heq := oneStepExcitedWave_eq 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) hreg334_half 0 hpi4
    simp only [Nat.reduceSub, Nat.cast_ofNat, Nat.cast_zero] at heq
    linarith [heq, hpr2]
  have hpr3 : tdptGround 2 2 (π / 4) *
      ((oneStepPolyQ 3 3 4 (-1) (1 : ℤ)).eval (Real.cos (2 * (π / 4))) /
        (Polynomial.paraJacobiPoly ℝ 3 3 4 (-1)).eval (Real.cos (2 * (π / 4)))) = 4 := by
    rw [hg22_4, hcos4, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, oneStepPolyQ_nat,
      Polynomial.paraJacobiShiftCoeff_def]
    norm_num
    rw [example_paraJacobi_p4, hj222, Polynomial.jacobiPoly_one]
    simp only [eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_one, eval_ofNat]
    norm_num
  have hexc3 : oneStepExcitedWave 3 3 4 1 (-1) (π / 4) = -8 := by
    have heq := oneStepExcitedWave_eq 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) hreg334 1 hpi4
    simp only [Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one] at heq
    linarith [heq, hpr3]
  exact ⟨⟨hreg222, hpi4, hexc1, hpr1, by rw [hexc1, hpr1]; norm_num⟩,
    ⟨hreg334_half, hpi4, hexc2, hpr2, by rw [hexc2, hpr2]; norm_num⟩,
    ⟨hreg334, hpi4, hexc3, hpr3, by rw [hexc3, hpr3]; norm_num⟩⟩

/-- Repaired identity for Eq. (4.6) (Section IV)
including the `-2` prefactor, together with pointwise inequality from the printed prefactor-free
expression whenever `Q_k^{(n)}(cos 2x) ≠ 0`. -/
theorem erratum3a_oneStep_excited_repaired (N M n : ℕ) (hN2 : 2 ≤ N) (hM2 : 2 ≤ M)
    (hN : N ≤ n) (hM : M ≤ n) (hnm : n < N + M) {lam : ℝ}
    (hreg : oneStepRegCond N M n lam) (k : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    oneStepExcitedWave N M n k lam x =
      -2 * tdptGround ((N - 1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ) x *
        ((oneStepPolyQ N M n lam (k : ℤ)).eval (Real.cos (2 * x)) /
          (Polynomial.paraJacobiPoly ℝ N M n lam).eval (Real.cos (2 * x))) ∧
    ((oneStepPolyQ N M n lam (k : ℤ)).eval (Real.cos (2 * x)) ≠ 0 →
      oneStepExcitedWave N M n k lam x ≠
        tdptGround ((N - 1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ) x *
          ((oneStepPolyQ N M n lam (k : ℤ)).eval (Real.cos (2 * x)) /
            (Polynomial.paraJacobiPoly ℝ N M n lam).eval (Real.cos (2 * x)))) := by
  have heq := oneStepExcitedWave_eq N M n hN2 hM2 hN hM hnm hreg k hx
  refine ⟨heq, fun hQ hpr ↦ ?_⟩
  have hp_ne : (Polynomial.paraJacobiPoly ℝ N M n lam).eval (Real.cos (2 * x)) ≠ 0 :=
    (oneStep_paraJacobi_ne_zero_Icc_iff N M n (by omega) (by omega) hN hM hnm lam).mpr hreg
      (Real.cos (2 * x)) (Ioo_subset_Icc_self (cos_two_mul_mem_Ioo hx))
  have hg_ne := tdptGround_ne_zero ((N - 1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ) hx
  have hval_ne : tdptGround ((N - 1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ) x *
      ((oneStepPolyQ N M n lam (k : ℤ)).eval (Real.cos (2 * x)) /
        (Polynomial.paraJacobiPoly ℝ N M n lam).eval (Real.cos (2 * x))) ≠ 0 :=
    mul_ne_zero hg_ne (div_ne_zero hQ hp_ne)
  rw [heq, mul_assoc] at hpr
  exact hval_ne (by linarith)

/-- Repaired `m`-step gauge prefactors `(-2)^m` in Eqs. (6.37) & (6.39) and `(-2)^(-(m - 1))` in
Eq. (6.41) (Section VI.B). -/
theorem erratum3b_multiStep_prefactors (m N M : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N) (hmM : m ≤ M)
    {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    tdptNegOne N M x * (-2 * Real.sin (2 * x)) ^ m =
      (-2 : ℝ) ^ m * tdptNegOne (N - m) (M - m) x ∧
    (tdptNegOne N M x * (-2 * Real.sin (2 * x)) ^ (m - 1))⁻¹ =
      (-2 : ℝ) ^ (-(((m - 1 : ℕ) : ℤ))) *
        tdptGround ((N - m : ℕ) : ℝ) ((M - m : ℕ) : ℝ) x := by
  refine ⟨tdptNegOne_mul_deriv_cos2_pow N M m hmN hmM hx, ?_⟩
  have hstep := tdptNegOne_mul_deriv_cos2_pow N M (m - 1) (by omega) (by omega) hx
  have hinv := tdptNegOne_eq_inv_tdptGround (N - (m - 1)) (M - (m - 1))
    (by omega) (by omega) hx
  rw [show (N - (m - 1)) - 1 = N - m by omega,
    show (M - (m - 1)) - 1 = M - m by omega] at hinv
  rw [hstep, mul_inv, hinv, inv_inv, zpow_neg, zpow_natCast, inv_eq_one_div]

/-- Counterexample to Eqs. (6.39) & (6.41) (Section VI.B) on the
regular `m = 2`, `N = M = 3`, `(n₁, n₂) = (4, 3)`, `(λ₁, λ₂) = (-1, 1)` chain at `x = π / 4`:
`exampleEigenWave` equals `-40` on the excited state `k = 0` (carrying `(-2)^2 = 4`, vs `-10`
in printed Eq. (6.39)) and `1 / 54` on the added state `i = 0` (`ψ_{-5}^{(-5,-4)}`, carrying
`(-2)^(-1) = -1 / 2`, vs `-1 / 27` in printed Eq. (6.41)). -/
theorem erratum3b_twoStep_wave_counterexample :
    (π / 4 : ℝ) ∈ Ioo 0 (π / 2) ∧
    (∀ z ∈ Icc (-1 : ℝ) 1, (exampleOmegaPoly (-1) 1).eval z ≠ 0) ∧
    exampleEigenWave (-1) 1 (Sum.inl 0) (π / 4) = -40 ∧
    tdptGround 1 1 (π / 4) * ((exampleEOP (-1) 1 0).eval (Real.cos (2 * (π / 4))) /
      (exampleOmegaPoly (-1) 1).eval (Real.cos (2 * (π / 4)))) = -10 ∧
    exampleEigenWave (-1) 1 (Sum.inl 0) (π / 4) ≠
      tdptGround 1 1 (π / 4) * ((exampleEOP (-1) 1 0).eval (Real.cos (2 * (π / 4))) /
        (exampleOmegaPoly (-1) 1).eval (Real.cos (2 * (π / 4)))) ∧
    exampleEigenWave (-1) 1 (Sum.inr 0) (π / 4) = 1 / 54 ∧
    tdptGround 1 1 (π / 4) *
      ((Polynomial.paraJacobiPoly ℝ 3 3 3 1).eval (Real.cos (2 * (π / 4))) /
        (exampleOmegaPoly (-1) 1).eval (Real.cos (2 * (π / 4)))) = -1 / 27 ∧
    exampleEigenWave (-1) 1 (Sum.inr 0) (π / 4) ≠
      tdptGround 1 1 (π / 4) *
        ((Polynomial.paraJacobiPoly ℝ 3 3 3 1).eval (Real.cos (2 * (π / 4))) /
          (exampleOmegaPoly (-1) 1).eval (Real.cos (2 * (π / 4)))) := by
  have hx : (π / 4 : ℝ) ∈ Ioo 0 (π / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hΩ_ne : ∀ z ∈ Icc (-1 : ℝ) 1, (exampleOmegaPoly (-1) 1).eval z ≠ 0 :=
    fun z hz ↦ (exampleOmega_witness_neg hz).ne
  have hcos : Real.cos (2 * (π / 4 : ℝ)) = 0 := by
    rw [show 2 * (π / 4 : ℝ) = π / 2 by ring, Real.cos_pi_div_two]
  have hsin : Real.sin (2 * (π / 4 : ℝ)) = 1 := by
    rw [show 2 * (π / 4 : ℝ) = π / 2 by ring, Real.sin_pi_div_two]
  have hg : tdptGround 1 1 (π / 4) = 1 := by
    rw [tdptGround_def, hcos]; norm_num
  have hneg : tdptNegOne 3 3 (π / 4) = 1 := by
    rw [tdptNegOne_def, tdptGround_def, hcos]; norm_num
  have hΩ : (exampleOmegaPoly (-1) 1).eval 0 = -9 := by
    rw [exampleOmegaPoly_def]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_neg, eval_X, eval_C, eval_ofNat]
    norm_num
  have hp3 : (Polynomial.paraJacobiPoly ℝ 3 3 3 1).eval 0 = 1 / 3 := by
    rw [example_paraJacobi_p3]
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
    norm_num
  have hQ0 : (exampleEOP (-1) 1 0).eval 0 = 90 := by
    rw [exampleEOP_def]
    dsimp only
    rw [derivative_exampleOmegaPoly, example_paraJacobi_p4, example_paraJacobi_p3, jacobiPoly_1_1_2,
      Polynomial.jacobiPoly_one, Polynomial.jacobiPoly_zero]
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_X,
      derivative_pow, derivative_ofNat, zero_mul, add_zero, sub_zero, mul_one, Nat.cast_ofNat]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_neg, eval_X, eval_C, eval_one,
      eval_zero, eval_ofNat]
    rw [exampleOmegaPoly_def, exampleAPoly_def]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_neg, eval_X, eval_C, eval_ofNat]
    norm_num
  have hW_seeds : ODE.analyticWronskian
      ![tdptParaJacobiWave 3 3 4 (-1), tdptParaJacobiWave 3 3 3 1] (π / 4) = 18 := by
    let F : Fin 2 → ℝ → ℝ :=
      ![fun z ↦ (Polynomial.paraJacobiPoly ℝ 3 3 4 (-1)).eval z,
        fun z ↦ (Polynomial.paraJacobiPoly ℝ 3 3 3 1).eval z]
    have hfn : ![tdptParaJacobiWave 3 3 4 (-1), tdptParaJacobiWave 3 3 3 1] =
        fun j t ↦ tdptNegOne 3 3 t * F j (Real.cos (2 * t)) := by
      ext j t; fin_cases j <;> rfl
    have hF_vec : F = fun j t ↦
        (![Polynomial.paraJacobiPoly ℝ 3 3 4 (-1),
           Polynomial.paraJacobiPoly ℝ 3 3 3 1] j).eval t := by
      ext j t; fin_cases j <;> rfl
    rw [hfn, analyticWronskian_tdptNegOne_mul_comp_cos2 3 3 F hx
      (fun j ↦ by fin_cases j <;> exact (contDiffAt_poly_eval _ _).of_le le_top),
      hF_vec, ← eval_polyWronskian, exampleOmegaPoly_eq_polyWronskian, hcos, hΩ, hsin, hneg]
    norm_num
  have hW3 : ODE.analyticWronskian
      (Fin.snoc (α := fun _ ↦ ℝ → ℝ)
        ![tdptParaJacobiWave 3 3 4 (-1), tdptParaJacobiWave 3 3 3 1]
        (tdptWave 3 3 0)) (π / 4) = -720 := by
    let G : Fin 3 → ℝ → ℝ :=
      ![fun z ↦ (Polynomial.paraJacobiPoly ℝ 3 3 4 (-1)).eval z,
        fun z ↦ (Polynomial.paraJacobiPoly ℝ 3 3 3 1).eval z,
        fun z ↦ ((1 - X : ℝ[X]) ^ 3 * (1 + X : ℝ[X]) ^ 3 *
          Polynomial.jacobiPoly ℝ 3 3 0).eval z]
    have hsn : ∀ j : Fin 3, Fin.snoc (α := fun _ ↦ ℝ → ℝ)
        ![tdptParaJacobiWave 3 3 4 (-1), tdptParaJacobiWave 3 3 3 1]
        (tdptWave 3 3 0) j =ᶠ[𝓝 (π / 4)] fun t ↦ tdptNegOne 3 3 t * G j (Real.cos (2 * t)) := by
      intro j
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      fin_cases j
      · rfl
      · rfl
      · change tdptWave 3 3 0 t = tdptNegOne 3 3 t *
          ((1 - X : ℝ[X]) ^ 3 * (1 + X : ℝ[X]) ^ 3 * Polynomial.jacobiPoly ℝ 3 3 0).eval
            (Real.cos (2 * t))
        rw [tdptWave_def]
        simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_one, eval_X]
        have hgp := tdptNegOne_mul_pow_eq_tdptGround 3 3 ht
        simp only [Nat.cast_ofNat] at hgp
        rw [← mul_assoc (tdptNegOne 3 3 t), ← mul_assoc (tdptNegOne 3 3 t), hgp]
    have hG_vec : G = fun j t ↦
        (![Polynomial.paraJacobiPoly ℝ 3 3 4 (-1),
           Polynomial.paraJacobiPoly ℝ 3 3 3 1,
           (1 - X : ℝ[X]) ^ 3 * (1 + X : ℝ[X]) ^ 3 *
             Polynomial.jacobiPoly ℝ 3 3 0] j).eval t := by
      ext j t; fin_cases j <;> rfl
    rw [ODE.analyticWronskian_congr hsn,
      analyticWronskian_tdptNegOne_mul_comp_cos2 3 3 G hx
        (fun j ↦ by fin_cases j <;> exact (contDiffAt_poly_eval _ _).of_le le_top),
      hG_vec, ← eval_polyWronskian, polyWronskian_seed_jacobi_eq, hcos]
    simp only [eval_mul, eval_sub, eval_add, eval_one, eval_X]
    rw [hQ0, hsin, hneg]
    norm_num
  have hinl : exampleEigenWave (-1) 1 (Sum.inl 0) (π / 4) = -40 := by
    rw [exampleEigenWave_def]; dsimp only
    rw [ODE.crumTransform_def, hW3, hW_seeds]; norm_num
  have hpr_inl : tdptGround 1 1 (π / 4) *
      ((exampleEOP (-1) 1 0).eval (Real.cos (2 * (π / 4))) /
        (exampleOmegaPoly (-1) 1).eval (Real.cos (2 * (π / 4)))) = -10 := by
    rw [hg, hcos, hQ0, hΩ]; norm_num
  have hinr : exampleEigenWave (-1) 1 (Sum.inr 0) (π / 4) = 1 / 54 := by
    rw [exampleEigenWave_def]; dsimp only
    rw [hW_seeds, tdptParaJacobiWave_def, hneg, hcos, hp3]; norm_num
  have hpr_inr : tdptGround 1 1 (π / 4) *
      ((Polynomial.paraJacobiPoly ℝ 3 3 3 1).eval (Real.cos (2 * (π / 4))) /
        (exampleOmegaPoly (-1) 1).eval (Real.cos (2 * (π / 4)))) = -1 / 27 := by
    rw [hg, hcos, hp3, hΩ]; norm_num
  exact ⟨hx, hΩ_ne, hinl, hpr_inl, by rw [hinl, hpr_inl]; norm_num,
    hinr, hpr_inr, by rw [hinr, hpr_inr]; norm_num⟩

/-- Counterexamples to the open-interval nodelessness claim in Section IV (Eq. (4.1)),
covering both `(N, M, n, λ) = (1, 1, 1, 0)` and the
confining parameter choice `(N, M, n, λ) = (2, 2, 2, 0)` (`2 ≤ N, M`): in both cases
`ψ_{-n-1}(x; N, M; 0)` has no zeros on `(0, π / 2)` (with `p_2^{(-2,-2)}(z; 0) = (z + 1)^2 > 0` on
`(-1, 1)`), whereas `oneStepRegCond N M n 0` fails because `p_n^{(-N,-M)}(-1; 0) = 0`. -/
theorem erratum3c_open_vs_closed_nodelessness :
    (1 ≤ 1 ∧ max 1 1 ≤ 1 ∧ 1 < 1 + 1 ∧
      (∀ x ∈ Ioo 0 (π / 2), tdptParaJacobiWave 1 1 1 0 x ≠ 0) ∧
      ¬ oneStepRegCond 1 1 1 0 ∧
      (Polynomial.paraJacobiPoly ℝ 1 1 1 0).eval (-1) = 0) ∧
    (2 ≤ 2 ∧ max 2 2 ≤ 2 ∧ 2 < 2 + 2 ∧
      Polynomial.paraJacobiPoly ℝ 2 2 2 0 = (X + 1) ^ 2 ∧
      (∀ z ∈ Ioo (-1 : ℝ) 1, 0 < (Polynomial.paraJacobiPoly ℝ 2 2 2 0).eval z) ∧
      (∀ x ∈ Ioo 0 (π / 2), tdptParaJacobiWave 2 2 2 0 x ≠ 0) ∧
      ¬ oneStepRegCond 2 2 2 0 ∧
      (Polynomial.paraJacobiPoly ℝ 2 2 2 0).eval (-1) = 0) := by
  have hev1 : (Polynomial.paraJacobiPoly ℝ 1 1 1 0).eval (-1) = 0 := by
    rw [Polynomial.eval_neg_one_paraJacobiPoly ℝ 1 1 1 le_rfl le_rfl le_rfl (by decide) 0]
    simp
  have hp2220 : Polynomial.paraJacobiPoly ℝ 2 2 2 0 = (X + 1) ^ 2 := by
    rw [Polynomial.paraJacobiPoly_eq_jacobiPoly_of_lt ℝ 2 2 2
      (by decide) (by decide) (by decide) 0]
    norm_num [Nat.factorial]
  have hp2_pos : ∀ z ∈ Ioo (-1 : ℝ) 1, 0 < (Polynomial.paraJacobiPoly ℝ 2 2 2 0).eval z := by
    intro z hz
    rw [hp2220]
    simp only [eval_pow, eval_add, eval_X, eval_one]
    have hz1 : 0 < z + 1 := by linarith [hz.1]
    positivity
  have hw2_nz : ∀ x ∈ Ioo 0 (π / 2), tdptParaJacobiWave 2 2 2 0 x ≠ 0 := by
    intro x hx
    rw [tdptParaJacobiWave_def]
    exact mul_ne_zero (tdptNegOne_ne_zero 2 2 hx)
      (hp2_pos (Real.cos (2 * x)) (cos_two_mul_mem_Ioo hx)).ne'
  have hnot_reg2 : ¬ oneStepRegCond 2 2 2 0 := fun h ↦ oneStepRegCond_ne_zero h rfl
  have hev2 : (Polynomial.paraJacobiPoly ℝ 2 2 2 0).eval (-1) = 0 := by
    rw [hp2220]
    simp
  exact ⟨⟨le_rfl, le_rfl, by decide, oneStep_seed_ne_zero_Ioo_counterexample.1,
      oneStep_seed_ne_zero_Ioo_counterexample.2, hev1⟩,
    ⟨le_rfl, le_rfl, by decide, hp2220, hp2_pos, hw2_nz, hnot_reg2, hev2⟩⟩

/-- Repaired nodelessness characterizations for Section IV (Eq. (4.1)):
`oneStepRegCond N M n lam` is equivalent to nodelessness of `p_n^{(-N,-M)}(·; lam)` on
the closed interval `[-1, 1]`, whereas nodelessness of `ψ_{-n-1}(·; N, M; lam)` on `(0, π / 2)` is
equivalent to `0 ≤ p_n^{(-N,-M)}(-1; lam) * p_n^{(-N,-M)}(1; lam)` and coincides with Eq. (4.1)
away from the boundary-root values `lam = 0` and `g_n^{(N,M)}(lam) = 0`. -/
theorem erratum3c_open_vs_closed_nodelessness_repaired (N M n : ℕ) (hN1 : 1 ≤ N) (hM1 : 1 ≤ M)
    (hN : N ≤ n) (hM : M ≤ n) (hnm : n < N + M) (lam : ℝ) :
    ((∀ z ∈ Icc (-1 : ℝ) 1, (Polynomial.paraJacobiPoly ℝ N M n lam).eval z ≠ 0) ↔
      oneStepRegCond N M n lam) ∧
    ((∀ x ∈ Ioo 0 (π / 2), tdptParaJacobiWave N M n lam x ≠ 0) ↔
      0 ≤ (Polynomial.paraJacobiPoly ℝ N M n lam).eval (-1) *
        (Polynomial.paraJacobiPoly ℝ N M n lam).eval 1) ∧
    (lam ≠ 0 → Polynomial.paraJacobiReflectMap ℝ N M n lam ≠ 0 →
      ((∀ x ∈ Ioo 0 (π / 2), tdptParaJacobiWave N M n lam x ≠ 0) ↔
        oneStepRegCond N M n lam)) :=
  ⟨oneStep_paraJacobi_ne_zero_Icc_iff N M n hN1 hM1 hN hM hnm lam,
    oneStep_seed_ne_zero_Ioo_iff_endpoint_mul_nonneg N M n hN1 hM1 hN hM hnm lam,
    fun h0 hrefl ↦ oneStep_seed_ne_zero_Ioo_iff N M n hN1 hM1 hN hM hnm h0 hrefl⟩

end Papers.arxiv_2410_05003
