module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julianne Chung, Scot M. Miller, Malena
   Sabate Landman, Arvind K. Saibaba, "Efficient hyperparameter estimation in Bayesian inverse
   problems using sample average approximation", arXiv:2412.02773,
   https://arxiv.org/abs/2412.02773v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Probability.Concentration.HansonWright.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2412_02773.Lanczos
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Probability.Independence.Integration
import Mathlib.RingTheory.Polynomial.Chebyshev
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Chebyshev Logarithm Approximation, Lanczos Quadrature Error, and Sample-Complexity Counterexample

Formalization of the Section 3.2 error analysis for preconditioned stochastic Lanczos quadrature
of `log det(Ψ)` in Chung–Miller–Sabaté Landman–Saibaba (`arXiv:2412.02773`):

1. **Uniform Chebyshev polynomial approximation of `Real.log` on `[a, b]`**: elementary real-and-
   complex generating-function proof that for `0 < a ≤ b`, `κ = b / a`, and `0 < k`, there exists
   a polynomial `p : ℝ[X]` of degree at most `2k - 1` achieving uniform error at most
   `((√κ + 1) / (2k)) * ((√κ - 1) / (√κ + 1))^(2k)` on `[a, b]`.
2. **Deterministic Lanczos `log` quadrature error and iteration sufficiency**: quadratic-form
   error bound `|wᵀ log(M) w - lanczosQuad M w k log| ≤ ‖w‖₂² ((√κ + 1) / k) q^(2k)` using
   `Matrix.l2CondNumber` (`κ = M.l2CondNumber`), and proof that choosing
   `k ≥ lanczosIterBound (card m) M.l2CondNumber ε` guarantees `0 < k` and deterministic
   quadrature error at most `ε / 2` whenever `‖w‖₂² ≤ card m`.
3. **Genuine-carrier counterexample to literal `‖L‖₂²` in Proposition 1**: block-diagonal SPD
   matrix `blockPsi N a = I_N ⊗ [[cosh a, sinh a], [sinh a, cosh a]]` with `det = 1`, exact
   2-step Lanczos breakdown (`lanczosQuad = wᵀ log(Ψ) w` for all `k ≥ 2`), and spectral norm
   `‖L‖₂ = |a|`, refuting both the matrix-logarithm form and the Lanczos quadrature form of
   Proposition 1 when `‖L‖_F²` is misprinted as `‖L‖₂²`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2412_02773

open MeasureTheory Polynomial ProbabilityTheory
open scoped InnerProductSpace Kronecker Matrix

/-! ### 1. Uniform Chebyshev Polynomial Approximation of `Real.log` on `[a, b]` -/

section ChebyshevLogApprox

private lemma quad_kernel_pos {r : ℝ} (hr0 : 0 ≤ r) {q : ℝ} (hrq : r ≤ q) (hq1 : q < 1)
    (θ : ℝ) :
    (1 - q) ^ 2 ≤ 1 + 2 * r * Real.cos θ + r ^ 2 ∧ 0 < 1 + 2 * r * Real.cos θ + r ^ 2 := by
  have hcos : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have h1 : (1 - r) ^ 2 ≤ 1 + 2 * r * Real.cos θ + r ^ 2 := by nlinarith
  have h2 : (1 - q) ^ 2 ≤ (1 - r) ^ 2 := by nlinarith
  have hpos : 0 < (1 - q) ^ 2 := sq_pos_of_pos (by linarith)
  exact ⟨h2.trans h1, hpos.trans_le (h2.trans h1)⟩

private lemma complex_kernel_re_eq (r θ : ℝ)
    (hg : 1 + 2 * r * Real.cos θ + r ^ 2 ≠ 0) :
    let e : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    let w : ℂ := (r : ℂ) * e
    1 + w ≠ 0 ∧
      2 * (e / (1 + w)).re = (2 * Real.cos θ + 2 * r) / (1 + 2 * r * Real.cos θ + r ^ 2) := by
  intro e w
  have he : e = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I :=
    Complex.exp_ofReal_mul_I θ
  set wBar : ℂ := (r : ℂ) * ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I)
  have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hprod : (1 + w) * (1 + wBar) = ((1 + 2 * r * Real.cos θ + r ^ 2 : ℝ) : ℂ) := by
    dsimp only [w, wBar]; rw [he]
    calc (1 + (r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) *
            (1 + (r : ℂ) * (Real.cos θ - Real.sin θ * Complex.I))
        = 1 + 2 * (r : ℂ) * Real.cos θ +
            (r : ℂ) ^ 2 * ((Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2 * Complex.I ^ 2) := by ring
      _ = 1 + 2 * (r : ℂ) * Real.cos θ +
            (r : ℂ) ^ 2 * ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) := by
            rw [Complex.I_sq]; ring
      _ = ((1 + 2 * r * Real.cos θ + r ^ 2 : ℝ) : ℂ) := by rw [hcs]; push_cast; ring
  have hgC : ((1 + 2 * r * Real.cos θ + r ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg
  have hw_ne : 1 + w ≠ 0 := left_ne_zero_of_mul (hprod.trans_ne hgC)
  have hwBar_ne : 1 + wBar ≠ 0 := right_ne_zero_of_mul (hprod.trans_ne hgC)
  have hnum : e * (1 + wBar) =
      ((Real.cos θ + r : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
    dsimp only [wBar]; rw [he]
    calc ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) *
            (1 + (r : ℂ) * ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I))
        = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I +
            (r : ℂ) * ((Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2 * Complex.I ^ 2) := by ring
      _ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I +
            (r : ℂ) * ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) := by
            rw [Complex.I_sq]; ring
      _ = ((Real.cos θ + r : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
            rw [hcs]; push_cast; ring
  refine ⟨hw_ne, ?_⟩
  rw [(mul_div_mul_right e (1 + w) hwBar_ne).symm, hnum, hprod, Complex.div_ofReal_re]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  ring

private lemma geom_sum_one_add {w : ℂ} (hw : 1 + w ≠ 0) (N : ℕ) (e : ℂ) :
    e / (1 + w) - ∑ j ∈ Finset.range N, e * (-w) ^ j = (e * (-w) ^ N) / (1 + w) := by
  have hgeom : (∑ j ∈ Finset.range N, (-w) ^ j) * (1 + w) = 1 - (-w) ^ N := by
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
  apply mul_right_cancel₀ hw
  rw [sub_mul, div_mul_cancel₀ _ hw, div_mul_cancel₀ _ hw]
  calc e - (∑ j ∈ Finset.range N, e * (-w) ^ j) * (1 + w)
      = e - e * ((∑ j ∈ Finset.range N, (-w) ^ j) * (1 + w)) := by
          rw [← Finset.mul_sum, mul_assoc]
    _ = e * (-w) ^ N := by rw [hgeom]; ring

private lemma deriv_log_kernel_approx {q : ℝ} (hq1 : q < 1) (θ : ℝ) (N : ℕ)
    {r : ℝ} (hr0 : 0 ≤ r) (hrq : r ≤ q) :
    |(2 * Real.cos θ + 2 * r) / (1 + 2 * r * Real.cos θ + r ^ 2) -
        ∑ j ∈ Finset.range N, 2 * (-1 : ℝ) ^ j * r ^ j * Real.cos (((j + 1 : ℕ) : ℝ) * θ)| ≤
      2 * r ^ N / (1 - q) := by
  have hgpos : 0 < 1 + 2 * r * Real.cos θ + r ^ 2 := (quad_kernel_pos hr0 hrq hq1 θ).2
  obtain ⟨hw_ne, hre_eq⟩ := complex_kernel_re_eq r θ hgpos.ne'
  set e : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  set w : ℂ := (r : ℂ) * e
  have hsum_re : 2 * (∑ j ∈ Finset.range N, e * (-w) ^ j).re =
      ∑ j ∈ Finset.range N, 2 * (-1 : ℝ) ^ j * r ^ j * Real.cos (((j + 1 : ℕ) : ℝ) * θ) := by
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm : e * (-w) ^ j = (((-1 : ℝ) ^ j * r ^ j : ℝ) : ℂ) * e ^ (j + 1) := by
      dsimp only [w]; rw [neg_eq_neg_one_mul, mul_pow, mul_pow, pow_succ]; push_cast; ring
    have he_pow : e ^ (j + 1) = Complex.exp (((((j + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [e]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hterm, he_pow, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]; ring
  rw [← hre_eq, ← hsum_re, ← mul_sub, ← Complex.sub_re, geom_sum_one_add hw_ne N e,
    abs_mul, abs_of_pos two_pos]
  have he_norm : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hw_norm : ‖w‖ = r := by
    dsimp only [w]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, he_norm, mul_one]
  have h1w_ge : 1 - q ≤ ‖1 + w‖ := by
    have htri : ‖(1 : ℂ)‖ ≤ ‖1 + w‖ + ‖w‖ := by simpa using norm_add_le (1 + w) (-w)
    rw [norm_one, hw_norm] at htri; linarith
  have hrem_norm : ‖(e * (-w) ^ N) / (1 + w)‖ ≤ r ^ N / (1 - q) := by
    rw [norm_div, norm_mul, norm_pow, norm_neg, he_norm, one_mul, hw_norm]
    exact div_le_div_of_nonneg_left (pow_nonneg hr0 N) (by linarith) h1w_ge
  have hre_le : |((e * (-w) ^ N) / (1 + w)).re| ≤ r ^ N / (1 - q) :=
    (Complex.abs_re_le_norm _).trans hrem_norm
  rw [mul_div_assoc (2 : ℝ) (r ^ N) (1 - q)]
  exact mul_le_mul_of_nonneg_left hre_le two_pos.le

private lemma monotoneOn_Icc_of_hasDerivAt_nonneg {a b : ℝ} {f f' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hnonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f' x) :
    MonotoneOn f (Set.Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc a b)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ hnonneg x (interior_subset hx))

private lemma log_kernel_chebyshev_bound {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (θ : ℝ) (N : ℕ) :
    |Real.log (1 + 2 * q * Real.cos θ + q ^ 2) -
        ∑ j ∈ Finset.range N,
          (2 * (-1 : ℝ) ^ j * (q ^ (j + 1) / (j + 1 : ℝ))) *
            Real.cos (((j + 1 : ℕ) : ℝ) * θ)| ≤
      (2 / (1 - q)) * (q ^ (N + 1) / (N + 1 : ℝ)) := by
  let D : ℝ → ℝ := fun r ↦ Real.log (1 + 2 * r * Real.cos θ + r ^ 2) -
    ∑ j ∈ Finset.range N,
      (2 * (-1 : ℝ) ^ j * (r ^ (j + 1) / (j + 1 : ℝ))) * Real.cos (((j + 1 : ℕ) : ℝ) * θ)
  let D' : ℝ → ℝ := fun r ↦ (2 * Real.cos θ + 2 * r) / (1 + 2 * r * Real.cos θ + r ^ 2) -
    ∑ j ∈ Finset.range N, 2 * (-1 : ℝ) ^ j * r ^ j * Real.cos (((j + 1 : ℕ) : ℝ) * θ)
  let B : ℝ → ℝ := fun r ↦ (2 / (1 - q)) * (r ^ (N + 1) / (N + 1 : ℝ))
  let B' : ℝ → ℝ := fun r ↦ 2 * r ^ N / (1 - q)
  have hD_deriv : ∀ r ∈ Set.Icc 0 q, HasDerivAt D (D' r) r := by
    intro r hr
    have hgpos : 0 < 1 + 2 * r * Real.cos θ + r ^ 2 := (quad_kernel_pos hr.1 hr.2 hq1 θ).2
    have hquad : HasDerivAt (fun t ↦ 1 + 2 * t * Real.cos θ + t ^ 2)
        (2 * Real.cos θ + 2 * r) r := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + 2 * Real.cos θ * t) (2 * Real.cos θ) r := by
        simpa [mul_one] using ((hasDerivAt_id r).const_mul (2 * Real.cos θ)).const_add 1
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
      exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by ring)).add h2
    have hsum : HasDerivAt
        (fun t ↦ ∑ j ∈ Finset.range N,
          (2 * (-1 : ℝ) ^ j * (t ^ (j + 1) / (j + 1 : ℝ))) * Real.cos (((j + 1 : ℕ) : ℝ) * θ))
        (∑ j ∈ Finset.range N,
          2 * (-1 : ℝ) ^ j * r ^ j * Real.cos (((j + 1 : ℕ) : ℝ) * θ)) r := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      have hdiv : HasDerivAt (fun t : ℝ ↦ t ^ (j + 1) / (j + 1 : ℝ)) (r ^ j) r :=
        (((hasDerivAt_pow (j + 1) r).div_const ((j + 1 : ℕ) : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ by push_cast; rfl)).congr_deriv
          (mul_div_cancel_left₀ (r ^ j) hj1)
      exact ((hdiv.const_mul (2 * (-1 : ℝ) ^ j)).mul_const
        (Real.cos (((j + 1 : ℕ) : ℝ) * θ))).congr_deriv (by ring)
    exact (hquad.log hgpos.ne').sub hsum
  have hB_deriv : ∀ r ∈ Set.Icc 0 q, HasDerivAt B (B' r) r := by
    intro r _
    have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    have hdiv : HasDerivAt (fun t : ℝ ↦ t ^ (N + 1) / (N + 1 : ℝ)) (r ^ N) r :=
      (((hasDerivAt_pow (N + 1) r).div_const ((N + 1 : ℕ) : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by push_cast; rfl)).congr_deriv
        (mul_div_cancel_left₀ (r ^ N) hN1)
    exact (hdiv.const_mul (2 / (1 - q))).congr_deriv (by dsimp only [B']; ring)
  have hD0 : D 0 = 0 := by
    dsimp only [D]
    rw [mul_zero, zero_mul, add_zero, zero_pow two_ne_zero, add_zero, Real.log_one, zero_sub,
      neg_eq_zero]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [zero_pow (Nat.succ_ne_zero j)]; ring
  have hB0 : B 0 = 0 := by dsimp only [B]; rw [zero_pow (Nat.succ_ne_zero N), zero_div, mul_zero]
  have hupper := monotoneOn_Icc_of_hasDerivAt_nonneg (f' := fun r ↦ B' r - D' r)
    (fun r hr ↦ (hB_deriv r hr).sub (hD_deriv r hr))
    (fun r hr ↦ by linarith [(abs_le.mp (deriv_log_kernel_approx hq1 θ N hr.1 hr.2)).2])
    ⟨le_rfl, hq0⟩ ⟨hq0, le_rfl⟩ hq0
  have hlower := monotoneOn_Icc_of_hasDerivAt_nonneg (f' := fun r ↦ B' r + D' r)
    (fun r hr ↦ (hB_deriv r hr).add (hD_deriv r hr))
    (fun r hr ↦ by linarith [(abs_le.mp (deriv_log_kernel_approx hq1 θ N hr.1 hr.2)).1])
    ⟨le_rfl, hq0⟩ ⟨hq0, le_rfl⟩ hq0
  change B 0 - D 0 ≤ B q - D q at hupper
  change B 0 + D 0 ≤ B q + D q at hlower
  rw [hB0, hD0] at hupper hlower
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Uniform Chebyshev polynomial approximation of `Real.log` on `[a, b]`**:
for `0 < a ≤ b`, condition ratio `κ = b / a`, and `0 < k`, there exists a real polynomial `p` of
degree at most `2k - 1` whose uniform error on `[a, b]` is bounded by
`((√κ + 1) / (2k)) * ((√κ - 1) / (√κ + 1)) ^ (2k)`. -/
theorem exists_poly_approx_log_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {k : ℕ} (hk : 0 < k) :
    ∃ p : ℝ[X], p.natDegree ≤ 2 * k - 1 ∧
      ∀ x ∈ Set.Icc a b,
        |Real.log x - p.eval x| ≤
          ((Real.sqrt (b / a) + 1) / (2 * (k : ℝ))) *
            ((Real.sqrt (b / a) - 1) / (Real.sqrt (b / a) + 1)) ^ (2 * k) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨Polynomial.C (Real.log a), by simp, fun x hx ↦ ?_⟩
    have hxa : x = a := le_antisymm hx.2 hx.1
    subst hxa
    rw [div_self ha.ne', Real.sqrt_one, sub_self, zero_div,
      zero_pow (by omega : 2 * k ≠ 0), mul_zero, eval_C, sub_self, abs_zero]
  · set κ : ℝ := b / a
    have hκ1 : 1 < κ := (one_lt_div ha).mpr hlt
    have hκ0 : 0 ≤ κ := by positivity
    set s : ℝ := Real.sqrt κ
    have hs1 : 1 < s := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_lt_sqrt zero_le_one hκ1
    have hs_pos : 0 < s + 1 := by linarith
    set q : ℝ := (s - 1) / (s + 1)
    have hq0 : 0 ≤ q := div_nonneg (by linarith) hs_pos.le
    have hq1 : q < 1 := (div_lt_one hs_pos).mpr (by linarith)
    have hone_sub_q : 1 - q = 2 / (s + 1) := by dsimp only [q]; field_simp [hs_pos.ne']; ring
    set N : ℕ := 2 * k - 1
    have hN1 : N + 1 = 2 * k := by omega
    let P_cheb : ℝ[X] := ∑ j ∈ Finset.range N,
      Polynomial.C (2 * (-1 : ℝ) ^ j * (q ^ (j + 1) / (j + 1 : ℝ))) *
        Polynomial.Chebyshev.T ℝ (j + 1 : ℕ)
    let L_aff : ℝ[X] := Polynomial.C (2 / (b - a)) * Polynomial.X -
      Polynomial.C ((b + a) / (b - a))
    let c₀ : ℝ := Real.log a + 2 * Real.log ((s + 1) / 2)
    let p : ℝ[X] := Polynomial.C c₀ + P_cheb.comp L_aff
    have hP_deg : P_cheb.natDegree ≤ N := by
      refine (Polynomial.natDegree_sum_le (Finset.range N) _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le N, fun j hj ↦ ?_⟩
      have hjN : j + 1 ≤ N := Finset.mem_range.mp hj
      calc (Polynomial.C (2 * (-1 : ℝ) ^ j * (q ^ (j + 1) / (j + 1 : ℝ))) *
              Polynomial.Chebyshev.T ℝ (j + 1 : ℕ)).natDegree
          ≤ (Polynomial.C (2 * (-1 : ℝ) ^ j * (q ^ (j + 1) / (j + 1 : ℝ)))).natDegree +
              (Polynomial.Chebyshev.T ℝ (j + 1 : ℕ)).natDegree := Polynomial.natDegree_mul_le
        _ = 0 + (j + 1) := by
            rw [Polynomial.natDegree_C, Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
        _ ≤ N := by omega
    have hL_deg : L_aff.natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      rw [Polynomial.natDegree_C, max_le_iff]
      exact ⟨Polynomial.natDegree_mul_le.trans (by simp), Nat.zero_le 1⟩
    have hp_deg : p.natDegree ≤ 2 * k - 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      rw [Polynomial.natDegree_C, zero_max]
      calc (P_cheb.comp L_aff).natDegree
          ≤ P_cheb.natDegree * L_aff.natDegree := Polynomial.natDegree_comp_le
        _ ≤ N * 1 := Nat.mul_le_mul hP_deg hL_deg
        _ = 2 * k - 1 := Nat.mul_one N
    refine ⟨p, hp_deg, fun x hx ↦ ?_⟩
    have hba : 0 < b - a := sub_pos.mpr hlt
    set z : ℝ := L_aff.eval x
    have hz_eq : z = (2 * x - (b + a)) / (b - a) := by
      dsimp only [z, L_aff]; simp only [eval_sub, eval_mul, eval_C, eval_X]; field_simp [hba.ne']
    have hz_Icc : z ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [hz_eq, Set.mem_Icc, le_div_iff₀ hba, div_le_iff₀ hba]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    set θ : ℝ := Real.arccos z
    have hcosθ : Real.cos θ = z := Real.cos_arccos hz_Icc.1 hz_Icc.2
    have hsq_s : s ^ 2 = κ := Real.sq_sqrt hκ0
    have hx_decomp : x = a * (((s + 1) / 2) ^ 2 * (1 + 2 * q * z + q ^ 2)) := by
      have hz_lin : ((s + 1) / 2) ^ 2 * (1 + 2 * q * z + q ^ 2) =
          ((κ - 1) / 2) * z + (κ + 1) / 2 := by
        dsimp only [q]
        have h1 : ((s + 1) / 2) ^ 2 *
            (1 + 2 * ((s - 1) / (s + 1)) * z + ((s - 1) / (s + 1)) ^ 2) =
            ((s ^ 2 - 1) / 2) * z + (s ^ 2 + 1) / 2 := by field_simp [hs_pos.ne']; ring
        rw [h1, hsq_s]
      rw [hz_lin, hz_eq]; dsimp only [κ]; field_simp [ha.ne', hba.ne']; ring
    have hker_pos : 0 < 1 + 2 * q * z + q ^ 2 := by
      rw [← hcosθ]; exact (quad_kernel_pos hq0 le_rfl hq1 θ).2
    have hlog_x : Real.log x = c₀ + Real.log (1 + 2 * q * Real.cos θ + q ^ 2) := by
      have hs2_pos : 0 < (s + 1) / 2 := by linarith
      rw [hx_decomp, hcosθ, Real.log_mul ha.ne' (mul_pos (sq_pos_of_pos hs2_pos) hker_pos).ne',
        Real.log_mul (sq_pos_of_pos hs2_pos).ne' hker_pos.ne', Real.log_pow]
      dsimp only [c₀]; ring
    have hp_eval : p.eval x = c₀ +
        ∑ j ∈ Finset.range N,
          (2 * (-1 : ℝ) ^ j * (q ^ (j + 1) / (j + 1 : ℝ))) *
            Real.cos (((j + 1 : ℕ) : ℝ) * θ) := by
      dsimp only [p, P_cheb]
      rw [eval_add, eval_C, eval_comp]
      rw [show (∑ j ∈ Finset.range N,
          Polynomial.C (2 * (-1 : ℝ) ^ j * (q ^ (j + 1) / (j + 1 : ℝ))) *
            Polynomial.Chebyshev.T ℝ (j + 1 : ℕ)).eval z =
          ∑ j ∈ Finset.range N,
            (Polynomial.C (2 * (-1 : ℝ) ^ j * (q ^ (j + 1) / (j + 1 : ℝ))) *
              Polynomial.Chebyshev.T ℝ (j + 1 : ℕ)).eval z from
        map_sum (Polynomial.evalRingHom z) _ _]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [eval_mul, eval_C]; congr 1
      change (Polynomial.Chebyshev.T ℝ ((j + 1 : ℕ) : ℤ)).eval z =
        Real.cos (((j + 1 : ℕ) : ℝ) * θ)
      rw [← hcosθ, Polynomial.Chebyshev.T_real_cos]; push_cast; rfl
    have hsub : Real.log x - p.eval x =
        Real.log (1 + 2 * q * Real.cos θ + q ^ 2) -
          ∑ j ∈ Finset.range N,
            (2 * (-1 : ℝ) ^ j * (q ^ (j + 1) / (j + 1 : ℝ))) *
              Real.cos (((j + 1 : ℕ) : ℝ) * θ) := by rw [hlog_x, hp_eval]; ring
    rw [hsub]
    refine (log_kernel_chebyshev_bound hq0 hq1 θ N).trans_eq ?_
    have hN1_real : (N : ℝ) + 1 = 2 * (k : ℝ) := by exact_mod_cast hN1
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    rw [hone_sub_q, hN1_real, hN1]
    field_simp [hs_pos.ne', hk_ne]

end ChebyshevLogApprox

/-! ### 2. Deterministic Lanczos `log` Quadrature Error and Iteration Sufficiency -/

section LanczosLogError

/-- **Deterministic Lanczos `log` quadrature error bound**:
for any nonempty symmetric positive-definite matrix `M`, vector `w`, and `0 < k`,
`|wᵀ log(M) w - lanczosQuad M w k log| ≤ ‖w‖₂² * ((√κ + 1) / k) * ((√κ - 1) / (√κ + 1))^(2k)`
with `κ = M.l2CondNumber`. -/
theorem abs_quadForm_log_sub_lanczosQuad_le {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {M : Matrix m m ℝ} (hM : M.PosDef) (w : m → ℝ) {k : ℕ} (hk : 0 < k) :
    |w ⬝ᵥ (cfc Real.log M *ᵥ w) - lanczosQuad M w k Real.log| ≤
      ‖WithLp.toLp 2 w‖ ^ 2 * ((Real.sqrt M.l2CondNumber + 1) / (k : ℝ)) *
        ((Real.sqrt M.l2CondNumber - 1) / (Real.sqrt M.l2CondNumber + 1)) ^ (2 * k) := by
  by_cases hw : w = 0
  · subst hw
    have hnorm0 : ‖WithLp.toLp 2 (0 : m → ℝ)‖ = 0 := by simp
    have hquad0 : lanczosQuad M 0 k Real.log = 0 := by
      rw [lanczosQuad_def]; split_ifs <;> simp
    rw [hquad0, Matrix.mulVec_zero, zero_dotProduct, sub_self, abs_zero, hnorm0,
      zero_pow two_ne_zero, zero_mul, zero_mul]
  · set a : ℝ := hM.isHermitian.minEigenvalue
    set b : ℝ := hM.isHermitian.maxEigenvalue
    have ha : 0 < a := hM.minEigenvalue_pos
    have hab : a ≤ b := hM.isHermitian.minEigenvalue_le_maxEigenvalue
    have hκ : b / a = M.l2CondNumber := by
      rw [Matrix.l2CondNumber_def]; exact hM.l2_opNorm_mul_l2_opNorm_inv.symm
    obtain ⟨p, hp_deg, hp_err⟩ := exists_poly_approx_log_Icc ha hab hk
    rw [hκ] at hp_err
    set E : ℝ := ((Real.sqrt M.l2CondNumber + 1) / (2 * (k : ℝ))) *
      ((Real.sqrt M.l2CondNumber - 1) / (Real.sqrt M.l2CondNumber + 1)) ^ (2 * k)
    have hs1 : 1 ≤ Real.sqrt M.l2CondNumber := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Matrix.one_le_l2CondNumber hM.isUnit)
    have hE : 0 ≤ E := mul_nonneg (div_nonneg (by linarith) (by positivity))
      (pow_nonneg (div_nonneg (by linarith) (by linarith)) _)
    refine (abs_quadForm_cfc_sub_lanczosQuad_le hM.isHermitian hw hk le_rfl le_rfl hE Real.log
      hp_deg hp_err).trans_eq ?_
    dsimp only [E]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    field_simp [hk_ne]

/-- Lanczos iteration threshold `(√(κ + 1) / 4) * log (4 * ε⁻¹ * m * (√κ + 1) * log (2κ))`
from Proposition 1. -/
noncomputable def lanczosIterBound (m : ℕ) (κ ε : ℝ) : ℝ :=
  (Real.sqrt (κ + 1) / 4) *
    Real.log (4 * ε⁻¹ * (m : ℝ) * (Real.sqrt κ + 1) * Real.log (2 * κ))

/-- Definitional expansion of `lanczosIterBound`. -/
theorem lanczosIterBound_def (m : ℕ) (κ ε : ℝ) :
    lanczosIterBound m κ ε =
      (Real.sqrt (κ + 1) / 4) *
        Real.log (4 * ε⁻¹ * (m : ℝ) * (Real.sqrt κ + 1) * Real.log (2 * κ)) := by rfl

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp_neg : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)]
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    rw [Real.exp_neg] at hexp_neg
    have h1 := (lt_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) (Real.exp_pos _)).mp hexp_neg
    norm_num at h1; exact h1
  exact (Real.lt_log_iff_exp_lt two_pos).mpr hexp_half

private lemma two_mul_le_log_one_add_div_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * t ≤ Real.log ((1 + t) / (1 - t)) := by
  let f : ℝ → ℝ := fun u ↦ Real.log (1 + u) - Real.log (1 - u) - 2 * u
  let f' : ℝ → ℝ := fun u ↦ (1 + u)⁻¹ + (1 - u)⁻¹ - 2
  have hmono : MonotoneOn f (Set.Icc 0 t) := by
    refine monotoneOn_Icc_of_hasDerivAt_nonneg (f' := f') (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · have hu1 : 0 < 1 + u := by linarith [hu.1]
      have hu2 : 0 < 1 - u := by linarith [hu.2]
      have hd1 : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 + u)⁻¹ u := by
        simpa using ((hasDerivAt_id u).const_add 1).log hu1.ne'
      have hd2 : HasDerivAt (fun x ↦ Real.log (1 - x)) (-(1 - u)⁻¹) u := by
        have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u :=
          ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
        simpa [neg_div, one_div] using hsub.log hu2.ne'
      have hd3 : HasDerivAt (fun x ↦ 2 * x) 2 u := by
        simpa using (hasDerivAt_id u).const_mul 2
      exact ((hd1.sub hd2).sub hd3).congr_deriv (by dsimp only [f']; ring)
    · dsimp only [f']
      have hu1 : 0 < 1 + u := by linarith [hu.1]
      have hu2 : 0 < 1 - u := by linarith [hu.2]
      have hsq : 0 ≤ 2 * u ^ 2 / ((1 + u) * (1 - u)) := by positivity
      have heq : (1 + u)⁻¹ + (1 - u)⁻¹ - 2 = 2 * u ^ 2 / ((1 + u) * (1 - u)) := by
        field_simp [hu1.ne', hu2.ne']; ring
      linarith
  have h0 := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  dsimp only [f] at h0
  rw [add_zero, sub_zero, Real.log_one, sub_self, mul_zero, sub_zero] at h0
  rw [Real.log_div (by linarith) (by linarith)]; linarith

/-- Strict positivity of `lanczosIterBound m κ ε` for `1 ≤ m`, `1 ≤ κ`, and `ε ∈ (0, 1)`. -/
theorem lanczosIterBound_pos {m : ℕ} (hm : 1 ≤ m) {κ ε : ℝ} (hκ : 1 ≤ κ)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < lanczosIterBound m κ ε := by
  rw [lanczosIterBound_def]
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hε_inv : 1 < ε⁻¹ := (one_lt_inv₀ hε0).mpr hε1
  have hs_ge : 2 ≤ Real.sqrt κ + 1 := by
    have : 1 ≤ Real.sqrt κ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hκ
    linarith
  have hlog2κ : 1 / 2 < Real.log (2 * κ) :=
    half_lt_log_two.trans_le (Real.log_le_log two_pos (by linarith))
  have harg : 1 < 4 * ε⁻¹ * (m : ℝ) * (Real.sqrt κ + 1) * Real.log (2 * κ) := by
    have h1 : 1 ≤ ε⁻¹ * (m : ℝ) := by nlinarith
    have h2 : 1 < (Real.sqrt κ + 1) * Real.log (2 * κ) := by nlinarith
    nlinarith
  exact mul_pos (div_pos (Real.sqrt_pos.mpr (by linarith)) (by norm_num)) (Real.log_pos harg)

/-- **Iteration sufficiency for `ε / 2` Lanczos `log` quadrature accuracy**:
for any nonempty symmetric positive-definite matrix `M`, `ε ∈ (0, 1)`, vector `w` with
`‖w‖₂² ≤ card m`, and `k : ℕ` satisfying `lanczosIterBound (card m) M.l2CondNumber ε ≤ k`,
both `0 < k` and `|wᵀ log(M) w - lanczosQuad M w k log| ≤ ε / 2` hold. -/
theorem abs_quadForm_log_sub_lanczosQuad_le_half_eps {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] {M : Matrix m m ℝ} (hM : M.PosDef) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {w : m → ℝ} (hw : ‖WithLp.toLp 2 w‖ ^ 2 ≤ (Fintype.card m : ℝ)) {k : ℕ}
    (hk : lanczosIterBound (Fintype.card m) M.l2CondNumber ε ≤ (k : ℝ)) :
    0 < k ∧ |w ⬝ᵥ (cfc Real.log M *ᵥ w) - lanczosQuad M w k Real.log| ≤ ε / 2 := by
  set κ : ℝ := M.l2CondNumber
  have hκ1 : 1 ≤ κ := Matrix.one_le_l2CondNumber hM.isUnit
  have hm_pos : 1 ≤ Fintype.card m := Fintype.card_pos
  have hk_real_pos : 0 < (k : ℝ) :=
    (lanczosIterBound_pos hm_pos hκ1 hε0 hε1).trans_le hk
  have hk_pos : 0 < k := Nat.cast_pos.mp hk_real_pos
  refine ⟨hk_pos, ?_⟩
  have herr : |w ⬝ᵥ (cfc Real.log M *ᵥ w) - lanczosQuad M w k Real.log| ≤
      ‖WithLp.toLp 2 w‖ ^ 2 * ((Real.sqrt κ + 1) / (k : ℝ)) *
        ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ (2 * k) :=
    abs_quadForm_log_sub_lanczosQuad_le hM w hk_pos
  rcases eq_or_lt_of_le hκ1 with hκ_eq | hκ_gt
  · rw [← hκ_eq, Real.sqrt_one, sub_self, zero_div,
      zero_pow (by omega : 2 * k ≠ 0), mul_zero] at herr
    exact herr.trans (by positivity)
  · set s : ℝ := Real.sqrt κ
    have hs1 : 1 < s := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_lt_sqrt zero_le_one hκ_gt
    have hs_pos : 0 < s := by linarith
    have hs1_pos : 0 < s + 1 := by linarith
    set q : ℝ := (s - 1) / (s + 1)
    have hq_pos : 0 < q := div_pos (by linarith) hs1_pos
    have hq_inv : q⁻¹ = (1 + s⁻¹) / (1 - s⁻¹) := by dsimp only [q]; field_simp [hs_pos.ne']
    have hs_inv_lt : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs1
    have hlog_qinv' : 2 / Real.sqrt (κ + 1) ≤ -Real.log q := by
      have h1 : 2 / Real.sqrt (κ + 1) ≤ 2 * s⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hs_pos (Real.sqrt_le_sqrt (by linarith)))
          two_pos.le
      have h2 : 2 * s⁻¹ ≤ Real.log (q⁻¹) := by
        rw [hq_inv]; exact two_mul_le_log_one_add_div_one_sub (inv_nonneg.mpr hs_pos.le) hs_inv_lt
      rw [Real.log_inv] at h2
      exact h1.trans h2
    set A_arg : ℝ := 4 * ε⁻¹ * (Fintype.card m : ℝ) * (s + 1) * Real.log (2 * κ)
    have hlog2κ : 1 / 2 < Real.log (2 * κ) :=
      half_lt_log_two.trans_le (Real.log_le_log two_pos (by linarith))
    have hm_real_pos : (0 : ℝ) < (Fintype.card m : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hA_pos : 0 < A_arg := by
      dsimp only [A_arg]; have : 0 < Real.log (2 * κ) := by linarith
      positivity
    have hsqrt_k1_pos : 0 < Real.sqrt (κ + 1) := Real.sqrt_pos.mpr (by linarith)
    have hlogA_le : Real.log A_arg ≤ (2 * (k : ℝ)) * (2 / Real.sqrt (κ + 1)) := by
      have hk' : (Real.sqrt (κ + 1) / 4) * Real.log A_arg ≤ (k : ℝ) := by
        simpa only [lanczosIterBound_def] using hk
      have hmul := mul_le_mul_of_nonneg_left hk' (div_nonneg (by norm_num : (0 : ℝ) ≤ 4)
        hsqrt_k1_pos.le)
      have hcancel : (4 / Real.sqrt (κ + 1)) * ((Real.sqrt (κ + 1) / 4) * Real.log A_arg) =
          Real.log A_arg := by field_simp [hsqrt_k1_pos.ne']
      rw [hcancel] at hmul
      exact hmul.trans_eq (by ring)
    have hpow_le : q ^ (2 * k) ≤ A_arg⁻¹ := by
      have hlog_pow : Real.log (q ^ (2 * k)) ≤ Real.log (A_arg⁻¹) := by
        rw [Real.log_pow, Real.log_inv]
        have hstep : Real.log A_arg ≤ (2 * (k : ℝ)) * (-Real.log q) :=
          hlogA_le.trans (mul_le_mul_of_nonneg_left hlog_qinv' (by positivity))
        push_cast; linarith
      exact (Real.log_le_log_iff (pow_pos hq_pos (2 * k)) (inv_pos.mpr hA_pos)).mp hlog_pow
    have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk_pos
    calc |w ⬝ᵥ (cfc Real.log M *ᵥ w) - lanczosQuad M w k Real.log|
        ≤ ‖WithLp.toLp 2 w‖ ^ 2 * ((s + 1) / (k : ℝ)) * q ^ (2 * k) := herr
      _ ≤ (Fintype.card m : ℝ) * ((s + 1) / (k : ℝ)) * A_arg⁻¹ :=
            mul_le_mul (mul_le_mul_of_nonneg_right hw (by positivity)) hpow_le
              (pow_nonneg hq_pos.le _) (by positivity)
      _ = ε / (4 * (k : ℝ) * Real.log (2 * κ)) := by
            dsimp only [A_arg]
            have hlog_ne : Real.log (2 * κ) ≠ 0 := by linarith
            field_simp [hε0.ne', hm_real_pos.ne', hs1_pos.ne', hk_real_pos.ne', hlog_ne]
      _ ≤ ε / 2 := div_le_div_of_nonneg_left hε0.le two_pos (by nlinarith)

end LanczosLogError

/-! ### 3. Genuine-Carrier Counterexample to Literal `‖L‖₂²` in Proposition 1 -/

section Proposition1Counterexample

/-- Symmetric `2 × 2` hyperbolic block `[[cosh a, sinh a], [sinh a, cosh a]]`, equal to the matrix
exponential of `[[0, a], [a, 0]]`. -/
noncomputable def twoByTwoExpBlock (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cosh a, Real.sinh a], ![Real.sinh a, Real.cosh a]]

/-- Definitional expansion of `twoByTwoExpBlock`. -/
theorem twoByTwoExpBlock_def (a : ℝ) :
    twoByTwoExpBlock a =
      Matrix.of ![![Real.cosh a, Real.sinh a], ![Real.sinh a, Real.cosh a]] := by rfl

/-- `twoByTwoExpBlock a` is symmetric (`IsHermitian`). -/
theorem isHermitian_twoByTwoExpBlock (a : ℝ) : (twoByTwoExpBlock a).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [twoByTwoExpBlock_def]

/-- `twoByTwoExpBlock a` has unit determinant `cosh² a - sinh² a = 1`. -/
theorem det_twoByTwoExpBlock (a : ℝ) : (twoByTwoExpBlock a).det = 1 := by
  rw [twoByTwoExpBlock_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  simpa only [sq] using Real.cosh_sq_sub_sinh_sq a

/-- `twoByTwoExpBlock a` is symmetric positive definite for every `a : ℝ`. -/
theorem posDef_twoByTwoExpBlock (a : ℝ) : (twoByTwoExpBlock a).PosDef := by
  rw [(isHermitian_twoByTwoExpBlock a).posDef_fin_two_iff_trace_pos_and_det_pos]
  refine ⟨?_, by rw [det_twoByTwoExpBlock]; exact zero_lt_one⟩
  rw [twoByTwoExpBlock_def, Matrix.trace_fin_two_of]
  linarith [Real.cosh_pos a]

/-- Cayley–Hamilton quadratic identity
`(twoByTwoExpBlock a)² = (2 cosh a) • twoByTwoExpBlock a - I₂`. -/
theorem sq_twoByTwoExpBlock (a : ℝ) :
    twoByTwoExpBlock a ^ 2 = (2 * Real.cosh a) • twoByTwoExpBlock a - 1 := by
  have hcs := Real.cosh_sq_sub_sinh_sq a
  rw [sq, twoByTwoExpBlock_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

/-- Block-diagonal Kronecker matrix `I_N ⊗ₖ twoByTwoExpBlock a` on `Fin N × Fin 2`. -/
noncomputable def blockPsi (N : ℕ) (a : ℝ) : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ :=
  (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ twoByTwoExpBlock a

/-- Definitional expansion of `blockPsi`. -/
theorem blockPsi_def (N : ℕ) (a : ℝ) :
    blockPsi N a = (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ twoByTwoExpBlock a := by rfl

/-- `blockPsi N a` is symmetric positive definite for all `N` and `a`. -/
theorem posDef_blockPsi (N : ℕ) (a : ℝ) : (blockPsi N a).PosDef := by
  rw [blockPsi_def]
  exact Matrix.PosDef.one.kronecker (posDef_twoByTwoExpBlock a)

/-- `blockPsi N a` has unit determinant `(blockPsi N a).det = 1`. -/
theorem det_blockPsi (N : ℕ) (a : ℝ) : (blockPsi N a).det = 1 := by
  rw [blockPsi_def, Matrix.det_kronecker, Matrix.det_one, det_twoByTwoExpBlock]; simp

private lemma kronecker_one_mulVec_single (N : ℕ) (K : Matrix (Fin 2) (Fin 2) ℝ)
    (j : Fin N) (c : Fin 2) (p : Fin N × Fin 2) :
    (((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ K) *ᵥ Pi.single (j, c) 1) p =
      if p.1 = j then K p.2 c else 0 := by
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases h : p.1 = j <;> simp [h]

private lemma blockPsi_eigenvectors (N : ℕ) (a : ℝ) (j : Fin N) :
    let uPlus : Fin N × Fin 2 → ℝ := Pi.single (j, 0) 1 + Pi.single (j, 1) 1
    let uMinus : Fin N × Fin 2 → ℝ := Pi.single (j, 0) 1 - Pi.single (j, 1) 1
    blockPsi N a *ᵥ uPlus = Real.exp a • uPlus ∧
      blockPsi N a *ᵥ uMinus = Real.exp (-a) • uMinus := by
  intro uPlus uMinus
  have hexp_pos : Real.cosh a + Real.sinh a = Real.exp a := Real.cosh_add_sinh a
  refine ⟨?_, ?_⟩
  · ext ⟨i, d⟩
    dsimp only [uPlus]
    rw [blockPsi_def, Matrix.mulVec_add, Pi.add_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      kronecker_one_mulVec_single, kronecker_one_mulVec_single]
    by_cases hij : i = j
    · subst hij
      rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl <;>
        simp [twoByTwoExpBlock_def, hexp_pos]
    · have h0 : (i, d) ≠ (j, 0) := fun h ↦ hij (Prod.mk.inj h).1
      have h1 : (i, d) ≠ (j, 1) := fun h ↦ hij (Prod.mk.inj h).1
      simp [hij, h0, h1]
  · ext ⟨i, d⟩
    dsimp only [uMinus]
    rw [blockPsi_def, Matrix.mulVec_sub, Pi.sub_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      kronecker_one_mulVec_single, kronecker_one_mulVec_single]
    by_cases hij : i = j
    · subst hij
      rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl <;>
        simp [twoByTwoExpBlock_def]
    · have h0 : (i, d) ≠ (j, 0) := fun h ↦ hij (Prod.mk.inj h).1
      have h1 : (i, d) ≠ (j, 1) := fun h ↦ hij (Prod.mk.inj h).1
      simp [hij, h0, h1]

/-- Matrix logarithm of `blockPsi N a`: `cfc Real.log (blockPsi N a) = I_N ⊗ₖ [[0, a], [a, 0]]`. -/
theorem cfc_log_blockPsi (N : ℕ) (a : ℝ) :
    cfc Real.log (blockPsi N a) =
      (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ Matrix.of ![![0, a], ![a, 0]] := by
  have hΨ : (blockPsi N a).IsHermitian := (posDef_blockPsi N a).isHermitian
  set B : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ :=
    (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ Matrix.of ![![0, a], ![a, 0]]
  refine Matrix.ext_of_mulVec_single fun ⟨j, c⟩ ↦ ?_
  obtain ⟨heigP, heigM⟩ := blockPsi_eigenvectors N a j
  let uP : EuclideanSpace ℝ (Fin N × Fin 2) :=
    WithLp.toLp 2 (Pi.single (j, 0) 1 + Pi.single (j, 1) 1)
  let uM : EuclideanSpace ℝ (Fin N × Fin 2) :=
    WithLp.toLp 2 (Pi.single (j, 0) 1 - Pi.single (j, 1) 1)
  have hlinP : (blockPsi N a).toEuclideanLin uP = Real.exp a • uP :=
    WithLp.ofLp_injective 2 heigP
  have hlinM : (blockPsi N a).toEuclideanLin uM = Real.exp (-a) • uM :=
    WithLp.ofLp_injective 2 heigM
  have hcfcP : cfc Real.log (blockPsi N a) *ᵥ uP.ofLp = a • uP.ofLp := by
    have h := hΨ.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.log hlinP
    change (cfc Real.log (blockPsi N a)).toEuclideanLin uP =
      Real.log (Real.exp a) • uP at h
    rw [Real.log_exp] at h
    exact congrArg WithLp.ofLp h
  have hcfcM : cfc Real.log (blockPsi N a) *ᵥ uM.ofLp = (-a) • uM.ofLp := by
    have h := hΨ.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.log hlinM
    change (cfc Real.log (blockPsi N a)).toEuclideanLin uM =
      Real.log (Real.exp (-a)) • uM at h
    rw [Real.log_exp] at h
    exact congrArg WithLp.ofLp h
  rcases Fin.exists_fin_two.mp ⟨c, rfl⟩ with rfl | rfl
  · have he0 : Pi.single (j, (0 : Fin 2)) (1 : ℝ) = (1 / 2 : ℝ) • (uP.ofLp + uM.ofLp) := by
      ext p; dsimp only [uP, uM]
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
    conv_lhs => rw [he0]
    rw [Matrix.mulVec_smul, Matrix.mulVec_add, hcfcP, hcfcM]
    ext ⟨i, d⟩
    rw [Pi.smul_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    dsimp only [B, uP, uM]
    rw [kronecker_one_mulVec_single, Pi.add_apply, Pi.sub_apply]
    by_cases hij : i = j
    · subst hij
      rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl
      · simp
      · simp; ring
    · have h0 : (i, d) ≠ (j, 0) := fun h ↦ hij (Prod.mk.inj h).1
      have h1 : (i, d) ≠ (j, 1) := fun h ↦ hij (Prod.mk.inj h).1
      simp [hij, h0, h1]
  · have he1 : Pi.single (j, (1 : Fin 2)) (1 : ℝ) = (1 / 2 : ℝ) • (uP.ofLp - uM.ofLp) := by
      ext p; dsimp only [uP, uM]
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
    conv_lhs => rw [he1]
    rw [Matrix.mulVec_smul, Matrix.mulVec_sub, hcfcP, hcfcM]
    ext ⟨i, d⟩
    rw [Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    dsimp only [B, uP, uM]
    rw [kronecker_one_mulVec_single, Pi.add_apply, Pi.sub_apply]
    by_cases hij : i = j
    · subst hij
      rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl
      · simp; ring
      · simp
    · have h0 : (i, d) ≠ (j, 0) := fun h ↦ hij (Prod.mk.inj h).1
      have h1 : (i, d) ≠ (j, 1) := fun h ↦ hij (Prod.mk.inj h).1
      simp [hij, h0, h1]

/-- All diagonal entries of `cfc Real.log (blockPsi N a)` vanish, so its off-diagonal part equals
itself. -/
theorem offDiagPart_cfc_log_blockPsi (N : ℕ) (a : ℝ) :
    (cfc Real.log (blockPsi N a)).offDiagPart = cfc Real.log (blockPsi N a) := by
  ext ⟨i₁, c₁⟩ ⟨i₂, c₂⟩
  rw [Matrix.offDiagPart_def, Matrix.of_apply]
  split_ifs with heq
  · cases heq; rw [cfc_log_blockPsi]; fin_cases c₁ <;> simp
  · rfl

/-- For `0 < N`, the spectral 2-norm of `(cfc Real.log (blockPsi N a)).offDiagPart` is `|a|`. -/
theorem l2_opNorm_offDiagPart_cfc_log_blockPsi {N : ℕ} (hN : 0 < N) (a : ℝ) :
    open scoped Matrix.Norms.L2Operator in
    ‖(cfc Real.log (blockPsi N a)).offDiagPart‖ = |a| := by
  open scoped Matrix.Norms.L2Operator in
  rw [offDiagPart_cfc_log_blockPsi]
  set B : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ := cfc Real.log (blockPsi N a)
  have hB_herm : B.IsHermitian := cfc_predicate Real.log (blockPsi N a)
  have hB_sq : Bᴴ * B = (a ^ 2) • (1 : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ) := by
    rw [hB_herm.eq]; dsimp only [B]
    rw [cfc_log_blockPsi, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have h0_sq : Matrix.of ![![0, a], ![a, 0]] * Matrix.of ![![0, a], ![a, 0]] =
        (a ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext c₁ c₂; fin_cases c₁ <;> fin_cases c₂ <;> simp [Matrix.mul_apply, Fin.sum_univ_two, sq]
    rw [h0_sq, Matrix.kronecker_smul, Matrix.one_kronecker_one]
  let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hnorm_sq : ‖B‖ ^ 2 = |a| ^ 2 := by
    calc ‖B‖ ^ 2 = ‖B‖ * ‖B‖ := sq ‖B‖
      _ = ‖Bᴴ * B‖ := CStarRing.norm_star_mul_self.symm
      _ = ‖(a ^ 2 : ℝ) • (1 : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ)‖ := by rw [hB_sq]
      _ = ‖a ^ 2‖ * ‖(1 : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ)‖ := norm_smul _ _
      _ = |a| ^ 2 := by rw [norm_one, mul_one, Real.norm_eq_abs, abs_pow]
  exact (sq_eq_sq₀ (norm_nonneg B) (abs_nonneg a)).mp hnorm_sq

/-- Quadratic polynomial identity `(blockPsi N a)² = (2 cosh a) • blockPsi N a - I`. -/
theorem sq_blockPsi (N : ℕ) (a : ℝ) :
    blockPsi N a ^ 2 = (2 * Real.cosh a) • blockPsi N a - 1 := by
  rw [sq, blockPsi_def, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← sq, sq_twoByTwoExpBlock]
  ext ⟨i₁, c₁⟩ ⟨i₂, c₂⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases hi : i₁ = i₂
  · subst hi; simp
  · simp [hi]

/-- Every nonzero starting vector `w` undergoes Lanczos breakdown on `blockPsi N a` at step `1`
or step `2` because the minimal polynomial of `blockPsi N a` has degree at most `2`. -/
theorem lanczosSubdiag_blockPsi_one_or_two_eq_zero {N : ℕ} (a : ℝ)
    {w : Fin N × Fin 2 → ℝ} (hw : w ≠ 0) :
    lanczosSubdiag (blockPsi N a) w 1 = 0 ∨ lanczosSubdiag (blockPsi N a) w 2 = 0 := by
  by_cases hδ1 : lanczosSubdiag (blockPsi N a) w 1 = 0
  · exact Or.inl hδ1
  · right
    set M := blockPsi N a
    have hM : M.IsHermitian := (posDef_blockPsi N a).isHermitian
    have hsym : M.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
    have hstop2 : lanczosStopStep M w 2 = 2 := by
      refine lanczosStopStep_eq_self_of_forall_ne_zero (by decide) fun j hj ↦ ?_
      have hj0 : j = 0 := by omega
      subst hj0; exact hδ1
    have horth0 := lanczosVec_norm_and_orth_of_lt hM hw (k := 2) (j := 0) (by rw [hstop2]; decide)
    have horth1 := lanczosVec_norm_and_orth_of_lt hM hw (k := 2) (j := 1) (by rw [hstop2]; decide)
    set v₀ := lanczosVec M w 0
    set v₁ := lanczosVec M w 1
    set γ₀ := lanczosDiag M w 0
    set γ₁ := lanczosDiag M w 1
    set δ₁ := lanczosSubdiag M w 1
    have hv₀_self : ⟪v₀, v₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, horth0.1, one_pow]
    have hv₁_self : ⟪v₁, v₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, horth1.1, one_pow]
    have hv₀₁ : ⟪v₀, v₁⟫_ℝ = 0 := horth1.2 0 zero_lt_one
    have hv₁₀ : ⟪v₁, v₀⟫_ℝ = 0 := by rw [real_inner_comm, hv₀₁]
    have hMv₀ : M.toEuclideanLin v₀ = γ₀ • v₀ + δ₁ • v₁ := by
      simpa only [↓reduceIte, zero_add] using lanczos_three_term_recurrence M w 0
    have hv₁_eq : v₁ = δ₁⁻¹ • (M.toEuclideanLin v₀ - γ₀ • v₀) := by
      dsimp only [v₁, v₀, γ₀, δ₁]
      rw [lanczosVec_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hδ1, lanczosResidual_apply]
      simp
    have hM2_v₀ : M.toEuclideanLin (M.toEuclideanLin v₀) =
        (2 * Real.cosh a) • M.toEuclideanLin v₀ - v₀ := by
      apply WithLp.ofLp_injective 2
      change M *ᵥ (M *ᵥ v₀.ofLp) = (2 * Real.cosh a) • (M *ᵥ v₀.ofLp) - v₀.ofLp
      rw [Matrix.mulVec_mulVec, ← sq, sq_blockPsi, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    set α : ℝ := δ₁⁻¹ * ((2 * Real.cosh a - γ₀) * γ₀ - 1)
    set β : ℝ := 2 * Real.cosh a - γ₀
    have hMv₁_span : M.toEuclideanLin v₁ = α • v₀ + β • v₁ := by
      rw [hv₁_eq, map_smul, map_sub, map_smul, hM2_v₀, hMv₀]
      ext p
      simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul, α, β]
      field_simp [hδ1]; ring
    have hβ_eq : γ₁ = β := by
      rw [show γ₁ = ⟪v₁, M.toEuclideanLin v₁⟫_ℝ from lanczosDiag_apply M w 1,
        hMv₁_span, inner_add_right, inner_smul_right, inner_smul_right, hv₁₀, hv₁_self]
      ring
    have hα_eq : α = δ₁ := by
      have h1 : ⟪v₀, M.toEuclideanLin v₁⟫_ℝ = α := by
        rw [hMv₁_span, inner_add_right, inner_smul_right, inner_smul_right, hv₀_self, hv₀₁]; ring
      have h2 : ⟪v₀, M.toEuclideanLin v₁⟫_ℝ = δ₁ := by
        rw [← hsym v₀ v₁, hMv₀, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          hv₀₁, hv₁_self]; ring
      exact h1.symm.trans h2
    have hr₁_zero : lanczosResidual M w 1 = 0 := by
      rw [lanczosResidual_apply]
      simp only [one_ne_zero, ↓reduceIte, Nat.sub_self]
      change M.toEuclideanLin v₁ - γ₁ • v₁ - δ₁ • v₀ = 0
      rw [hMv₁_span, hβ_eq, hα_eq]; abel
    rw [lanczosSubdiag_succ, hr₁_zero, norm_zero]

/-- **Exact 2-step Lanczos quadrature on `blockPsi N a`**:
for every vector `w` and every iteration count `k ≥ 2`,
`lanczosQuad (blockPsi N a) w k Real.log = w ⬝ᵥ (cfc Real.log (blockPsi N a) *ᵥ w)`. -/
theorem lanczosQuad_blockPsi_log_eq {N : ℕ} (a : ℝ) (w : Fin N × Fin 2 → ℝ)
    {k : ℕ} (hk : 2 ≤ k) :
    lanczosQuad (blockPsi N a) w k Real.log =
      w ⬝ᵥ (cfc Real.log (blockPsi N a) *ᵥ w) := by
  by_cases hw : w = 0
  · subst hw; rw [lanczosQuad_def]; split_ifs <;> simp
  · have hM : (blockPsi N a).IsHermitian := (posDef_blockPsi N a).isHermitian
    have hk_pos : 0 < k := by omega
    suffices hδ : lanczosSubdiag (blockPsi N a) w (lanczosStopStep (blockPsi N a) w k) = 0 from
      lanczosQuad_eq_quadForm_cfc_of_breakdown hM hw hk_pos hδ Real.log
    by_cases hlt : lanczosStopStep (blockPsi N a) w k < k
    · exact lanczosSubdiag_lanczosStopStep_eq_zero_of_lt hlt
    · have hs_eq : lanczosStopStep (blockPsi N a) w k = k :=
        le_antisymm (lanczosStopStep_le _ w k) (by omega)
      rcases lanczosSubdiag_blockPsi_one_or_two_eq_zero a hw with h1 | h2
      · exact (lanczosSubdiag_ne_zero_of_lt_lanczosStopStep (M := blockPsi N a) (w := w)
          (k := k) (t := 1) le_rfl (by omega) h1).elim
      · by_cases hk2 : k = 2
        · rwa [hs_eq, hk2]
        · exact (lanczosSubdiag_ne_zero_of_lt_lanczosStopStep (M := blockPsi N a) (w := w)
            (k := k) (t := 2) (by decide) (by omega) h2).elim

private lemma quadForm_cfc_log_blockPsi_eq (N : ℕ) (a : ℝ) (u : Fin N × Fin 2 → ℝ) :
    u ⬝ᵥ (cfc Real.log (blockPsi N a) *ᵥ u) =
      2 * a * ∑ j : Fin N, u (j, 0) * u (j, 1) := by
  rw [cfc_log_blockPsi, dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add]
  have h0 : (∑ x : Fin N, (if j = x then (1 : ℝ) else 0) * a * u (x, 1)) = a * u (j, 1) := by
    rw [Finset.sum_eq_single j (fun x _ hx ↦ by simp [hx.symm])
      (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
    simp
  have h1 : (∑ x : Fin N, (if j = x then (1 : ℝ) else 0) * a * u (x, 0)) = a * u (j, 0) := by
    rw [Finset.sum_eq_single j (fun x _ hx ↦ by simp [hx.symm])
      (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
    simp
  rw [h0, h1]
  ring

private lemma rademacher_pair_sum_moments (N : ℕ) :
    let P : Measure (Fin 1 × (Fin N × Fin 2) → ℝ) :=
      Measure.pi fun _ ↦ TauCeti.Probability.rademacherMeasure
    let σ : Fin N → (Fin 1 × (Fin N × Fin 2) → ℝ) → ℝ :=
      fun j ω ↦ ω (0, (j, 0)) * ω (0, (j, 1))
    let S : (Fin 1 × (Fin N × Fin 2) → ℝ) → ℝ := fun ω ↦ ∑ j : Fin N, σ j ω
    Measurable S ∧
      Integrable (fun ω ↦ S ω ^ 2) P ∧
      Integrable (fun ω ↦ S ω ^ 4) P ∧
      (∫ ω, S ω ^ 2 ∂P) = (N : ℝ) ∧
      (∫ ω, S ω ^ 4 ∂P) = 3 * (N : ℝ) ^ 2 - 2 * (N : ℝ) := by
  intro P σ S
  let X : (Fin 1 × (Fin N × Fin 2)) → (Fin 1 × (Fin N × Fin 2) → ℝ) → ℝ := fun q ω ↦ ω q
  have hX_meas : ∀ q, Measurable (X q) := fun q ↦ measurable_pi_apply q
  have hindX : iIndepFun X P := iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hlawX : ∀ q, HasLaw (X q) TauCeti.Probability.rademacherMeasure P := fun q ↦
    ⟨(hX_meas q).aemeasurable, (measurePreserving_eval _ q).map_eq⟩
  have hσ_meas : ∀ j : Fin N, Measurable (σ j) := fun j ↦
    (hX_meas (0, (j, 0))).mul (hX_meas (0, (j, 1)))
  have hσ_ae_abs : ∀ j : Fin N, ∀ᵐ ω ∂P, |σ j ω| ≤ 1 := by
    intro j
    have h0 := TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (hlawX (0, (j, 0))).map_eq
    have h1 := TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (hlawX (0, (j, 1))).map_eq
    filter_upwards [h0, h1] with ω hω0 hω1
    dsimp only [σ, X] at hω0 hω1 ⊢
    rw [abs_mul]
    rcases hω0 with hω0 | hω0 <;> rcases hω1 with hω1 | hω1 <;> rw [hω0, hω1] <;> norm_num
  have hX_pow_val : ∀ q (p : ℕ), (∫ ω, X q ω ^ p ∂P) = if Even p then 1 else 0 := fun q p ↦ by
    have hval := TauCeti.Probability.integral_pow_rademacherMeasure p
    rwa [← (hlawX q).map_eq, integral_map (hX_meas q).aemeasurable
      (continuous_pow p).aestronglyMeasurable] at hval
  have hσ_pow_val : ∀ (j : Fin N) (p : ℕ), (∫ ω, σ j ω ^ p ∂P) = if Even p then 1 else 0 := by
    intro j p
    have hne : ((0 : Fin 1), (j, (0 : Fin 2))) ≠ (0, (j, 1)) := fun h ↦ by
      have := (Prod.mk.inj (Prod.mk.inj h).2).2; exact Fin.zero_ne_one this
    have hind01 : IndepFun (fun ω ↦ X (0, (j, 0)) ω ^ p) (fun ω ↦ X (0, (j, 1)) ω ^ p) P :=
      (hindX.indepFun hne).comp (measurable_id.pow_const p) (measurable_id.pow_const p)
    have hmul : (fun ω ↦ σ j ω ^ p) =
        fun ω ↦ X (0, (j, 0)) ω ^ p * X (0, (j, 1)) ω ^ p := by
      ext ω; dsimp only [σ, X]; exact mul_pow _ _ p
    rw [hmul, hind01.integral_fun_mul_eq_mul_integral
      ((hX_meas _).pow_const p).aestronglyMeasurable
      ((hX_meas _).pow_const p).aestronglyMeasurable, hX_pow_val, hX_pow_val]
    split_ifs <;> norm_num
  have hsum_int : ∀ (s : Finset (Fin N)) (p : ℕ),
      Integrable (fun ω ↦ (∑ j ∈ s, σ j ω) ^ p) P := by
    intro s p
    have hmeas : Measurable (fun ω ↦ (∑ j ∈ s, σ j ω) ^ p) :=
      (Finset.measurable_sum s fun j _ ↦ hσ_meas j).pow_const p
    have hall : ∀ᵐ ω ∂P, ∀ j ∈ s, |σ j ω| ≤ 1 :=
      (ae_ball_iff s.countable_toSet).mpr fun j _ ↦ hσ_ae_abs j
    refine Integrable.of_bound hmeas.aestronglyMeasurable ((s.card : ℝ) ^ p) ?_
    filter_upwards [hall] with ω hω
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ p
    calc |∑ j ∈ s, σ j ω| ≤ ∑ j ∈ s, |σ j ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ s, (1 : ℝ) := Finset.sum_le_sum hω
      _ = (s.card : ℝ) := by simp
  have hind_step : ∀ (s : Finset (Fin N)) {a : Fin N}, a ∉ s →
      IndepFun (σ a) (fun ω ↦ ∑ j ∈ s, σ j ω) P := by
    intro s a ha
    classical
    let Sa : Finset (Fin 1 × (Fin N × Fin 2)) := {(0, (a, 0)), (0, (a, 1))}
    let Ts : Finset (Fin 1 × (Fin N × Fin 2)) :=
      s.biUnion fun j ↦ {(0, (j, 0)), (0, (j, 1))}
    have hdisj : Disjoint Sa Ts := by
      rw [Finset.disjoint_left]
      intro q hqSa hqTs
      obtain ⟨j, hjs, hqj⟩ := Finset.mem_biUnion.mp hqTs
      simp only [Sa, Finset.mem_insert, Finset.mem_singleton] at hqSa hqj
      have hja : a = j := by
        rcases hqSa with rfl | rfl <;> rcases hqj with h | h <;>
          exact (Prod.mk.inj (Prod.mk.inj h).2).1
      exact ha (hja ▸ hjs)
    let φa : (Sa → ℝ) → ℝ := fun f ↦
      f ⟨(0, (a, 0)), by simp [Sa]⟩ * f ⟨(0, (a, 1)), by simp [Sa]⟩
    let φs : (Ts → ℝ) → ℝ := fun f ↦
      ∑ j ∈ s.attach,
        f ⟨(0, (j.1, 0)), Finset.mem_biUnion.mpr ⟨j.1, j.2, by simp⟩⟩ *
          f ⟨(0, (j.1, 1)), Finset.mem_biUnion.mpr ⟨j.1, j.2, by simp⟩⟩
    have hcomp := (hindX.indepFun_finset₀ Sa Ts hdisj fun q ↦ (hX_meas q).aemeasurable).comp
      (φ := φa) (ψ := φs)
      (by dsimp only [φa]; fun_prop)
      (by dsimp only [φs]; fun_prop)
    exact hcomp.congr (Filter.Eventually.of_forall fun _ ↦ rfl)
      (Filter.Eventually.of_forall fun ω ↦ Finset.sum_attach s fun j ↦ σ j ω)
  have hmoments : ∀ s : Finset (Fin N),
      (∫ ω, (∑ j ∈ s, σ j ω) ∂P) = 0 ∧
        (∫ ω, (∑ j ∈ s, σ j ω) ^ 2 ∂P) = (s.card : ℝ) ∧
        (∫ ω, (∑ j ∈ s, σ j ω) ^ 3 ∂P) = 0 ∧
        (∫ ω, (∑ j ∈ s, σ j ω) ^ 4 ∂P) = 3 * (s.card : ℝ) ^ 2 - 2 * (s.card : ℝ) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      obtain ⟨ih1, ih2, ih3, ih4⟩ := ih
      set Y : (Fin 1 × (Fin N × Fin 2) → ℝ) → ℝ := fun ω ↦ ∑ j ∈ s, σ j ω
      have hind : IndepFun (σ a) Y P := hind_step s ha
      have h_int_σ : ∀ p : ℕ, Integrable (fun ω ↦ σ a ω ^ p) P := fun p ↦ by
        simpa [Finset.sum_singleton] using hsum_int {a} p
      have h_int_Y : ∀ q : ℕ, Integrable (fun ω ↦ Y ω ^ q) P := fun q ↦ hsum_int s q
      have hY_meas : Measurable Y := Finset.measurable_sum s fun j _ ↦ hσ_meas j
      have hmul_int : ∀ p q : ℕ, Integrable (fun ω ↦ σ a ω ^ p * Y ω ^ q) P := fun p q ↦
        (hind.comp (measurable_id.pow_const p) (measurable_id.pow_const q)).integrable_mul
          (h_int_σ p) (h_int_Y q)
      have hmul_eq : ∀ p q : ℕ,
          (∫ ω, σ a ω ^ p * Y ω ^ q ∂P) =
            (∫ ω, σ a ω ^ p ∂P) * (∫ ω, Y ω ^ q ∂P) := fun p q ↦
        (hind.comp (measurable_id.pow_const p)
          (measurable_id.pow_const q)).integral_fun_mul_eq_mul_integral
          ((hσ_meas a).pow_const p).aestronglyMeasurable
          (hY_meas.pow_const q).aestronglyMeasurable
      have hσ1 : (∫ ω, σ a ω ∂P) = 0 := by simpa using hσ_pow_val a 1
      have hσ2 : (∫ ω, σ a ω ^ 2 ∂P) = 1 := by simpa [show Even 2 by decide] using hσ_pow_val a 2
      have hσ3 : (∫ ω, σ a ω ^ 3 ∂P) = 0 := by simpa [show ¬Even 3 by decide] using hσ_pow_val a 3
      have hσ4 : (∫ ω, σ a ω ^ 4 ∂P) = 1 := by simpa [show Even 4 by decide] using hσ_pow_val a 4
      have hcard : ((insert a s).card : ℝ) = (s.card : ℝ) + 1 := by
        rw [Finset.card_insert_of_notMem ha]; push_cast; rfl
      have hins_pt : ∀ ω, (∑ j ∈ insert a s, σ j ω) = σ a ω + Y ω :=
        fun ω ↦ Finset.sum_insert ha
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp_rw [hins_pt]
        rw [integral_add (by simpa using h_int_σ 1) (by simpa using h_int_Y 1), hσ1, ih1, add_zero]
      · simp_rw [hins_pt]
        have hexp2 : (fun ω ↦ (σ a ω + Y ω) ^ 2) =
            fun ω ↦ (σ a ω ^ 2 + 2 * (σ a ω ^ 1 * Y ω ^ 1)) + Y ω ^ 2 := by ext ω; ring
        rw [show (∫ ω, (σ a ω + Y ω) ^ 2 ∂P) =
              ∫ ω, ((σ a ω ^ 2 + 2 * (σ a ω ^ 1 * Y ω ^ 1)) + Y ω ^ 2) ∂P from
              congrArg (fun f ↦ ∫ ω, f ω ∂P) hexp2,
          integral_add ((h_int_σ 2).fun_add ((hmul_int 1 1).const_mul 2)) (h_int_Y 2),
          integral_add (h_int_σ 2) ((hmul_int 1 1).const_mul 2),
          integral_const_mul, hmul_eq 1 1, hσ2, ih2, hcard]
        simp [hσ1]; ring
      · simp_rw [hins_pt]
        have hexp3 : (fun ω ↦ (σ a ω + Y ω) ^ 3) =
            fun ω ↦ ((σ a ω ^ 3 + 3 * (σ a ω ^ 2 * Y ω ^ 1)) +
              3 * (σ a ω ^ 1 * Y ω ^ 2)) + Y ω ^ 3 := by ext ω; ring
        rw [show (∫ ω, (σ a ω + Y ω) ^ 3 ∂P) =
              ∫ ω, (((σ a ω ^ 3 + 3 * (σ a ω ^ 2 * Y ω ^ 1)) +
                3 * (σ a ω ^ 1 * Y ω ^ 2)) + Y ω ^ 3) ∂P from
              congrArg (fun f ↦ ∫ ω, f ω ∂P) hexp3,
          integral_add (((h_int_σ 3).fun_add ((hmul_int 2 1).const_mul 3)).fun_add
            ((hmul_int 1 2).const_mul 3)) (h_int_Y 3),
          integral_add ((h_int_σ 3).fun_add ((hmul_int 2 1).const_mul 3))
            ((hmul_int 1 2).const_mul 3),
          integral_add (h_int_σ 3) ((hmul_int 2 1).const_mul 3),
          integral_const_mul, integral_const_mul, hmul_eq 2 1, hmul_eq 1 2, hσ3, ih3]
        simp [hσ1, ih1]
      · simp_rw [hins_pt]
        have hexp4 : (fun ω ↦ (σ a ω + Y ω) ^ 4) =
            fun ω ↦ (((σ a ω ^ 4 + 4 * (σ a ω ^ 3 * Y ω ^ 1)) +
              6 * (σ a ω ^ 2 * Y ω ^ 2)) + 4 * (σ a ω ^ 1 * Y ω ^ 3)) + Y ω ^ 4 := by
          ext ω; ring
        rw [show (∫ ω, (σ a ω + Y ω) ^ 4 ∂P) =
              ∫ ω, ((((σ a ω ^ 4 + 4 * (σ a ω ^ 3 * Y ω ^ 1)) +
                6 * (σ a ω ^ 2 * Y ω ^ 2)) + 4 * (σ a ω ^ 1 * Y ω ^ 3)) + Y ω ^ 4) ∂P from
              congrArg (fun f ↦ ∫ ω, f ω ∂P) hexp4,
          integral_add ((((h_int_σ 4).fun_add ((hmul_int 3 1).const_mul 4)).fun_add
            ((hmul_int 2 2).const_mul 6)).fun_add ((hmul_int 1 3).const_mul 4)) (h_int_Y 4),
          integral_add (((h_int_σ 4).fun_add ((hmul_int 3 1).const_mul 4)).fun_add
            ((hmul_int 2 2).const_mul 6)) ((hmul_int 1 3).const_mul 4),
          integral_add ((h_int_σ 4).fun_add ((hmul_int 3 1).const_mul 4))
            ((hmul_int 2 2).const_mul 6),
          integral_add (h_int_σ 4) ((hmul_int 3 1).const_mul 4),
          integral_const_mul, integral_const_mul, integral_const_mul,
          hmul_eq 3 1, hmul_eq 2 2, hmul_eq 1 3, hσ4, hσ3, hσ2, ih2, ih3, ih4, hcard]
        simp only [pow_one, hσ1, ih1, mul_zero]; ring
  have huniv := hmoments Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at huniv
  exact ⟨Finset.measurable_sum Finset.univ fun j _ ↦ hσ_meas j,
    hsum_int Finset.univ 2, hsum_int Finset.univ 4, huniv.2.1, huniv.2.2.2⟩

private lemma paley_zygmund_tail_lower_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ_meas : Measurable Z)
    (hZ_int : Integrable Z P) (hZ2_int : Integrable (fun ω ↦ Z ω ^ 2) P)
    {μ M₂ t : ℝ} (ht0 : 0 ≤ t) (htμ : t < μ) (hM₂_pos : 0 < M₂)
    (hμ : μ ≤ ∫ ω, Z ω ∂P) (hM₂ : (∫ ω, Z ω ^ 2 ∂P) ≤ M₂) :
    (μ - t) ^ 2 / M₂ ≤ P.real {ω | t < Z ω} := by
  let A : Set Ω := {ω | t < Z ω}
  have hA_meas : MeasurableSet A := measurableSet_lt measurable_const hZ_meas
  set α : ℝ := M₂ / (μ - t)
  have hμt : 0 < μ - t := sub_pos.mpr htμ
  have hα_pos : 0 < α := div_pos hM₂_pos hμt
  let g₁ : Ω → ℝ := fun _ ↦ t
  let g₂ : Ω → ℝ := fun ω ↦ (1 / (2 * α)) * Z ω ^ 2
  let g₃ : Ω → ℝ := fun ω ↦ (α / 2) * A.indicator (1 : Ω → ℝ) ω
  have hpt : ∀ ω, Z ω ≤ (g₁ ω + g₂ ω) + g₃ ω := by
    intro ω; dsimp only [g₁, g₂, g₃]
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
      have hsq : 0 ≤ (Z ω - α) ^ 2 / (2 * α) := div_nonneg (sq_nonneg _) (by positivity)
      have hid : (1 / (2 * α)) * Z ω ^ 2 + α / 2 - Z ω = (Z ω - α) ^ 2 / (2 * α) := by
        field_simp [hα_pos.ne']; ring
      linarith
    · rw [Set.indicator_of_notMem hω, mul_zero, add_zero]
      have hle : Z ω ≤ t := not_lt.mp hω
      have hnn : 0 ≤ (1 / (2 * α)) * Z ω ^ 2 := by positivity
      linarith
  have hg₁_int : Integrable g₁ P := integrable_const t
  have hg₂_int : Integrable g₂ P := hZ2_int.const_mul _
  have hg₃_int : Integrable g₃ P := ((integrable_const (1 : ℝ)).indicator hA_meas).const_mul _
  have hint_le := integral_mono hZ_int ((hg₁_int.fun_add hg₂_int).fun_add hg₃_int) hpt
  rw [integral_add (hg₁_int.fun_add hg₂_int) hg₃_int, integral_add hg₁_int hg₂_int] at hint_le
  have hg₁_eq : (∫ ω, g₁ ω ∂P) = t := by simp [g₁]
  have hg₂_eq : (∫ ω, g₂ ω ∂P) = (1 / (2 * α)) * ∫ ω, Z ω ^ 2 ∂P := integral_const_mul _ _
  have hg₃_eq : (∫ ω, g₃ ω ∂P) = (α / 2) * P.real A := by
    dsimp only [g₃]; rw [integral_const_mul, integral_indicator_one hA_meas]
  rw [hg₁_eq, hg₂_eq, hg₃_eq] at hint_le
  have hstep1 : μ - t ≤ (1 / (2 * α)) * M₂ + (α / 2) * P.real A := by
    linarith [mul_le_mul_of_nonneg_left hM₂ (by positivity : 0 ≤ 1 / (2 * α))]
  have hhalf : (1 / (2 * α)) * M₂ = (μ - t) / 2 := by
    dsimp only [α]; field_simp [hM₂_pos.ne', hμt.ne']
  have hstep2 : (μ - t) / 2 ≤ (M₂ / (2 * (μ - t))) * P.real A := by
    have hα2 : α / 2 = M₂ / (2 * (μ - t)) := by dsimp only [α]; field_simp [hμt.ne']
    rw [hhalf, hα2] at hstep1
    linarith
  have hmul := mul_le_mul_of_nonneg_left hstep2
    (div_nonneg (mul_nonneg two_pos.le hμt.le) hM₂_pos.le)
  have hlhs : (2 * (μ - t) / M₂) * ((μ - t) / 2) = (μ - t) ^ 2 / M₂ := by field_simp [hM₂_pos.ne']
  have hrhs : (2 * (μ - t) / M₂) * ((M₂ / (2 * (μ - t))) * P.real A) = P.real A := by
    field_simp [hM₂_pos.ne', hμt.ne']
  rwa [hlhs, hrhs] at hmul

/-- **Genuine-carrier counterexample to Proposition 1 with literal spectral norm `‖L‖₂²`**:
on `Fin 300000 × Fin 2` with `Ψ = blockPsi 300000 (1 / 1000)`, `G = 1`, `ε = 1 / 2`, `δ = 1 / 8`,
and `n_mc = 1` under the canonical product Rademacher measure `P`, all standing assumptions of
Proposition 1 and the literal sample-size inequality with `‖L‖₂²` hold, yet:
1. the matrix-logarithm Monte Carlo estimator fails accuracy `ε` with probability strictly greater
   than `δ` (`P(|est - 2 log|det G| - log det Ψ| ≤ ε) < 1 - δ`), and
2. for every `k : ℕ` satisfying the Lanczos iteration bound `lanczosIterBound`, `2 ≤ k` and the
   stochastic Lanczos quadrature estimator likewise satisfies
   `P(|slqEst - 2 log|det G| - log det Ψ| ≤ ε) < 1 - δ`. -/
theorem proposition1_literal_opNorm_counterexample :
    open scoped Matrix.Norms.L2Operator in
    let N : ℕ := 300000
    let a : ℝ := 1 / 1000
    let Ψ : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ := blockPsi N a
    let G : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ := 1
    let ΨG : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ := G * Ψ * Gᵀ
    let L : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ := (cfc Real.log ΨG).offDiagPart
    let ε : ℝ := 1 / 2
    let δ : ℝ := 1 / 8
    let n_mc : ℕ := 1
    let P : Measure (Fin n_mc × (Fin N × Fin 2) → ℝ) :=
      Measure.pi fun _ ↦ TauCeti.Probability.rademacherMeasure
    let w : Fin n_mc → (Fin N × Fin 2) → (Fin n_mc × (Fin N × Fin 2) → ℝ) → ℝ :=
      fun t p ω ↦ ω (t, p)
    Ψ.PosDef ∧
      IsUnit G.det ∧
      ε ∈ Set.Ioo (0 : ℝ) 1 ∧
      δ ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsProbabilityMeasure P ∧
      iIndepFun (fun q : Fin n_mc × (Fin N × Fin 2) ↦ w q.1 q.2) P ∧
      (∀ t p, HasLaw (w t p) TauCeti.Probability.rademacherMeasure P) ∧
      32 * ε⁻¹ ^ 2 * (‖L‖ ^ 2 + (ε / 2) * ‖L‖) * Real.log (2 / δ) ≤ (n_mc : ℝ) ∧
      P.real {ω | |(1 / (n_mc : ℝ)) *
          (∑ t : Fin n_mc, (fun p ↦ w t p ω) ⬝ᵥ (cfc Real.log ΨG *ᵥ (fun p ↦ w t p ω))) -
          2 * Real.log |G.det| - Real.log Ψ.det| ≤ ε} < 1 - δ ∧
      ∀ k : ℕ,
        lanczosIterBound (Fintype.card (Fin N × Fin 2)) ΨG.l2CondNumber ε ≤ (k : ℝ) →
        2 ≤ k ∧
          P.real {ω | |(1 / (n_mc : ℝ)) *
              (∑ t : Fin n_mc, lanczosQuad ΨG (fun p ↦ w t p ω) k Real.log) -
              2 * Real.log |G.det| - Real.log Ψ.det| ≤ ε} < 1 - δ := by
  open scoped Matrix.Norms.L2Operator in
  dsimp only
  set N : ℕ := 300000
  set a : ℝ := 1 / 1000
  set Ψ : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ := blockPsi N a
  set G : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ := 1
  have hΨG : G * Ψ * Gᵀ = Ψ := by simp [G]
  have hΨ_pd : Ψ.PosDef := posDef_blockPsi N a
  have hdetG : G.det = 1 := by simp [G]
  have hG_unit : IsUnit G.det := by rw [hdetG]; exact isUnit_one
  have hN_pos : 0 < N := by norm_num [N]
  have hL_norm : ‖(cfc Real.log (G * Ψ * Gᵀ)).offDiagPart‖ = 1 / 1000 := by
    rw [hΨG, l2_opNorm_offDiagPart_cfc_log_blockPsi hN_pos a]; norm_num [a]
  let P : Measure (Fin 1 × (Fin N × Fin 2) → ℝ) :=
    Measure.pi fun _ ↦ TauCeti.Probability.rademacherMeasure
  let w : Fin 1 → (Fin N × Fin 2) → (Fin 1 × (Fin N × Fin 2) → ℝ) → ℝ :=
    fun t p ω ↦ ω (t, p)
  have hind : iIndepFun (fun q : Fin 1 × (Fin N × Fin 2) ↦ w q.1 q.2) P :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hlaw : ∀ t p, HasLaw (w t p) TauCeti.Probability.rademacherMeasure P := fun t p ↦
    ⟨(measurable_pi_apply (t, p)).aemeasurable, (measurePreserving_eval _ (t, p)).map_eq⟩
  have hsample_bound :
      32 * (1 / 2 : ℝ)⁻¹ ^ 2 *
        (‖(cfc Real.log (G * Ψ * Gᵀ)).offDiagPart‖ ^ 2 +
          ((1 / 2 : ℝ) / 2) * ‖(cfc Real.log (G * Ψ * Gᵀ)).offDiagPart‖) *
        Real.log (2 / (1 / 8 : ℝ)) ≤ ((1 : ℕ) : ℝ) := by
    rw [hL_norm, show (2 : ℝ) / (1 / 8 : ℝ) = 16 by norm_num]
    have hlog16 : Real.log 16 ≤ 15 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)]
    have hnonneg : 0 ≤ 32 * (1 / 2 : ℝ)⁻¹ ^ 2 *
        ((1 / 1000 : ℝ) ^ 2 + ((1 / 2 : ℝ) / 2) * (1 / 1000 : ℝ)) := by norm_num
    exact (mul_le_mul_of_nonneg_left hlog16 hnonneg).trans (by norm_num)
  obtain ⟨hS_meas, hS2_int, hS4_int, hS2_eq, hS4_eq⟩ := rademacher_pair_sum_moments N
  set S : (Fin 1 × (Fin N × Fin 2) → ℝ) → ℝ :=
    fun ω ↦ ∑ j : Fin N, ω (0, (j, 0)) * ω (0, (j, 1))
  let Z : (Fin 1 × (Fin N × Fin 2) → ℝ) → ℝ := fun ω ↦ S ω ^ 2
  have hZ_meas : Measurable Z := hS_meas.pow_const 2
  have hZ2_int : Integrable (fun ω ↦ Z ω ^ 2) P :=
    hS4_int.congr (Filter.Eventually.of_forall fun ω ↦ by dsimp only [Z]; ring)
  have hZ2_le : (∫ ω, Z ω ^ 2 ∂P) ≤ 3 * (N : ℝ) ^ 2 := by
    have heq : (∫ ω, Z ω ^ 2 ∂P) = ∫ ω, S ω ^ 4 ∂P :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by dsimp only [Z]; ring)
    rw [heq, hS4_eq]; linarith [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N]
  have hPZ := paley_zygmund_tail_lower_bound hZ_meas hS2_int hZ2_int
    (t := 62500) (μ := (N : ℝ)) (M₂ := 3 * (N : ℝ) ^ 2)
    (by norm_num) (by norm_num [N]) (by norm_num [N]) hS2_eq.symm.le hZ2_le
  have htail_gt : (1 / 8 : ℝ) < P.real {ω | 62500 < Z ω} :=
    (show (1 / 8 : ℝ) < ((N : ℝ) - 62500) ^ 2 / (3 * (N : ℝ) ^ 2) by norm_num [N]).trans_le hPZ
  have hevent_eq :
      {ω : Fin 1 × (Fin N × Fin 2) → ℝ |
        |(1 / ((1 : ℕ) : ℝ)) *
            (∑ t : Fin 1, (fun p ↦ w t p ω) ⬝ᵥ (cfc Real.log (G * Ψ * Gᵀ) *ᵥ (fun p ↦ w t p ω))) -
            2 * Real.log |G.det| - Real.log Ψ.det| ≤ (1 / 2 : ℝ)} =
        {ω | 62500 < Z ω}ᶜ := by
    ext ω
    change |(1 / ((1 : ℕ) : ℝ)) *
        (∑ t : Fin 1, (fun p ↦ w t p ω) ⬝ᵥ (cfc Real.log (G * Ψ * Gᵀ) *ᵥ (fun p ↦ w t p ω))) -
        2 * Real.log |G.det| - Real.log Ψ.det| ≤ (1 / 2 : ℝ) ↔ ¬ (62500 < Z ω)
    rw [not_lt, hΨG, hdetG, Fin.sum_univ_one]
    have hdetΨ : Ψ.det = 1 := det_blockPsi N a
    rw [hdetΨ, abs_one, Real.log_one, mul_zero, sub_zero, sub_zero, Nat.cast_one, div_one, one_mul]
    have hq := quadForm_cfc_log_blockPsi_eq N a (fun p ↦ w 0 p ω)
    change (fun p ↦ w 0 p ω) ⬝ᵥ (cfc Real.log Ψ *ᵥ (fun p ↦ w 0 p ω)) = 2 * a * S ω at hq
    rw [hq]
    have hlin : 2 * a * S ω = S ω / 500 := by dsimp only [a]; ring
    rw [hlin, abs_div, show |(500 : ℝ)| = 500 by norm_num,
      div_le_iff₀ (by norm_num : (0 : ℝ) < 500)]
    change |S ω| ≤ 1 / 2 * 500 ↔ S ω ^ 2 ≤ 62500
    rw [show (1 / 2 : ℝ) * 500 = |(250 : ℝ)| by norm_num, sq_le_sq.symm]
    norm_num
  have hprob_lt :
      P.real {ω | |(1 / ((1 : ℕ) : ℝ)) *
          (∑ t : Fin 1, (fun p ↦ w t p ω) ⬝ᵥ (cfc Real.log (G * Ψ * Gᵀ) *ᵥ (fun p ↦ w t p ω))) -
          2 * Real.log |G.det| - Real.log Ψ.det| ≤ (1 / 2 : ℝ)} < 1 - (1 / 8 : ℝ) := by
    rw [hevent_eq, probReal_compl_eq_one_sub (measurableSet_lt measurable_const hZ_meas)]
    linarith
  refine ⟨hΨ_pd, hG_unit, by norm_num, by norm_num, inferInstance, hind, hlaw, hsample_bound,
    hprob_lt, fun k hk ↦ ?_⟩
  have hk_ge_two : 2 ≤ k := by
    rw [hΨG, lanczosIterBound_def, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hk
    set κ : ℝ := Ψ.l2CondNumber
    let _ : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
    have hκ1 : 1 ≤ κ := Matrix.one_le_l2CondNumber hΨ_pd.isUnit
    have hsqrt2 : (7 / 5 : ℝ) ≤ Real.sqrt (κ + 1) :=
      (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    have hs_ge : 2 ≤ Real.sqrt κ + 1 := by
      have : 1 ≤ Real.sqrt κ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hκ1
      linarith
    have hlog2κ : 1 / 2 < Real.log (2 * κ) :=
      half_lt_log_two.trans_le (Real.log_le_log two_pos (by linarith))
    have hexp6_lt : Real.exp 6 < 4 * (1 / 2 : ℝ)⁻¹ * ((N * 2 : ℕ) : ℝ) *
        (Real.sqrt κ + 1) * Real.log (2 * κ) := by
      have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have he6_eq : Real.exp 6 = Real.exp 1 ^ 6 := by
        rw [← Real.exp_nat_mul]; norm_num
      have he6 : Real.exp 6 < 729 := by
        rw [he6_eq]
        exact (pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by decide)).trans_eq (by norm_num)
      have hNcast : ((N * 2 : ℕ) : ℝ) = 600000 := by norm_num [N]
      rw [hNcast]; nlinarith
    have hlog_gt6 : 6 < Real.log (4 * (1 / 2 : ℝ)⁻¹ * ((N * 2 : ℕ) : ℝ) *
        (Real.sqrt κ + 1) * Real.log (2 * κ)) :=
      (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos 6) hexp6_lt)).mpr hexp6_lt
    have hk_gt1 : (1 : ℝ) < (k : ℝ) := by nlinarith
    exact Nat.one_lt_cast.mp hk_gt1
  refine ⟨hk_ge_two, ?_⟩
  have hset_eq :
      {ω : Fin 1 × (Fin N × Fin 2) → ℝ |
        |(1 / ((1 : ℕ) : ℝ)) *
            (∑ t : Fin 1, lanczosQuad (G * Ψ * Gᵀ) (fun p ↦ w t p ω) k Real.log) -
            2 * Real.log |G.det| - Real.log Ψ.det| ≤ (1 / 2 : ℝ)} =
      {ω : Fin 1 × (Fin N × Fin 2) → ℝ |
        |(1 / ((1 : ℕ) : ℝ)) *
            (∑ t : Fin 1, (fun p ↦ w t p ω) ⬝ᵥ (cfc Real.log (G * Ψ * Gᵀ) *ᵥ (fun p ↦ w t p ω))) -
            2 * Real.log |G.det| - Real.log Ψ.det| ≤ (1 / 2 : ℝ)} := by
    ext ω
    change |(1 / ((1 : ℕ) : ℝ)) *
        (∑ t : Fin 1, lanczosQuad (G * Ψ * Gᵀ) (fun p ↦ w t p ω) k Real.log) -
        2 * Real.log |G.det| - Real.log Ψ.det| ≤ (1 / 2 : ℝ) ↔
      |(1 / ((1 : ℕ) : ℝ)) *
        (∑ t : Fin 1, (fun p ↦ w t p ω) ⬝ᵥ (cfc Real.log (G * Ψ * Gᵀ) *ᵥ (fun p ↦ w t p ω))) -
        2 * Real.log |G.det| - Real.log Ψ.det| ≤ (1 / 2 : ℝ)
    rw [hΨG, Fin.sum_univ_one, Fin.sum_univ_one,
      lanczosQuad_blockPsi_log_eq a (fun p ↦ w 0 p ω) hk_ge_two]
  rwa [hset_eq]

end Proposition1Counterexample

end Papers.arxiv_2412_02773
