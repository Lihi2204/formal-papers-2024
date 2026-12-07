module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Curcio, G. Dattoli, E. Di Palma, P.
   Natalini, P. E. Ricci, "Nearly cosine series and generalized trigonometric functions",
   arXiv:2410.22850 (v2), https://arxiv.org/abs/2410.22850. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.TwoVariableHermite
public import PaperLib.Combinatorics.Enumerative.UmbralCalculus.Basic
public import Papers.arxiv_2410_22850.Defs

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Umbral Image, Normalizability, Borel Integral, and Higher Derivatives of Nearly Cosine

Formalization of Section 2 and Figures 1–3 of Curcio, Dattoli, Di Palma, Natalini, and Ricci
(`arXiv:2410.22850v2`):

1. **Umbral operator image**: definitions `umbralChiCoeff` and `umbralChiCoeffReal`,
   natural-index agreement, shift/semigroup composition laws, generating power series
   `umbralChiEGF`, and the Lorentzian umbral-image expansion via `PowerSeries.umbralPair`.
2. **Normalizability integral $I_m = m \pi$**: Lorentzian integral evaluation, improper symmetric
   integral convergence `∫ x in (-R)..R, nearlyCos m x → m * Real.pi` for all `0 < m` (via Beta
   integral, Fubini, Dirichlet integral, and Riemann–Lebesgue), Lebesgue integrability and global
   integral for `1 < m`, and Figure 1 specializations at `m = 1 / 2` and `m = 3`.
3. **Borel–Laplace representation and first derivative**: `nearlyCosBorelKernel` representation of
   `nearlyCos m`, Gamma-series representation of `deriv (nearlyCos m)`, disproof and repaired
   umbral identity for `\label{GrindEQ__10_}`, non-proportionality `deriv (nearlyCos m) ≠
   -nearlySin m` for `0 < m` contrasted with `m = 0`, and the `m = 0` trigonometric circle.
4. **Higher derivatives via operational identities**: link to `Real.iteratedDeriv_exp_mul_sq`,
   disproofs of both lines of `\label{GrindEQ__14_}`, and the repaired higher-derivative formula
   `iteratedDeriv_nearlyCos_eq_sum` via entire scalar power series and `(1 + 2t + t^2)^j =
   (1 + t)^(2j)`.

## Source correspondence

* `main.tex` (`arXiv:2410.22850v2`, lines 153–311):
  `\label{GrindEQ__2_}` (`umbralChiCoeff`, `umbralChiCoeffReal_natCast`), `\label{GrindEQ__3_}`
  (`umbralChiCoeffReal_mul_shift`, `umbralChiCoeff_mul_shift`), `\label{GrindEQ__4_}` &
  `\label{GrindEQ__5_}` (`umbralPair_umbralChiEGF_lorentzianTrunc`,
  `tendsto_umbralPair_umbralChiEGF`), `\label{GrindEQ__6_}` & `\label{GrindEQ__7_}`
  (`integral_one_add_mul_sq_inv`, `tendsto_integral_nearlyCos_atTop`,
  `integral_nearlyCos_of_one_lt`, `tendsto_integral_nearlyCos_half`, `integral_nearlyCos_three`),
  `\label{GrindEQ__8_}` (`nearlyCos_eq_borel_integral`), `\label{GrindEQ__9_}`
  (`deriv_nearlyCos_eq_gamma_tsum`), `\label{GrindEQ__10_}` (`eq10LiteralRHS`,
  `eq10_literal_disproof`, `tendsto_umbralPair_umbralChiEGF_nearlySin`), `\label{GrindEQ__11_}` &
  Figures 2–3 (`deriv_nearlyCos_ne_neg_nearlySin`, `deriv_nearlyCos_zero_param`,
  `nearlyCos_zero_sq_add_nearlySin_zero_sq`), `\label{GrindEQ__12_}`
  (`iteratedDeriv_exp_neg_mul_sq`; operational step toward `\label{GrindEQ__13_}`–
  `\label{GrindEQ__15_}`), `\label{GrindEQ__14_}` (`eq14Line1RHS`, `eq14Line2RHS`,
  `eq14_line1_disproof`, `eq14_line2_disproof`), `\label{GrindEQ__15_}`
  (`iteratedDeriv_nearlyCos_eq_sum`).

## Formalization Notes

* Equation `\label{GrindEQ__10_}` (`main.tex:239`) yields `deriv (eq10LiteralRHS 0) 0 = 1 / 2 ≠ 1
  = deriv (nearlySin 0) 0` (and `1 / ((m + 1) * (m + 2)) ≠ 1 / (m + 1)` in general); `nearlySin`
  and `tendsto_umbralPair_umbralChiEGF_nearlySin` record the corrected umbral series.
* Equation `\label{GrindEQ__14_}` (`main.tex:296-297`) adds an extraneous `+ 1` inside the
  denominator Gamma argument on line 1 (`-1 / 3 ≠ -1` at `m = 0, k = 2, x = 0`) and places
  `(1 + r)_{k - l}` in the denominator instead of the numerator on line 2 (`1 / 4 ≠ 1` at
  `m = 0, k = 4, x = 0`); `iteratedDeriv_nearlyCos_eq_sum` establishes the repaired identity.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_22850

open Filter Finset MeasureTheory PaperLib Polynomial Topology
open scoped ContDiff Interval Nat

/-! ### Private Algebraic and Analytic Helpers -/

private lemma ascPochhammer_eval_add_mul' {R : Type*} [CommSemiring R] (a : R) (m n : ℕ) :
    (ascPochhammer R (m + n)).eval a =
      (ascPochhammer R m).eval a * (ascPochhammer R n).eval (a + (m : R)) := by
  rw [← ascPochhammer_mul]
  have hm : (X + (m : R[X])) = (X + (m : ℕ[X])).map (algebraMap ℕ R) := by simp
  rw [eval_mul, hm, ascPochhammer_eval_comp]; simp

private lemma ascPochhammer_eval_succ_left' (n : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (n + 1)).eval a = a * (ascPochhammer ℝ n).eval (a + 1) := by
  have h1 : (X + 1 : ℝ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℝ) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp

private lemma ascPochhammer_eval_le_of_one_le {a : ℝ} (ha : 1 ≤ a) (n : ℕ) :
    (n ! : ℝ) ≤ (ascPochhammer ℝ n).eval a := by
  rw [← ascPochhammer_eval_one ℝ n]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    have h1 : 0 ≤ (ascPochhammer ℝ k).eval 1 := by rw [ascPochhammer_eval_one]; positivity
    exact mul_le_mul ih (by linarith) (by positivity) (h1.trans ih)

private lemma exists_ascPochhammer_inv_bound {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ n : ℕ, N ≤ n →
      |(ascPochhammer ℝ n).eval (m + 1)|⁻¹ ≤ C / ((n - N)! : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (-m)
  have hpos : 0 < |(ascPochhammer ℝ N).eval (m + 1)| :=
    abs_pos.mpr (ascPochhammer_eval_add_one_ne_zero hm N)
  refine ⟨N, |(ascPochhammer ℝ N).eval (m + 1)|⁻¹, inv_pos.mpr hpos, fun n hn ↦ ?_⟩
  have hsplit : (ascPochhammer ℝ n).eval (m + 1) = (ascPochhammer ℝ N).eval (m + 1) *
      (ascPochhammer ℝ (n - N)).eval (m + 1 + (N : ℝ)) := by
    conv_lhs => rw [← Nat.add_sub_of_le hn]
    exact ascPochhammer_eval_add_mul' (m + 1) N (n - N)
  have hfac : ((n - N)! : ℝ) ≤ (ascPochhammer ℝ (n - N)).eval (m + 1 + (N : ℝ)) :=
    ascPochhammer_eval_le_of_one_le (by linarith) (n - N)
  rw [hsplit, abs_mul, abs_of_nonneg ((by positivity : (0 : ℝ) < ((n - N)! : ℝ)).le.trans hfac),
    mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hfac) (inv_nonneg.mpr hpos.le)

private lemma exists_ascPochhammer_two_mul_inv_bound {m : ℝ}
    (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ r : ℕ, N ≤ r →
      |(ascPochhammer ℝ (2 * r)).eval (m + 1)|⁻¹ ≤ C / (r ! : ℝ) := by
  obtain ⟨N, C, hC, hbd⟩ := exists_ascPochhammer_inv_bound hm
  refine ⟨N, C, hC, fun r hr ↦ (hbd (2 * r) (by omega)).trans ?_⟩
  exact div_le_div_of_nonneg_left hC.le (by positivity)
    (by exact_mod_cast Nat.factorial_le (by omega : r ≤ 2 * r - N))

private def nearlyCosCoeff (m : ℝ) (n : ℕ) : ℝ :=
  if Even n then (-1 : ℝ) ^ (n / 2) / (ascPochhammer ℝ n).eval (m + 1) else 0

private lemma radius_ofScalars_nearlyCosCoeff {m : ℝ}
    (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) :
    (FormalMultilinearSeries.ofScalars ℝ (nearlyCosCoeff m)).radius = ⊤ := by
  refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun R ↦ ?_
  obtain ⟨N, C, hC, hbd⟩ := exists_ascPochhammer_inv_bound hm
  have hmaj : Summable fun n : ℕ ↦ C * ((R : ℝ) ^ N * ((R : ℝ) ^ n / (n ! : ℝ))) :=
    ((Real.summable_pow_div_factorial (R : ℝ)).mul_left ((R : ℝ) ^ N)).mul_left C
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hmaj
  rw [FormalMultilinearSeries.ofScalars_norm]
  have hc_le : ‖nearlyCosCoeff m (n + N)‖ ≤ C / (n ! : ℝ) := by
    dsimp only [nearlyCosCoeff]
    split_ifs with he
    · rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, one_div]
      simpa only [Nat.add_sub_cancel] using hbd (n + N) (by omega)
    · rw [norm_zero]
      exact div_nonneg hC.le (by positivity)
  calc ‖nearlyCosCoeff m (n + N)‖ * (R : ℝ) ^ (n + N)
      ≤ C / (n ! : ℝ) * (R : ℝ) ^ (n + N) :=
        mul_le_mul_of_nonneg_right hc_le (pow_nonneg R.2 _)
    _ = C * ((R : ℝ) ^ N * ((R : ℝ) ^ n / (n ! : ℝ))) := by rw [pow_add]; ring

private lemma nearlyCos_eq_ofScalarsSum {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) :
    nearlyCos m = FormalMultilinearSeries.ofScalarsSum (nearlyCosCoeff m) := by
  ext x
  let p := FormalMultilinearSeries.ofScalars ℝ (nearlyCosCoeff m)
  have hrad : p.radius = ⊤ := radius_ofScalars_nearlyCosCoeff hm
  have hfps := p.hasFPowerSeriesOnBall (by rw [hrad]; simp)
  have hpt : HasSum (fun n : ℕ ↦ nearlyCosCoeff m n * x ^ n)
      (FormalMultilinearSeries.ofScalarsSum (nearlyCosCoeff m) x) := by
    have hsum := hfps.hasSum (y := x) (by rw [hrad]; simp : x ∈ Metric.eball 0 p.radius)
    rw [zero_add, show p.sum x = FormalMultilinearSeries.ofScalarsSum (nearlyCosCoeff m) x by rfl]
      at hsum
    simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hsum
  have he : HasSum (fun r : ℕ ↦ nearlyCosCoeff m (2 * r) * x ^ (2 * r)) (nearlyCos m x) :=
    (hasSum_nearlyCos hm x).congr_fun fun r ↦ by simp [nearlyCosCoeff]
  have ho : HasSum (fun r : ℕ ↦ nearlyCosCoeff m (2 * r + 1) * x ^ (2 * r + 1)) 0 := by
    simp [nearlyCosCoeff]
  have heven := HasSum.even_add_odd (f := fun n : ℕ ↦ nearlyCosCoeff m n * x ^ n) he ho
  rw [add_zero] at heven
  exact (hpt.unique heven).symm

private lemma hasFPowerSeriesOnBall_nearlyCos {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) :
    HasFPowerSeriesOnBall (nearlyCos m)
      (FormalMultilinearSeries.ofScalars ℝ (nearlyCosCoeff m)) 0 ⊤ := by
  have hrad := radius_ofScalars_nearlyCosCoeff hm
  rw [nearlyCos_eq_ofScalarsSum hm, ← hrad]
  exact (FormalMultilinearSeries.ofScalars ℝ (nearlyCosCoeff m)).hasFPowerSeriesOnBall
    (by rw [hrad]; simp)

/-! ### 1. Umbral Operator Image and Lorentzian Representation (Eqs 2–5) -/

/-- Natural-index umbral coefficient `_{m}χ^r φ₀ = 1 / (m + 1)_r`. -/
def umbralChiCoeff (m : ℝ) (r : ℕ) : ℝ :=
  1 / (ascPochhammer ℝ r).eval (m + 1)

/-- Defining formula for `umbralChiCoeff`. -/
theorem umbralChiCoeff_def (m : ℝ) (r : ℕ) :
    umbralChiCoeff m r = 1 / (ascPochhammer ℝ r).eval (m + 1) := by rfl

/-- Zero-order umbral coefficient evaluation `umbralChiCoeff m 0 = 1`. -/
@[simp] theorem umbralChiCoeff_zero (m : ℝ) : umbralChiCoeff m 0 = 1 := by
  simp [umbralChiCoeff_def]

/-- Real-index umbral coefficient `_{m}χ^r φ₀ = 1 / (m + 1)_r` via `realPochhammer`. -/
def umbralChiCoeffReal (m r : ℝ) : ℝ :=
  1 / realPochhammer (m + 1) r

/-- Defining formula for `umbralChiCoeffReal`. -/
theorem umbralChiCoeffReal_def (m r : ℝ) :
    umbralChiCoeffReal m r = 1 / realPochhammer (m + 1) r := by rfl

/-- Natural-index agreement between `umbralChiCoeffReal` and `umbralChiCoeff`. -/
theorem umbralChiCoeffReal_natCast {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) (r : ℕ) :
    umbralChiCoeffReal m (r : ℝ) = umbralChiCoeff m r := by
  rw [umbralChiCoeffReal_def, umbralChiCoeff_def,
    realPochhammer_natCast (fun k hk ↦ hm k (by linear_combination hk))]

/-- Semigroup shift law for `umbralChiCoeffReal` whenever `m + 1 + s` is not a nonpositive
integer. -/
theorem umbralChiCoeffReal_mul_shift {m r s : ℝ}
    (hs : ∀ k : ℕ, m + 1 + s + (k : ℝ) ≠ 0) :
    umbralChiCoeffReal m s * (1 / realPochhammer (m + 1 + s) r) =
      umbralChiCoeffReal m (r + s) := by
  have hG : Real.Gamma (m + 1 + s) ≠ 0 :=
    Real.Gamma_ne_zero fun k hk ↦ hs k (by linear_combination hk)
  rw [umbralChiCoeffReal_def, umbralChiCoeffReal_def, realPochhammer_def,
    realPochhammer_def, realPochhammer_def, one_div_div, one_div_div, one_div_div,
    show m + 1 + s + r = m + 1 + (r + s) by ring]
  exact div_mul_div_cancel₀ hG

/-- Positive-parameter specialization of the semigroup shift law for `umbralChiCoeffReal` when
`0 < m` and `0 ≤ s`. -/
theorem umbralChiCoeffReal_mul_shift_of_pos {m : ℝ} (hm : 0 < m) {s : ℝ} (hs : 0 ≤ s)
    (r : ℝ) :
    umbralChiCoeffReal m s * (1 / realPochhammer (m + 1 + s) r) =
      umbralChiCoeffReal m (r + s) :=
  umbralChiCoeffReal_mul_shift fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Natural-index semigroup shift law for `umbralChiCoeff`. -/
theorem umbralChiCoeff_mul_shift (m : ℝ) (r s : ℕ) :
    umbralChiCoeff m s * (1 / (ascPochhammer ℝ r).eval (m + 1 + (s : ℝ))) =
      umbralChiCoeff m (r + s) := by
  rw [umbralChiCoeff_def, umbralChiCoeff_def, add_comm r s, ascPochhammer_eval_add_mul',
    one_div_mul_one_div]

/-- Exponential generating power series `∑ (umbralChiCoeff m n / n!) * X ^ n` realizing the
umbral vacuum functional `p ↦ ⟨umbralChiEGF m | p⟩`. -/
def umbralChiEGF (m : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ umbralChiCoeff m n / (n ! : ℝ)

/-- Defining formula for `umbralChiEGF`. -/
theorem umbralChiEGF_def (m : ℝ) :
    umbralChiEGF m = PowerSeries.mk fun n ↦ umbralChiCoeff m n / (n ! : ℝ) := by rfl

/-- Monomial evaluation `PowerSeries.umbralPair (umbralChiEGF m) (Polynomial.X ^ n) =
umbralChiCoeff m n`. -/
@[simp] theorem umbralPair_umbralChiEGF_X_pow (m : ℝ) (n : ℕ) :
    PowerSeries.umbralPair (umbralChiEGF m) (Polynomial.X ^ n : ℝ[X]) =
      umbralChiCoeff m n := by
  rw [PowerSeries.umbralPair_X_pow_right, umbralChiEGF_def, PowerSeries.coeff_mk]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)

/-- Finite geometric factorization justifying the Lorentzian umbral image `(1 + (χ x)^2)⁻¹`. -/
theorem lorentzian_mul_trunc_eq (x : ℝ) (N : ℕ) :
    (Polynomial.C 1 + Polynomial.C (x ^ 2) * Polynomial.X ^ 2) *
        (∑ r ∈ Finset.range N, ((-1 : ℝ) ^ r * x ^ (2 * r)) • (Polynomial.X ^ (2 * r) : ℝ[X])) =
      1 - ((-1 : ℝ) ^ N * x ^ (2 * N)) • (Polynomial.X ^ (2 * N) : ℝ[X]) := by
  let q : ℝ[X] := (-x ^ 2) • Polynomial.X ^ 2
  have hterm : ∀ r : ℕ,
      ((-1 : ℝ) ^ r * x ^ (2 * r)) • (Polynomial.X ^ (2 * r) : ℝ[X]) = q ^ r := fun r ↦ by
    dsimp only [q]; rw [_root_.smul_pow, neg_pow (x ^ 2), ← pow_mul, ← pow_mul]
  have hstep : Polynomial.C 1 + Polynomial.C (x ^ 2) * Polynomial.X ^ 2 = 1 - q := by
    dsimp only [q]; rw [smul_eq_C_mul, Polynomial.C_neg, Polynomial.C_pow, map_one]; ring
  simp_rw [hterm]
  rw [hstep, mul_neg_geom_sum q N]

/-- Applying `PowerSeries.umbralPair (umbralChiEGF m)` to the `N`-th Lorentzian truncation equals
the `N`-th partial sum of `nearlyCos m x`. -/
theorem umbralPair_umbralChiEGF_lorentzianTrunc (m x : ℝ) (N : ℕ) :
    PowerSeries.umbralPair (umbralChiEGF m)
        (∑ r ∈ Finset.range N,
          ((-1 : ℝ) ^ r * x ^ (2 * r)) • (Polynomial.X ^ (2 * r) : ℝ[X])) =
      ∑ r ∈ Finset.range N,
        (-1 : ℝ) ^ r / (ascPochhammer ℝ (2 * r)).eval (m + 1) * x ^ (2 * r) := by
  rw [PowerSeries.umbralPair_def, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, smul_eq_mul, ← PowerSeries.umbralPair_def,
    umbralPair_umbralChiEGF_X_pow, umbralChiCoeff_def]
  ring

/-- The umbral pairings of `umbralChiEGF m` on the Lorentzian truncations converge to
`nearlyCos m x` as `N → ∞`. -/
theorem tendsto_umbralPair_umbralChiEGF {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) (x : ℝ) :
    Tendsto (fun N : ℕ ↦ PowerSeries.umbralPair (umbralChiEGF m)
        (∑ r ∈ Finset.range N,
          ((-1 : ℝ) ^ r * x ^ (2 * r)) • (Polynomial.X ^ (2 * r) : ℝ[X])))
      atTop (𝓝 (nearlyCos m x)) := by
  simp_rw [umbralPair_umbralChiEGF_lorentzianTrunc]
  exact (hasSum_nearlyCos hm x).tendsto_sum_nat

/-! ### 2. Normalizability Integral `I_m = m π` (Eqs 6–7 and Figure 1) -/

/-- Elementary Lorentzian integral `∫ x : ℝ, (1 + a * x ^ 2)⁻¹ = π / √a` for `0 < a`. -/
theorem integral_one_add_mul_sq_inv {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, (1 + a * x ^ 2)⁻¹ = Real.pi / Real.sqrt a := by
  have hfun : (fun x : ℝ ↦ (1 + a * x ^ 2)⁻¹) =
      fun x : ℝ ↦ (1 + (Real.sqrt a * x) ^ 2)⁻¹ := by
    ext x; rw [mul_pow, Real.sq_sqrt ha.le]
  rw [hfun, MeasureTheory.Measure.integral_comp_mul_left (fun y : ℝ ↦ (1 + y ^ 2)⁻¹)
    (Real.sqrt a), integral_univ_inv_one_add_sq, smul_eq_mul,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr ha)), div_eq_mul_inv, mul_comm]

private def nearlyCosRemainderKernel (m t : ℝ) : ℝ :=
  ((1 - t) ^ (m - 1) - 1) / t

private lemma integrableOn_one_sub_rpow_Ioc {m : ℝ} (hm : 0 < m) :
    IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (m - 1)) (Set.Ioc 0 1) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  simpa only [sub_self, sub_zero] using
    ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
      (by linarith : -1 < m - 1)).comp_sub_left 1).symm

private lemma integrableOn_nearlyCosRemainderKernel {m : ℝ} (hm : 0 < m) :
    IntegrableOn (nearlyCosRemainderKernel m) (Set.Ioc 0 1) := by
  have hmeas : Measurable (nearlyCosRemainderKernel m) :=
    (((measurable_const.sub measurable_id).pow_const (m - 1)).sub measurable_const).div
      measurable_id
  have hleft : IntegrableOn (nearlyCosRemainderKernel m) (Set.Ioc 0 (1 / 2)) := by
    let f : ℝ → ℝ := fun t ↦ (1 - t) ^ (m - 1)
    let f' : ℝ → ℝ := fun t ↦ -(m - 1) * (1 - t) ^ (m - 2)
    have hcont : ContinuousOn f' (Set.Icc 0 (1 / 2)) :=
      continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop) fun t ht ↦
        Or.inl (by linarith [ht.2]))
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hC0 : 0 ≤ C := (norm_nonneg (f' 0)).trans (hC 0 (by norm_num))
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
        HasDerivWithinAt f (f' t) (Set.Icc 0 (1 / 2)) t := fun t ht ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      exact (((Real.hasDerivAt_rpow_const (p := m - 1)
        (Or.inl (by linarith [ht.2]))).comp t h1).congr_deriv
        (by dsimp only [f']; ring_nf)).hasDerivWithinAt
    have hmvt :=
      norm_image_sub_le_of_norm_deriv_le_segment' hderiv fun t ht ↦ hC t ⟨ht.1, ht.2.le⟩
    refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hmt := hmvt t ⟨ht.1.le, ht.2⟩
    simp only [f, sub_zero, Real.one_rpow, Real.norm_eq_abs] at hmt
    rw [nearlyCosRemainderKernel, Real.norm_eq_abs, abs_div, abs_of_pos ht.1]
    exact (div_le_iff₀ ht.1).mpr hmt
  have hright : IntegrableOn (nearlyCosRemainderKernel m) (Set.Ioc (1 / 2) 1) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ 2 * ((1 - t) ^ (m - 1) + 1)) (Set.Ioc (1 / 2) 1) :=
      (((integrableOn_one_sub_rpow_Ioc hm).mono_set
        (Set.Ioc_subset_Ioc_left (by norm_num))).add
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))).const_mul 2
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hinv : t⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith [ht.1]) (by norm_num)]; linarith [ht.1]
    have h1t : 0 ≤ (1 - t) ^ (m - 1) := Real.rpow_nonneg (sub_nonneg.mpr ht.2) _
    rw [Real.norm_eq_abs, nearlyCosRemainderKernel, abs_div,
      abs_of_pos (by linarith [ht.1] : 0 < t), div_eq_mul_inv, mul_comm]
    exact mul_le_mul hinv ((abs_sub _ _).trans (by rw [abs_of_nonneg h1t, abs_one]))
      (abs_nonneg _) (by positivity)
  exact (hleft.union hright).mono_set fun t ht ↦
    (le_or_gt t (1 / 2)).imp (fun h ↦ ⟨ht.1, h⟩) (fun h ↦ ⟨h, ht.2⟩)

private lemma integral_nearlyCos_symm_eq {m R : ℝ} (hm : 0 < m) :
    ∫ x in (-R)..R, nearlyCos m x =
      2 * m * ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) * Real.sin (R * t) / t := by
  let F : ℝ → ℝ → ℝ := fun x t ↦ (1 - t) ^ (m - 1) * Real.cos (x * t)
  have hF_meas : Measurable (Function.uncurry F) :=
    ((measurable_const.sub measurable_snd).pow_const (m - 1)).mul
      (Real.continuous_cos.measurable.comp (measurable_fst.mul measurable_snd))
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Set.uIoc (-R) R)).prod (volume.restrict (Set.Ioc 0 1))) := by
    have hmaj : Integrable (Function.uncurry fun (_ : ℝ) (t : ℝ) ↦ (1 : ℝ) * (1 - t) ^ (m - 1))
        ((volume.restrict (Set.uIoc (-R) R)).prod (volume.restrict (Set.Ioc 0 1))) :=
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)).mul_prod
        (integrableOn_one_sub_rpow_Ioc hm)
    refine hmaj.mono' hF_meas.aestronglyMeasurable ?_
    rw [MeasureTheory.Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_uIoc.prod measurableSet_Ioc)] with p hp
    have h1t : 0 ≤ (1 - p.2) ^ (m - 1) := Real.rpow_nonneg (sub_nonneg.mpr hp.2.2) _
    simp only [Function.uncurry_def, F]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1t, one_mul]
    exact mul_le_of_le_one_right h1t (Real.abs_cos_le_one _)
  have hinner : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ∫ x in (-R)..R, F x t = 2 * ((1 - t) ^ (m - 1) * Real.sin (R * t) / t) := fun t ht ↦ by
    have hd : ∀ x ∈ Set.uIcc (-R) R,
        HasDerivAt (fun u : ℝ ↦ (1 - t) ^ (m - 1) * (Real.sin (t * u) / t)) (F x t) x :=
      fun x _ ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ t * u) t x := by
          simpa using (hasDerivAt_id x).const_mul t
        have hsin : HasDerivAt (fun u : ℝ ↦ Real.sin (t * u) / t) (Real.cos (t * x)) x :=
          (((Real.hasDerivAt_sin (t * x)).comp x h1).div_const t).congr_deriv
            (by field_simp [ht.1.ne'])
        simpa [F, mul_comm x t] using hsin.const_mul ((1 - t) ^ (m - 1))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Continuous.intervalIntegrable (by fun_prop : Continuous fun x ↦ F x t)) (-R) R)]
    rw [mul_neg, Real.sin_neg, mul_comm t R]; ring
  calc ∫ x in (-R)..R, nearlyCos m x
      = ∫ x in (-R)..R, m * ∫ t in (0 : ℝ)..1, F x t :=
        intervalIntegral.integral_congr fun x _ ↦ nearlyCos_eq_integral hm x
    _ = m * ∫ x in (-R)..R, ∫ t in Set.Ioc (0 : ℝ) 1, F x t := by
        simp_rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul]
    _ = m * ∫ t in Set.Ioc (0 : ℝ) 1, ∫ x in (-R)..R, F x t := by
        rw [MeasureTheory.intervalIntegral_integral_swap (a := -R) (b := R) hF_int]
    _ = m * ∫ t in Set.Ioc (0 : ℝ) 1, 2 * ((1 - t) ^ (m - 1) * Real.sin (R * t) / t) := by
        congr 1; exact setIntegral_congr_fun measurableSet_Ioc hinner
    _ = 2 * m * ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) * Real.sin (R * t) / t := by
        rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_const_mul]; ring

private lemma tendsto_integral_remainder_mul_sin_atTop {m : ℝ} (hm : 0 < m) :
    Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..1, nearlyCosRemainderKernel m t * Real.sin (R * t))
      atTop (𝓝 0) := by
  let G : ℝ → ℂ := fun t ↦ ((Set.indicator (Set.Ioc 0 1) (nearlyCosRemainderKernel m) t : ℝ) : ℂ)
  have hG_int : Integrable G := Complex.ofRealCLM.integrable_comp
    ((integrableOn_nearlyCosRemainderKernel hm).integrable_indicator measurableSet_Ioc)
  have hneg : Tendsto (fun R : ℝ ↦ -R / (2 * Real.pi)) atTop (cocompact ℝ) :=
    ((tendsto_neg_atTop_atBot.comp tendsto_id).atBot_div_const (by positivity)).mono_right
      (le_sup_left.trans atBot_atTop_le_cocompact)
  have him : Tendsto
      (fun R : ℝ ↦ (∫ v : ℝ, Real.fourierChar (-(v * (-R / (2 * Real.pi)))) • G v).im)
      atTop (𝓝 0) := by
    simpa only [Complex.zero_im, Function.comp_def] using
      (Complex.continuous_im.tendsto 0).comp
        ((Real.tendsto_integral_exp_smul_cocompact G).comp hneg)
  refine him.congr fun R ↦ ?_
  have hint_c :
      Integrable (fun v : ℝ ↦ Real.fourierChar (-(v * (-R / (2 * Real.pi)))) • G v) := by
    refine hG_int.norm.mono' ?_ (.of_forall fun v ↦ by
      rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul])
    have hcont : Continuous
        (fun v : ℝ ↦ (Real.fourierChar (-(v * (-R / (2 * Real.pi)))) : ℂ)) := by
      simp only [Real.fourierChar_apply]; fun_prop
    exact hcont.aestronglyMeasurable.mul hG_int.aestronglyMeasurable
  rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_c,
    intervalIntegral.integral_of_le zero_le_one,
    ← MeasureTheory.integral_indicator measurableSet_Ioc]
  refine MeasureTheory.integral_congr_ae (.of_forall fun v ↦ ?_)
  dsimp only [Complex.imCLM_apply, G]
  rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
    show 2 * Real.pi * -(v * (-R / (2 * Real.pi))) = R * v by field_simp [Real.pi_ne_zero],
    Complex.exp_ofReal_mul_I, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  by_cases hv : v ∈ Set.Ioc (0 : ℝ) 1 <;> simp [hv, mul_comm]

/-- **Normalizability integral (Eqs 6–7)**: for every `0 < m`, the symmetric truncated integrals
`∫ x in (-R)..R, nearlyCos m x` converge to `m * π` as `R → +∞`. -/
theorem tendsto_integral_nearlyCos_atTop {m : ℝ} (hm : 0 < m) :
    Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, nearlyCos m x) atTop (𝓝 (m * Real.pi)) := by
  have hsin : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..1, Real.sin (R * t) / t)
      atTop (𝓝 (Real.pi / 2)) := by
    refine TauCeti.Contour.tendsto_integral_sin_div_atTop.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hc := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (fun u : ℝ ↦ Real.sin u / u) hR.ne'
    rw [mul_zero, mul_one] at hc
    rw [show (fun t : ℝ ↦ Real.sin (R * t) / t) =
        fun t : ℝ ↦ R * (Real.sin (R * t) / (R * t)) from funext fun t ↦ by
        field_simp [hR.ne'], intervalIntegral.integral_const_mul, hc, smul_eq_mul,
      mul_inv_cancel_left₀ hR.ne']
  have hcomb : Tendsto (fun R : ℝ ↦ 2 * m *
      ((∫ t in (0 : ℝ)..1, Real.sin (R * t) / t) +
        ∫ t in (0 : ℝ)..1, nearlyCosRemainderKernel m t * Real.sin (R * t)))
      atTop (𝓝 (m * Real.pi)) := by
    simpa [add_zero, show 2 * m * (Real.pi / 2) = m * Real.pi by ring] using
      (hsin.add (tendsto_integral_remainder_mul_sin_atTop hm)).const_mul (2 * m)
  refine hcomb.congr fun R ↦ ?_
  rw [integral_nearlyCos_symm_eq hm]
  congr 1
  have h1 : IntervalIntegrable (fun t : ℝ ↦ Real.sin (R * t) / t) volume 0 1 := by
    refine (intervalIntegrable_const (c := |R|)).mono_fun ?_ (.of_forall fun t ↦ ?_)
    · exact ((Real.continuous_sin.measurable.comp (measurable_const.mul measurable_id)).div
        measurable_id).aestronglyMeasurable
    · dsimp only
      simp only [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg R)]
      rcases eq_or_ne t 0 with rfl | ht
      · simp
      · rw [abs_div, div_le_iff₀ (abs_pos.mpr ht)]
        exact Real.abs_sin_le_abs.trans_eq (abs_mul R t)
  have h2 : IntervalIntegrable (fun t : ℝ ↦ nearlyCosRemainderKernel m t * Real.sin (R * t))
      volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hmeas : Measurable (fun t : ℝ ↦ nearlyCosRemainderKernel m t * Real.sin (R * t)) :=
      ((((measurable_const.sub measurable_id).pow_const (m - 1)).sub measurable_const).div
        measurable_id).mul
        (Real.continuous_sin.measurable.comp (measurable_const.mul measurable_id))
    refine Integrable.mono (integrableOn_nearlyCosRemainderKernel hm)
      hmeas.aestronglyMeasurable (.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  rw [← intervalIntegral.integral_add h1 h2, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  rw [nearlyCosRemainderKernel]; field_simp [ht.1.ne']; ring

/-- Lebesgue integrability of `nearlyCos m` on `ℝ` for `1 < m`. -/
theorem integrable_nearlyCos_of_one_lt {m : ℝ} (hm : 1 < m) :
    Integrable (nearlyCos m) := by
  obtain ⟨C, hC, hbd⟩ := abs_nearlyCos_le_of_one_lt hm
  have hdom : Integrable (fun x : ℝ ↦ C * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(min m 2) / 2)) :=
    (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (r := min m 2)
      (by simpa using lt_min hm (by norm_num : (1 : ℝ) < 2))).const_mul C
  refine hdom.mono' (continuous_nearlyCos fun k hk ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  have h1x : 0 < 1 + |x| := by positivity
  have hsq : 1 + ‖x‖ ^ 2 ≤ (1 + |x|) ^ 2 := by
    rw [Real.norm_eq_abs]; nlinarith [abs_nonneg x]
  have hrpow := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + ‖x‖ ^ 2) hsq
    (by linarith [lt_min hm (by norm_num : (1 : ℝ) < 2)] : -(min m 2) / 2 ≤ 0)
  rw [← Real.rpow_natCast (1 + |x|) 2, ← Real.rpow_mul h1x.le,
    show ((2 : ℕ) : ℝ) * (-(min m 2) / 2) = -min m 2 by push_cast; ring] at hrpow
  rw [Real.norm_eq_abs]
  exact (hbd x).trans (mul_le_mul_of_nonneg_left hrpow hC.le)

/-- Global Lebesgue integral `∫ x : ℝ, nearlyCos m x = m * π` for `1 < m`. -/
theorem integral_nearlyCos_of_one_lt {m : ℝ} (hm : 1 < m) :
    ∫ x : ℝ, nearlyCos m x = m * Real.pi :=
  tendsto_nhds_unique
    (MeasureTheory.intervalIntegral_tendsto_integral (integrable_nearlyCos_of_one_lt hm)
      tendsto_neg_atTop_atBot tendsto_id)
    (tendsto_integral_nearlyCos_atTop (by linarith))

/-- Figure 1 specialization (`m = 1 / 2`): `∫ x in (-R)..R, nearlyCos (1 / 2) x → π / 2`. -/
theorem tendsto_integral_nearlyCos_half :
    Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, nearlyCos (1 / 2) x) atTop
      (𝓝 ((1 / 2 : ℝ) * Real.pi)) :=
  tendsto_integral_nearlyCos_atTop (by norm_num)

/-- Figure 1 specialization (`m = 3`): `∫ x : ℝ, nearlyCos 3 x = 3 * π`. -/
theorem integral_nearlyCos_three :
    ∫ x : ℝ, nearlyCos 3 x = 3 * Real.pi :=
  integral_nearlyCos_of_one_lt (by norm_num)

/-! ### 3. Borel–Laplace Integral, First Derivative, Eq (10) Erratum, Eq (11), and Figure 3 -/

/-- Borel–Laplace exponential series kernel
`∑' r : ℕ, (-1) ^ r * (s * x ^ 2) ^ r / (r! * (1 + m)_{2r})`. -/
def nearlyCosBorelKernel (m s x : ℝ) : ℝ :=
  ∑' r : ℕ, (-1 : ℝ) ^ r * (s * x ^ 2) ^ r /
    ((r ! : ℝ) * (ascPochhammer ℝ (2 * r)).eval (1 + m))

/-- Defining series formula for `nearlyCosBorelKernel`. -/
theorem nearlyCosBorelKernel_def (m s x : ℝ) :
    nearlyCosBorelKernel m s x =
      ∑' r : ℕ, (-1 : ℝ) ^ r * (s * x ^ 2) ^ r /
        ((r ! : ℝ) * (ascPochhammer ℝ (2 * r)).eval (1 + m)) := by rfl

private lemma summable_norm_nearlyCosBorelKernel {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0)
    (s x : ℝ) :
    Summable fun r : ℕ ↦ ‖(-1 : ℝ) ^ r * (s * x ^ 2) ^ r /
      ((r ! : ℝ) * (ascPochhammer ℝ (2 * r)).eval (1 + m))‖ := by
  obtain ⟨N, C, _, hbd⟩ := exists_ascPochhammer_two_mul_inv_bound hm
  have hmaj : Summable fun r : ℕ ↦ C * ((|s| * x ^ 2) ^ r / (r ! : ℝ)) :=
    (Real.summable_pow_div_factorial (|s| * x ^ 2)).mul_left C
  rw [← summable_nat_add_iff N] at hmaj ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_) hmaj
  have hfac : (1 : ℝ) ≤ ((r + N)! : ℝ) := by exact_mod_cast Nat.factorial_pos (r + N)
  have hle : |(ascPochhammer ℝ (2 * (r + N))).eval (m + 1)|⁻¹ ≤ C / ((r + N)! : ℝ) :=
    hbd (r + N) (by omega)
  rw [add_comm 1 m, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_pow, abs_mul, abs_of_nonneg (sq_nonneg x), abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((r + N)! : ℝ)), div_eq_mul_inv, mul_inv]
  calc (|s| * x ^ 2) ^ (r + N) *
        (((r + N)! : ℝ)⁻¹ * |(ascPochhammer ℝ (2 * (r + N))).eval (m + 1)|⁻¹)
      ≤ (|s| * x ^ 2) ^ (r + N) * (1 * (C / ((r + N)! : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (inv_le_one_of_one_le₀ hfac) hle (by positivity) (by positivity))
          (by positivity)
    _ = C * ((|s| * x ^ 2) ^ (r + N) / ((r + N)! : ℝ)) := by ring

/-- Convergent series witness for `nearlyCosBorelKernel`. -/
theorem hasSum_nearlyCosBorelKernel {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) (s x : ℝ) :
    HasSum
      (fun r : ℕ ↦ (-1 : ℝ) ^ r * (s * x ^ 2) ^ r /
        ((r ! : ℝ) * (ascPochhammer ℝ (2 * r)).eval (1 + m)))
      (nearlyCosBorelKernel m s x) :=
  (summable_norm_nearlyCosBorelKernel hm s x).of_norm.hasSum

/-- **Borel–Laplace integral representation (Eq 8)**:
`cos_m(x) = ∫ s in Ioi 0, exp(-s) * nearlyCosBorelKernel m s x`. -/
theorem nearlyCos_eq_borel_integral {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) (x : ℝ) :
    nearlyCos m x = ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * nearlyCosBorelKernel m s x := by
  let F : ℕ → ℝ → ℝ := fun r s ↦
    Real.exp (-s) * ((-1 : ℝ) ^ r * (s * x ^ 2) ^ r /
      ((r ! : ℝ) * (ascPochhammer ℝ (2 * r)).eval (1 + m)))
  have hGamma : ∀ r : ℕ, ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * s ^ r = (r ! : ℝ) := fun r ↦ by
    have hg := Real.Gamma_eq_integral (s := (r : ℝ) + 1) (by positivity)
    rw [Real.Gamma_nat_eq_factorial] at hg
    rw [hg]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
      rw [add_sub_cancel_right, Real.rpow_natCast]
  have hGamma_int : ∀ r : ℕ, IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * s ^ r) (Set.Ioi 0) :=
    fun r ↦ (Real.GammaIntegral_convergent (s := (r : ℝ) + 1) (by positivity)).congr_fun
      (fun s _ ↦ by dsimp only; rw [add_sub_cancel_right, Real.rpow_natCast]) measurableSet_Ioi
  have hF_split : ∀ r : ℕ, F r = fun s ↦ ((-1 : ℝ) ^ r * (x ^ 2) ^ r /
      ((r ! : ℝ) * (ascPochhammer ℝ (2 * r)).eval (1 + m))) * (Real.exp (-s) * s ^ r) := by
    intro r; ext s; dsimp only [F]; rw [mul_pow]; ring
  have hF_int : ∀ r : ℕ, Integrable (F r) (volume.restrict (Set.Ioi 0)) := fun r ↦ by
    rw [hF_split r]; exact (hGamma_int r).const_mul _
  have hF_sum : Summable fun r : ℕ ↦ ∫ s in Set.Ioi (0 : ℝ), ‖F r s‖ := by
    obtain ⟨N, C, _, hbd⟩ := exists_ascPochhammer_two_mul_inv_bound hm
    have hmaj : Summable fun r : ℕ ↦ C * ((x ^ 2) ^ r / (r ! : ℝ)) :=
      (Real.summable_pow_div_factorial (x ^ 2)).mul_left C
    rw [← summable_nat_add_iff N] at hmaj ⊢
    refine Summable.of_nonneg_of_le (fun _ ↦ setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
      norm_nonneg _) (fun r ↦ ?_) hmaj
    have hint_eq : ∫ s in Set.Ioi (0 : ℝ), ‖F (r + N) s‖ = (x ^ 2) ^ (r + N) / ((r + N)! : ℝ) *
        |(ascPochhammer ℝ (2 * (r + N))).eval (m + 1)|⁻¹ *
          ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * s ^ (r + N) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul, mul_pow, abs_mul,
        abs_of_nonneg (pow_nonneg hs.le _), abs_of_nonneg (pow_nonneg (sq_nonneg x) _),
        abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((r + N)! : ℝ)), add_comm 1 m,
        div_eq_mul_inv, mul_inv]
      ring
    rw [hint_eq, hGamma (r + N)]
    have hfac : ((r + N)! : ℝ) ≠ 0 := by positivity
    calc (x ^ 2) ^ (r + N) / ((r + N)! : ℝ) *
          |(ascPochhammer ℝ (2 * (r + N))).eval (m + 1)|⁻¹ * ((r + N)! : ℝ)
        = (x ^ 2) ^ (r + N) * |(ascPochhammer ℝ (2 * (r + N))).eval (m + 1)|⁻¹ := by
          field_simp [hfac]
      _ ≤ (x ^ 2) ^ (r + N) * (C / ((r + N)! : ℝ)) :=
          mul_le_mul_of_nonneg_left (hbd (r + N) (by omega)) (by positivity)
      _ = C * ((x ^ 2) ^ (r + N) / ((r + N)! : ℝ)) := by ring
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hpt : ∫ s in Set.Ioi (0 : ℝ), ∑' r : ℕ, F r s =
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * nearlyCosBorelKernel m s x :=
    setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
      rw [nearlyCosBorelKernel_def, ← tsum_mul_left]
  rw [← hpt, ← htsum]
  refine ((hasSum_nearlyCos hm x).congr_fun fun r ↦ ?_).tsum_eq.symm
  rw [hF_split r, MeasureTheory.integral_const_mul, hGamma r, ← pow_mul, add_comm 1 m]
  field_simp [Nat.cast_ne_zero.mpr r.factorial_ne_zero]

/-- **First-derivative Gamma-series formula (Eq 9)**:
`deriv (nearlyCos m) x = -2 * Γ(m + 1) * ∑' r, (-1)^r * (r + 1) / Γ(m + 2r + 3) * x^(2r + 1)`. -/
theorem deriv_nearlyCos_eq_gamma_tsum {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) (x : ℝ) :
    deriv (nearlyCos m) x =
      -2 * Real.Gamma (m + 1) *
        ∑' r : ℕ, (-1 : ℝ) ^ r * ((r : ℝ) + 1) / Real.Gamma (m + 2 * (r : ℝ) + 3) *
          x ^ (2 * r + 1) := by
  have hm' : ∀ k : ℕ, m + 1 ≠ -(k : ℝ) := fun k hk ↦ hm k (by linear_combination hk)
  have hG : Real.Gamma (m + 1) ≠ 0 := Real.Gamma_ne_zero hm'
  have hsum := hasSum_deriv_nearlyCos hm x
  have heq : (fun r : ℕ ↦ (-1 : ℝ) ^ (r + 1) * (2 * ((r : ℝ) + 1)) /
        (ascPochhammer ℝ (2 * r + 2)).eval (m + 1) * x ^ (2 * r + 1)) =
      fun r : ℕ ↦ (-2 * Real.Gamma (m + 1)) *
        ((-1 : ℝ) ^ r * ((r : ℝ) + 1) / Real.Gamma (m + 2 * (r : ℝ) + 3) * x ^ (2 * r + 1)) := by
    ext r
    have hpoch : (ascPochhammer ℝ (2 * r + 2)).eval (m + 1) =
        Real.Gamma (m + 2 * (r : ℝ) + 3) / Real.Gamma (m + 1) := by
      rw [← Real.Gamma_add_nat_div_Gamma_eq (n := 2 * r + 2) (m + 1) hm']; push_cast; ring_nf
    rw [hpoch, pow_succ (-1 : ℝ) r]
    have hGr : Real.Gamma (m + 2 * (r : ℝ) + 3) ≠ 0 :=
      Real.Gamma_ne_zero fun k hk ↦ hm (k + 2 * r + 2) (by push_cast; linear_combination hk)
    field_simp [hG, hGr]
  rw [heq] at hsum
  have hc0 : -2 * Real.Gamma (m + 1) ≠ 0 := by simp [hG]
  have hsum' := hsum.mul_left (-2 * Real.Gamma (m + 1))⁻¹
  simp only [← mul_assoc, inv_mul_cancel₀ hc0, one_mul] at hsum'
  rw [hsum'.tsum_eq, mul_inv_cancel_left₀ hc0]

/-- Literal RHS of Equation `\label{GrindEQ__10_}` (`main.tex:239`), containing the shifted
Pochhammer denominator `(m + 1)_{2r + 2}` and trailing `nearlyCos m x` factor. -/
def eq10LiteralRHS (m x : ℝ) : ℝ :=
  ∑' r : ℕ, (-1 : ℝ) ^ r / (ascPochhammer ℝ (2 * r + 2)).eval (m + 1) * x ^ (2 * r + 1) *
    nearlyCos m x

/-- Defining formula for `eq10LiteralRHS`. -/
theorem eq10LiteralRHS_def (m x : ℝ) :
    eq10LiteralRHS m x =
      ∑' r : ℕ, (-1 : ℝ) ^ r / (ascPochhammer ℝ (2 * r + 2)).eval (m + 1) * x ^ (2 * r + 1) *
        nearlyCos m x := by rfl

/-- Reduction of `eq10LiteralRHS m x` to `(1 / (m + 1)) * nearlySin (m + 1) x * nearlyCos m x`. -/
theorem eq10LiteralRHS_eq (m x : ℝ) :
    eq10LiteralRHS m x = 1 / (m + 1) * nearlySin (m + 1) x * nearlyCos m x := by
  rw [eq10LiteralRHS_def, nearlySin_def, ← tsum_mul_left, ← tsum_mul_right]
  refine tsum_congr fun r ↦ ?_
  rw [ascPochhammer_eval_succ_left' (2 * r + 1) (m + 1)]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- First derivative of `nearlySin m` at `0` is `1 / (m + 1)`. -/
theorem deriv_nearlySin_zero_arg {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) :
    deriv (nearlySin m) 0 = 1 / (m + 1) := by
  have hd := hasDerivAt_nearlySin hm 0
  rw [nearlyCos_zero_arg, zero_div, zero_mul, add_zero, mul_one] at hd
  exact hd.deriv

/-- First derivative of `eq10LiteralRHS m` at `0` is `1 / ((m + 1) * (m + 2))`. -/
theorem deriv_eq10LiteralRHS_zero {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) :
    deriv (eq10LiteralRHS m) 0 = 1 / ((m + 1) * (m + 2)) := by
  have hm1 : ∀ k : ℕ, (m + 1) + 1 + (k : ℝ) ≠ 0 := fun k h ↦
    hm (k + 1) (by push_cast; linear_combination h)
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 / (m + 1) * nearlySin (m + 1) x)
      (1 / (m + 1) * (1 / (m + 2))) 0 := by
    have hs := (hasDerivAt_nearlySin hm1 0).const_mul (1 / (m + 1))
    rw [nearlyCos_zero_arg, zero_div, zero_mul, add_zero, mul_one,
      show m + 1 + 1 = m + 2 by ring] at hs
    exact hs
  have h2 : HasDerivAt (nearlyCos m) (deriv (nearlyCos m) 0) 0 :=
    ((contDiff_nearlyCos hm).differentiable (by simp) 0).hasDerivAt
  have hprod := (h1.mul h2).congr_deriv (by rw [nearlySin_zero_arg, nearlyCos_zero_arg])
  rw [show eq10LiteralRHS m = (fun x : ℝ ↦ 1 / (m + 1) * nearlySin (m + 1) x) * nearlyCos m from
    funext (eq10LiteralRHS_eq m)]
  simpa [div_mul_div_comm, mul_comm] using hprod.deriv

/-- General disproof of `\label{GrindEQ__10_}`:
`deriv (nearlySin m) 0 ≠ deriv (eq10LiteralRHS m) 0` for every valid parameter `m`. -/
theorem deriv_nearlySin_zero_ne_deriv_eq10LiteralRHS_zero {m : ℝ}
    (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) :
    deriv (nearlySin m) 0 ≠ deriv (eq10LiteralRHS m) 0 := by
  rw [deriv_nearlySin_zero_arg hm, deriv_eq10LiteralRHS_zero hm]
  have hm1 : m + 1 ≠ 0 := by simpa using hm 0
  have hm2 : m + 2 ≠ 0 := fun h ↦ hm 1 (by push_cast; linear_combination h)
  intro h
  have hmul := congrArg (· * ((m + 1) * (m + 2))) h
  field_simp [hm1, hm2] at hmul
  exact hm1 (by linarith)

/-- Explicit counterexample at `m = 0` for `\label{GrindEQ__10_}`:
`deriv (nearlySin 0) 0 ≠ deriv (eq10LiteralRHS 0) 0` (`1 ≠ 1 / 2`). -/
theorem eq10_literal_disproof :
    deriv (nearlySin 0) 0 ≠ deriv (eq10LiteralRHS 0) 0 :=
  deriv_nearlySin_zero_ne_deriv_eq10LiteralRHS_zero fun k hk ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Function-level disproof of `\label{GrindEQ__10_}` at `m = 0`:
`nearlySin 0 ≠ eq10LiteralRHS 0`. -/
theorem nearlySin_zero_ne_eq10LiteralRHS_zero :
    nearlySin 0 ≠ eq10LiteralRHS 0 := fun h ↦
  eq10_literal_disproof (by rw [h])

/-- Pointwise counterexample at `m = 0, x = 1` for `\label{GrindEQ__10_}`:
`nearlySin 0 1 ≠ eq10LiteralRHS 0 1`. -/
theorem nearlySin_zero_one_ne_eq10LiteralRHS_zero_one :
    nearlySin 0 1 ≠ eq10LiteralRHS 0 1 := by
  rw [eq10LiteralRHS_eq, nearlySin_zero_param, nearlyCos_zero_param, zero_add, one_div_one,
    one_mul]
  have hsin : (5 / 6 : ℝ) < Real.sin 1 := by linarith [Real.sin_gt_sub_cube one_pos]
  have hcos_sq : Real.cos 1 ^ 2 < (5 / 6 : ℝ) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq 1]
  have hcos : |Real.cos 1| < 5 / 6 := abs_lt.mpr (abs_lt_of_sq_lt_sq' hcos_sq (by norm_num))
  have hbd : |nearlySin 1 1 * Real.cos 1| < 5 / 6 := by
    rw [abs_mul]
    calc |nearlySin 1 1| * |Real.cos 1|
        ≤ 1 * |Real.cos 1| := mul_le_mul_of_nonneg_right (abs_nearlySin_le_one one_pos 1)
          (abs_nonneg _)
      _ < 5 / 6 := by linarith
  exact ((lt_of_le_of_lt (le_abs_self _) hbd).trans hsin).ne'

/-- Repaired umbral series for `\label{GrindEQ__10_}`: applying `umbralChiEGF m` to
`∑ r ∈ Finset.range N, ((-1)^r * x^(2r + 1)) • X^(2r + 1)` converges to `nearlySin m x`. -/
theorem tendsto_umbralPair_umbralChiEGF_nearlySin {m : ℝ}
    (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) (x : ℝ) :
    Tendsto (fun N : ℕ ↦ PowerSeries.umbralPair (umbralChiEGF m)
        (∑ r ∈ Finset.range N,
          ((-1 : ℝ) ^ r * x ^ (2 * r + 1)) • (Polynomial.X ^ (2 * r + 1) : ℝ[X])))
      atTop (𝓝 (nearlySin m x)) := by
  have heq : ∀ N : ℕ, PowerSeries.umbralPair (umbralChiEGF m)
      (∑ r ∈ Finset.range N,
        ((-1 : ℝ) ^ r * x ^ (2 * r + 1)) • (Polynomial.X ^ (2 * r + 1) : ℝ[X])) =
      ∑ r ∈ Finset.range N,
        (-1 : ℝ) ^ r / (ascPochhammer ℝ (2 * r + 1)).eval (m + 1) * x ^ (2 * r + 1) := by
    intro N
    rw [PowerSeries.umbralPair_def, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, smul_eq_mul, ← PowerSeries.umbralPair_def,
      umbralPair_umbralChiEGF_X_pow, umbralChiCoeff_def]
    ring
  simp_rw [heq]
  exact (hasSum_nearlySin hm x).tendsto_sum_nat

/-- General non-proportionality (Eq 11): `deriv (nearlyCos m) ≠ fun x ↦ -nearlySin m x`
whenever `m ≠ 0` and `m + 1 ∉ -ℕ`. -/
theorem deriv_nearlyCos_ne_neg_nearlySin_of_ne_zero {m : ℝ}
    (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) (hm0 : m ≠ 0) :
    deriv (nearlyCos m) ≠ fun x ↦ -nearlySin m x := by
  intro heq
  have hm1 : m + 1 ≠ 0 := by simpa using hm 0
  have hm2 : m + 2 ≠ 0 := fun h ↦ hm 1 (by push_cast; linear_combination h)
  have hcos2 : iteratedDeriv 2 (nearlyCos m) 0 = -2 / ((m + 1) * (m + 2)) := by
    rw [nearlyCos_eq_ofScalarsSum hm, FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero _
      (by rw [radius_ofScalars_nearlyCosCoeff hm]; simp)]
    simp [nearlyCosCoeff, Nat.factorial_two, ascPochhammer_succ_eval, ascPochhammer_one]; ring
  have hsin1 : deriv (fun t : ℝ ↦ -nearlySin m t) 0 = -(1 / (m + 1)) := by
    have hs := (hasDerivAt_nearlySin hm 0).neg
    rw [nearlyCos_zero_arg, zero_div, zero_mul, add_zero, mul_one] at hs
    exact hs.deriv
  have hval : -2 / ((m + 1) * (m + 2)) = -(1 / (m + 1)) := by
    rw [← hcos2, iteratedDeriv_succ, iteratedDeriv_one, heq, hsin1]
  have hmul := congrArg (· * ((m + 1) * (m + 2))) hval
  field_simp [hm1, hm2] at hmul
  exact hm0 (by linarith)

/-- Equation `\label{GrindEQ__11_}` (`main.tex:246`): `deriv (nearlyCos m) ≠ -nearlySin m`
for all `0 < m`. -/
theorem deriv_nearlyCos_ne_neg_nearlySin {m : ℝ} (hm : 0 < m) :
    deriv (nearlyCos m) ≠ fun x ↦ -nearlySin m x :=
  deriv_nearlyCos_ne_neg_nearlySin_of_ne_zero
    (fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) hm.ne'

/-- Classical `m = 0` specialization contrasting `\label{GrindEQ__11_}` (Figure 2):
`deriv (nearlyCos 0) = fun x ↦ -nearlySin 0 x`. -/
theorem deriv_nearlyCos_zero_param :
    deriv (nearlyCos 0) = fun x ↦ -nearlySin 0 x := by
  ext x
  rw [show nearlyCos 0 = Real.cos from funext nearlyCos_zero_param,
    nearlySin_zero_param, Real.deriv_cos]

/-- Figure 3(a) trigonometric circle at `m = 0`: `nearlyCos 0 x ^ 2 + nearlySin 0 x ^ 2 = 1`. -/
theorem nearlyCos_zero_sq_add_nearlySin_zero_sq (x : ℝ) :
    nearlyCos 0 x ^ 2 + nearlySin 0 x ^ 2 = 1 := by
  rw [nearlyCos_zero_param, nearlySin_zero_param, Real.cos_sq_add_sin_sq]

/-! ### 4. Higher Derivatives via Operational Identity (Eqs 12–15) -/

/-- Operational Gaussian derivative identity (Eq 12; step toward Eqs 13–15) via
`Polynomial.twoVarHermite`:
`iteratedDeriv k (fun t ↦ exp(-a * t^2)) x = (-1)^k * H_k(2xa, -a) * exp(-a * x^2)`. -/
theorem iteratedDeriv_exp_neg_mul_sq (k : ℕ) (a x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ Real.exp (-a * t ^ 2)) x =
      (-1 : ℝ) ^ k * Polynomial.twoVarHermite k (2 * x * a) (-a) * Real.exp (-a * x ^ 2) := by
  rw [Real.iteratedDeriv_exp_mul_sq k (-a) x,
    show 2 * (-a) * x = -(2 * x * a) by ring, Polynomial.twoVarHermite_neg_left]

/-- Literal RHS of line 1 of Equation `\label{GrindEQ__14_}` (`main.tex:296`), containing an
extraneous `+ 1` inside the denominator `Gamma` argument. -/
def eq14Line1RHS (m : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * (k ! : ℝ) *
    ∑ l ∈ Finset.range (k / 2 + 1),
      (-1 : ℝ) ^ l * (2 * x) ^ (k - 2 * l) / (((k - 2 * l)! : ℝ) * (l ! : ℝ)) *
        ∑' r : ℕ, (-1 : ℝ) ^ r / (r ! : ℝ) *
          (x ^ (2 * r) * Real.Gamma (m + 1) * Real.Gamma ((k - l + r : ℕ) + 1) /
            Real.Gamma (1 + m + 2 * ((r : ℝ) + (k : ℝ)) - 2 * (l : ℝ) + 1))

/-- Defining formula for `eq14Line1RHS`. -/
theorem eq14Line1RHS_def (m : ℝ) (k : ℕ) (x : ℝ) :
    eq14Line1RHS m k x =
      (-1 : ℝ) ^ k * (k ! : ℝ) *
        ∑ l ∈ Finset.range (k / 2 + 1),
          (-1 : ℝ) ^ l * (2 * x) ^ (k - 2 * l) / (((k - 2 * l)! : ℝ) * (l ! : ℝ)) *
            ∑' r : ℕ, (-1 : ℝ) ^ r / (r ! : ℝ) *
              (x ^ (2 * r) * Real.Gamma (m + 1) * Real.Gamma ((k - l + r : ℕ) + 1) /
                Real.Gamma (1 + m + 2 * ((r : ℝ) + (k : ℝ)) - 2 * (l : ℝ) + 1)) := by rfl

/-- Literal RHS of line 2 of Equation `\label{GrindEQ__14_}` (`main.tex:297`), placing
`(1 + r)_{k - l}` in the denominator instead of the numerator. -/
def eq14Line2RHS (m : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * (k ! : ℝ) *
    ∑ l ∈ Finset.range (k / 2 + 1),
      (-1 : ℝ) ^ l * (2 * x) ^ (k - 2 * l) / (((k - 2 * l)! : ℝ) * (l ! : ℝ)) *
        ∑' r : ℕ, (-1 : ℝ) ^ r * x ^ (2 * r) /
          ((ascPochhammer ℝ (2 * r + 2 * (k - l))).eval (m + 1) *
            (ascPochhammer ℝ (k - l)).eval (1 + (r : ℝ)))

/-- Defining formula for `eq14Line2RHS`. -/
theorem eq14Line2RHS_def (m : ℝ) (k : ℕ) (x : ℝ) :
    eq14Line2RHS m k x =
      (-1 : ℝ) ^ k * (k ! : ℝ) *
        ∑ l ∈ Finset.range (k / 2 + 1),
          (-1 : ℝ) ^ l * (2 * x) ^ (k - 2 * l) / (((k - 2 * l)! : ℝ) * (l ! : ℝ)) *
            ∑' r : ℕ, (-1 : ℝ) ^ r * x ^ (2 * r) /
              ((ascPochhammer ℝ (2 * r + 2 * (k - l))).eval (m + 1) *
                (ascPochhammer ℝ (k - l)).eval (1 + (r : ℝ))) := by rfl

private lemma iteratedDeriv_cos_two_zero : iteratedDeriv 2 Real.cos 0 = -1 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv Real.cos = -Real.sin from _root_.funext fun x ↦ (Real.hasDerivAt_cos x).deriv,
    show deriv (-Real.sin) = -Real.cos from
      _root_.funext fun x ↦ (Real.hasDerivAt_sin x).neg.deriv]
  simp

private lemma iteratedDeriv_cos_four_zero : iteratedDeriv 4 Real.cos 0 = 1 := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    show deriv Real.cos = -Real.sin from _root_.funext fun x ↦ (Real.hasDerivAt_cos x).deriv,
    show deriv (-Real.sin) = -Real.cos from
      _root_.funext fun x ↦ (Real.hasDerivAt_sin x).neg.deriv,
    show deriv (-Real.cos) = Real.sin from _root_.funext fun x ↦ by simp,
    show deriv Real.sin = Real.cos from _root_.funext fun x ↦ (Real.hasDerivAt_sin x).deriv]
  simp

/-- Disproof of line 1 of `\label{GrindEQ__14_}` at `m = 0, k = 2, x = 0`:
`iteratedDeriv 2 (nearlyCos 0) 0 = -1 ≠ -1 / 3 = eq14Line1RHS 0 2 0`. -/
theorem eq14_line1_disproof :
    iteratedDeriv 2 (nearlyCos 0) 0 ≠ eq14Line1RHS 0 2 0 := by
  have hlhs : iteratedDeriv 2 (nearlyCos 0) 0 = -1 := by
    rw [show nearlyCos 0 = Real.cos from funext nearlyCos_zero_param, iteratedDeriv_cos_two_zero]
  have hrhs : eq14Line1RHS 0 2 0 = -1 / 3 := by
    rw [eq14Line1RHS_def, show (2 : ℕ) / 2 + 1 = 2 by norm_num, Finset.sum_range_succ,
      Finset.sum_range_one]
    have hl0 : (-1 : ℝ) ^ 0 * (2 * 0) ^ (2 - 2 * 0) / (((2 - 2 * 0)! : ℝ) * (0 ! : ℝ)) = 0 := by
      norm_num
    have htsum : (∑' r : ℕ, (-1 : ℝ) ^ r / (r ! : ℝ) *
        ((0 : ℝ) ^ (2 * r) * Real.Gamma (0 + 1) * Real.Gamma ((2 - 1 + r : ℕ) + 1) /
          Real.Gamma (1 + 0 + 2 * ((r : ℝ) + ((2 : ℕ) : ℝ)) - 2 * ((1 : ℕ) : ℝ) + 1))) =
        1 / 6 := by
      rw [tsum_eq_single 0]
      · have h21 : (2 - 1 + 0 : ℕ) = 1 := rfl
        rw [h21]
        push_cast
        have hg3 : Real.Gamma ((1 : ℝ) + 0 + 2 * (0 + 2) - 2 * 1 + 1) = (3 ! : ℝ) := by
          rw [show (1 : ℝ) + 0 + 2 * (0 + 2) - 2 * 1 + 1 = ((3 : ℕ) : ℝ) + 1 by norm_num,
            Real.Gamma_nat_eq_factorial]
        rw [show Real.Gamma ((0 : ℝ) + 1) = (0 ! : ℝ) from by simp,
          show Real.Gamma ((1 : ℝ) + 1) = (1 ! : ℝ) from by
            simpa using Real.Gamma_nat_eq_factorial 1,
          hg3]
        norm_num [Nat.factorial_succ]
      · intro r hr; simp [zero_pow (by omega : 2 * r ≠ 0)]
    rw [hl0, zero_mul, zero_add, htsum]
    norm_num
  rw [hlhs, hrhs]; norm_num

/-- Disproof of line 2 of `\label{GrindEQ__14_}` at `m = 0, k = 4, x = 0`:
`iteratedDeriv 4 (nearlyCos 0) 0 = 1 ≠ 1 / 4 = eq14Line2RHS 0 4 0`. -/
theorem eq14_line2_disproof :
    iteratedDeriv 4 (nearlyCos 0) 0 ≠ eq14Line2RHS 0 4 0 := by
  have hlhs : iteratedDeriv 4 (nearlyCos 0) 0 = 1 := by
    rw [show nearlyCos 0 = Real.cos from funext nearlyCos_zero_param, iteratedDeriv_cos_four_zero]
  have hrhs : eq14Line2RHS 0 4 0 = 1 / 4 := by
    rw [eq14Line2RHS_def, show (4 : ℕ) / 2 + 1 = 3 by norm_num, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    have htsum : (∑' r : ℕ, (-1 : ℝ) ^ r * (0 : ℝ) ^ (2 * r) /
        (((2 * r + 4)! : ℝ) * (ascPochhammer ℝ 2).eval (1 + (r : ℝ)))) = 1 / 48 := by
      rw [tsum_eq_single 0]
      · simp only [pow_zero, mul_zero, zero_add, mul_one, ascPochhammer_eval_one, Nat.cast_zero,
          add_zero]
        norm_num [Nat.factorial_succ]
      · intro r hr; simp [zero_pow (by omega : 2 * r ≠ 0)]
    simp [htsum]; norm_num
  rw [hlhs, hrhs]; norm_num

private lemma choose_two_mul_eq_sum (j k : ℕ) :
    (2 * j).choose k =
      ∑ l ∈ Finset.range (k / 2 + 1), 2 ^ (k - 2 * l) * (k - l).choose l * j.choose (k - l) := by
  have hpoly : ((1 : ℕ[X]) + X) ^ (2 * j) = (1 + X * (2 + X)) ^ j := by
    rw [pow_mul]; congr 1; ring
  have hlhs : (((1 : ℕ[X]) + X) ^ (2 * j)).coeff k = (2 * j).choose k := by
    rw [add_comm (1 : ℕ[X]) X, add_pow, ← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply, one_pow, mul_one, ← C_eq_natCast, mul_comm _ (C _),
      coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hk : k < 2 * j + 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro hk'; exact (hk' (Finset.mem_range.mpr hk)).elim
    · rw [Finset.sum_eq_zero]
      · exact (Nat.choose_eq_zero_of_lt (by omega)).symm
      · intro b hb; rw [Finset.mem_range] at hb; simp [show k ≠ b by omega]
  have hrhs : ((1 + X * ((2 : ℕ[X]) + X)) ^ j).coeff k =
      ∑ l ∈ Finset.range (k / 2 + 1),
        2 ^ (k - 2 * l) * (k - l).choose l * j.choose (k - l) := by
    rw [add_comm (1 : ℕ[X]) _, add_pow, ← Polynomial.lcoeff_apply, map_sum]
    have hinner : ∀ i : ℕ,
        (((X * ((2 : ℕ[X]) + X)) ^ i * (1 : ℕ[X]) ^ (j - i) * (j.choose i : ℕ[X])).coeff k) =
          ∑ l ∈ Finset.range (i + 1),
            if i + l = k then 2 ^ (i - l) * i.choose l * j.choose i else 0 := fun i ↦ by
      rw [one_pow, mul_one, mul_pow, add_comm (2 : ℕ[X]) X, add_pow, Finset.mul_sum,
        Finset.sum_mul, ← Polynomial.lcoeff_apply, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hterm : X ^ i * (X ^ l * (2 : ℕ[X]) ^ (i - l) * (i.choose l : ℕ[X])) *
          (j.choose i : ℕ[X]) =
          C (2 ^ (i - l) * i.choose l * j.choose i) * X ^ (i + l) := by
        rw [show (2 : ℕ[X]) = ((2 : ℕ) : ℕ[X]) by simp]
        simp only [← C_eq_natCast, Nat.cast_id, C_mul, map_pow]
        ring
      rw [Polynomial.lcoeff_apply, hterm, coeff_C_mul, coeff_X_pow]
      by_cases h : i + l = k
      · rw [h]; simp
      · simp [h, Ne.symm h]
    simp_rw [Polynomial.lcoeff_apply, hinner, Finset.sum_sigma']
    let S := (Finset.range (j + 1)).sigma (fun i ↦ Finset.range (i + 1))
    rw [show (∑ p ∈ S, if p.1 + p.2 = k then
        2 ^ (p.1 - p.2) * p.1.choose p.2 * j.choose p.1 else 0) =
        ∑ p ∈ S with p.1 + p.2 = k,
          2 ^ (p.1 - p.2) * p.1.choose p.2 * j.choose p.1 from (Finset.sum_filter _ _).symm]
    have hsplit : ∑ l ∈ Finset.range (k / 2 + 1),
          2 ^ (k - 2 * l) * (k - l).choose l * j.choose (k - l) =
        ∑ l ∈ Finset.range (k / 2 + 1) with k - l ≤ j,
          2 ^ (k - 2 * l) * (k - l).choose l * j.choose (k - l) := by
      symm
      refine Finset.sum_filter_of_ne fun l _ hne ↦ ?_
      by_contra hnot
      exact hne (by simp [Nat.choose_eq_zero_of_lt (not_le.mp hnot)])
    rw [hsplit]
    refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp
      rw [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, by omega⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_filter] at hp₁ hp₂; ext <;> [omega; exact heq_of_eq heq]
    · intro l hl
      rw [Finset.mem_filter, Finset.mem_range] at hl
      refine ⟨⟨k - l, l⟩, ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
      dsimp only
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro p hp
      rw [Finset.mem_filter] at hp
      rw [show p.1 = k - p.2 by omega, show k - p.2 - p.2 = k - 2 * p.2 by omega]
  exact hlhs.symm.trans ((congrArg (fun p : ℕ[X] ↦ p.coeff k) hpoly).trans hrhs)

/-- **Higher derivatives of `nearlyCos` (Eq 15, `main.tex:305-306`)**:
`iteratedDeriv k (nearlyCos m) x = (-1)^k * k! * ∑ l ≤ k/2, (-1)^l * (2x)^(k-2l) / ((k-2l)! l!)
* nearlyCosDerivAux m (k - l) x`. -/
theorem iteratedDeriv_nearlyCos_eq_sum {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0)
    (k : ℕ) (x : ℝ) :
    iteratedDeriv k (nearlyCos m) x =
      (-1 : ℝ) ^ k * (k ! : ℝ) *
        ∑ l ∈ Finset.range (k / 2 + 1),
          (-1 : ℝ) ^ l * (2 * x) ^ (k - 2 * l) / (((k - 2 * l)! : ℝ) * (l ! : ℝ)) *
            nearlyCosDerivAux m (k - l) x := by
  have hfps := hasFPowerSeriesOnBall_nearlyCos hm
  have hderiv := hfps.iteratedDeriv_eq_tsum_descFactorial_mul_pow (y := x) (by simp) k
  let F : ℕ → ℝ := fun j ↦
    ((2 * j).descFactorial k : ℝ) * ((-1 : ℝ) ^ j / (ascPochhammer ℝ (2 * j)).eval (m + 1)) *
      x ^ (2 * j - k)
  have hrad := radius_ofScalars_nearlyCosCoeff hm
  have hsum_all :
      Summable fun n : ℕ ↦ (n.descFactorial k : ℝ) * nearlyCosCoeff m n * x ^ (n - k) := by
    let p := FormalMultilinearSeries.ofScalars ℝ (nearlyCosCoeff m)
    have h1 := ContinuousMultilinearMap.hasSum_eval
      ((p.hasFPowerSeriesOnBall_changeOrigin k (by rw [hrad]; simp)).hasSum (y := x)
        (mem_eball_zero_iff.mpr (by rw [hrad]; simp))) fun _ ↦ (1 : ℝ)
    exact (((add_left_injective k).hasSum_iff fun n hn ↦ by
      simp [Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp fun h ↦ hn ⟨n - k,
        Nat.sub_add_cancel h⟩)]).mp ((h1.mul_left (k ! : ℝ)).congr_fun fun l ↦ by
      simp only [p, Function.comp_apply,
        FormalMultilinearSeries.changeOriginSeries_ofScalars_apply, add_comm l k,
        Nat.add_sub_cancel_left, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
        nsmul_eq_mul, smul_eq_mul, one_pow, mul_one]
      rw [Nat.choose_symm_add]; ring)).summable
  have hL : HasSum F (iteratedDeriv k (nearlyCos m) x) := by
    have he_summ : Summable fun j : ℕ ↦
        ((2 * j).descFactorial k : ℝ) * nearlyCosCoeff m (2 * j) * x ^ (2 * j - k) :=
      hsum_all.comp_injective fun _ _ h ↦ by omega
    have ho_summ : Summable fun j : ℕ ↦
        ((2 * j + 1).descFactorial k : ℝ) * nearlyCosCoeff m (2 * j + 1) *
          x ^ (2 * j + 1 - k) := by
      simp [nearlyCosCoeff, summable_zero]
    have ho_zero : (∑' j : ℕ, ((2 * j + 1).descFactorial k : ℝ) * nearlyCosCoeff m (2 * j + 1) *
        x ^ (2 * j + 1 - k)) = 0 := by simp [nearlyCosCoeff]
    rw [hderiv, ← tsum_even_add_odd
      (f := fun n : ℕ ↦ (n.descFactorial k : ℝ) * nearlyCosCoeff m n * x ^ (n - k))
      he_summ ho_summ, ho_zero, add_zero]
    exact he_summ.hasSum.congr_fun fun j ↦ by simp [F, nearlyCosCoeff]
  have hpiece : ∀ l ∈ Finset.range (k / 2 + 1),
      HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * (k ! : ℝ) *
        ((2 ^ (k - 2 * l) * (k - l).choose l * j.choose (k - l) : ℕ) : ℝ) /
        (ascPochhammer ℝ (2 * j)).eval (m + 1) * x ^ (2 * j - k))
        ((-1 : ℝ) ^ k * (k ! : ℝ) *
          ((-1 : ℝ) ^ l * (2 * x) ^ (k - 2 * l) / (((k - 2 * l)! : ℝ) * (l ! : ℝ)) *
            nearlyCosDerivAux m (k - l) x)) := by
    intro l hl
    rw [Finset.mem_range] at hl
    have hs := (hasSum_nearlyCosDerivAux hm (k - l) x).mul_left
      ((-1 : ℝ) ^ k * (k ! : ℝ) *
        ((-1 : ℝ) ^ l * (2 * x) ^ (k - 2 * l) / (((k - 2 * l)! : ℝ) * (l ! : ℝ))))
    rw [show ((-1 : ℝ) ^ k * (k ! : ℝ) *
          ((-1 : ℝ) ^ l * (2 * x) ^ (k - 2 * l) / (((k - 2 * l)! : ℝ) * (l ! : ℝ)))) *
          nearlyCosDerivAux m (k - l) x =
        (-1 : ℝ) ^ k * (k ! : ℝ) *
          ((-1 : ℝ) ^ l * (2 * x) ^ (k - 2 * l) / (((k - 2 * l)! : ℝ) * (l ! : ℝ)) *
            nearlyCosDerivAux m (k - l) x) by ring] at hs
    refine ((add_left_injective (k - l)).hasSum_iff fun j hj ↦ ?_).mp ?_
    · simp [Nat.choose_eq_zero_of_lt (not_le.mp fun h ↦ hj ⟨j - (k - l), Nat.sub_add_cancel h⟩)]
    · refine hs.congr_fun fun r ↦ ?_
      dsimp only [Function.comp_apply]
      have hfac1 : (k - l).choose l * ((k - 2 * l)! * l !) = (k - l)! := by
        have h := Nat.choose_mul_factorial_mul_factorial (show l ≤ k - l by omega)
        rwa [show k - l - l = k - 2 * l by omega, mul_assoc, mul_comm (l !)] at h
      have hfac2 : (r + (k - l)).choose (k - l) * (r ! * (k - l)!) = (r + (k - l))! := by
        have h := Nat.choose_mul_factorial_mul_factorial (show k - l ≤ r + (k - l) by omega)
        rwa [Nat.add_sub_cancel, mul_assoc, mul_comm ((k - l)!)] at h
      have hpoch_num : (ascPochhammer ℝ (k - l)).eval (1 + (r : ℝ)) =
          ((r + (k - l))! : ℝ) / (r ! : ℝ) := by
        rw [add_comm 1 (r : ℝ), eq_div_iff (Nat.cast_ne_zero.mpr r.factorial_ne_zero), mul_comm]
        exact_mod_cast factorial_mul_ascPochhammer ℝ r (k - l)
      have hcoeff_eq : (k ! : ℝ) * (2 ^ (k - 2 * l) / (((k - 2 * l)! : ℝ) * (l ! : ℝ))) *
          ((ascPochhammer ℝ (k - l)).eval (1 + (r : ℝ))) =
          ((2 ^ (k - 2 * l) * (k - l).choose l * (r + (k - l)).choose (k - l) : ℕ) : ℝ) *
            (k ! : ℝ) := by
        rw [hpoch_num,
          show (k ! : ℝ) * (2 ^ (k - 2 * l) / (((k - 2 * l)! : ℝ) * (l ! : ℝ))) *
              (((r + (k - l))! : ℝ) / (r ! : ℝ)) =
            ((k ! : ℝ) * 2 ^ (k - 2 * l) * ((r + (k - l))! : ℝ)) /
              (((k - 2 * l)! : ℝ) * (l ! : ℝ) * (r ! : ℝ)) by ring,
          div_eq_iff (by positivity : ((k - 2 * l)! : ℝ) * (l ! : ℝ) * (r ! : ℝ) ≠ 0)]
        have hnat : k ! * 2 ^ (k - 2 * l) * (r + (k - l))! =
            2 ^ (k - 2 * l) * (k - l).choose l * (r + (k - l)).choose (k - l) * k ! *
              ((k - 2 * l)! * l ! * r !) := by
          rw [← hfac2, ← hfac1]; ring
        exact_mod_cast hnat
      have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ l * (-1 : ℝ) ^ r = (-1 : ℝ) ^ (r + (k - l)) := by
        rw [← pow_add, ← pow_add, show k + l + r = r + (k - l) + 2 * l by omega, pow_add,
          pow_mul, neg_one_sq, one_pow, mul_one]
      have hpowx : x ^ (k - 2 * l) * x ^ (2 * r) = x ^ (2 * (r + (k - l)) - k) := by
        rw [← pow_add]; congr 1; omega
      rw [mul_pow, add_comm 1 m,
        show (-1 : ℝ) ^ k * (k ! : ℝ) * ((-1 : ℝ) ^ l * ((2 : ℝ) ^ (k - 2 * l) *
          x ^ (k - 2 * l)) / (((k - 2 * l)! : ℝ) * (l ! : ℝ))) *
          ((-1 : ℝ) ^ r * x ^ (2 * r) * (ascPochhammer ℝ (k - l)).eval (1 + (r : ℝ)) /
            (ascPochhammer ℝ (2 * (r + (k - l)))).eval (m + 1)) =
          ((-1 : ℝ) ^ k * (-1 : ℝ) ^ l * (-1 : ℝ) ^ r) *
            ((k ! : ℝ) * (2 ^ (k - 2 * l) / (((k - 2 * l)! : ℝ) * (l ! : ℝ))) *
              (ascPochhammer ℝ (k - l)).eval (1 + (r : ℝ))) * (x ^ (k - 2 * l) * x ^ (2 * r)) /
            (ascPochhammer ℝ (2 * (r + (k - l)))).eval (m + 1) by ring,
        hsign, hcoeff_eq, hpowx]
      push_cast; ring
  have hR : HasSum F
      ((-1 : ℝ) ^ k * (k ! : ℝ) *
        ∑ l ∈ Finset.range (k / 2 + 1),
          (-1 : ℝ) ^ l * (2 * x) ^ (k - 2 * l) / (((k - 2 * l)! : ℝ) * (l ! : ℝ)) *
            nearlyCosDerivAux m (k - l) x) := by
    rw [Finset.mul_sum]
    refine (hasSum_sum hpiece).congr_fun fun j ↦ ?_
    dsimp only [F]
    simp_rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum]
    have hch : ∑ l ∈ Finset.range (k / 2 + 1),
        ((2 ^ (k - 2 * l) * (k - l).choose l * j.choose (k - l) : ℕ) : ℝ) =
        ((2 * j).choose k : ℝ) := by
      exact_mod_cast (choose_two_mul_eq_sum j k).symm
    rw [hch, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast; ring
  exact hL.unique hR

end Papers.arxiv_2410_22850

end
