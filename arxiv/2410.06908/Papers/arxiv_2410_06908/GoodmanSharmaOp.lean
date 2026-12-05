module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Gadjev, Parvan Parvanov, Rumen
   Uluchev, "Higher Order Approximation of Functions by Modified Goodman-Sharma Operators",
   arXiv:2410.06908v1, https://arxiv.org/abs/2410.06908v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.Korovkin
public import Papers.arxiv_2410_06908.Defs

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Basic Properties of Goodman--Sharma Operators

Function-valued extensions, linearity, positivity, Korovkin convergence, and consecutive
difference identities for the genuine Bernstein--Durrmeyer / Goodman--Sharma operators $U_n$.

## Main declarations

- `Papers.arxiv_2410_06908.goodmanSharmaCoeffFun`,
  `Papers.arxiv_2410_06908.goodmanSharmaOpFun`,
  `Papers.arxiv_2410_06908.modifiedGoodmanSharmaOpFun`: extension of $U_n$ and $\widetilde{U}_n$
  to arbitrary real-valued functions on $\mathbb{R}$.
- `Papers.arxiv_2410_06908.goodmanSharmaOp_add`,
  `Papers.arxiv_2410_06908.goodmanSharmaOp_sub`,
  `Papers.arxiv_2410_06908.goodmanSharmaOp_smul`,
  `Papers.arxiv_2410_06908.goodmanSharmaOp_zero`,
  `Papers.arxiv_2410_06908.goodmanSharmaOp_nonneg`,
  `Papers.arxiv_2410_06908.goodmanSharmaOp_one`,
  `Papers.arxiv_2410_06908.goodmanSharmaOp_id`,
  `Papers.arxiv_2410_06908.norm_goodmanSharmaOp_le`,
  `Papers.arxiv_2410_06908.tendsto_goodmanSharmaOp`: linearity, positivity, polynomial
  reproduction, norm contraction, and Bohman--Korovkin convergence of $U_n$.
- `Papers.arxiv_2410_06908.weightedSecondDeriv_goodmanSharmaOpFun_discrete`,
  `Papers.arxiv_2410_06908.goodmanSharmaOp_diff_succ`: discrete second-derivative formula and
  consecutive difference identity $U_k f - U_{k+1} f = \frac{1}{k(k+1)} \widetilde{D} U_{k+1} f$.

## Source correspondence

- `main.tex` (arXiv:2410.06908v1):
  `\eqref{eq:1.1}`, `\eqref{eq:1.4}`, and cited Parvanov--Popov (1994) Lemma 4.1.
-/

public section

namespace Papers.arxiv_2410_06908

open Filter MeasureTheory Set
open scoped ENNReal Polynomial Topology unitInterval

/-! ### Function-Valued Extensions and Basic Linearity -/

/-- Coefficients $u_{n, k}(h)$ of $U_n$ evaluated on an arbitrary function `h : ℝ → ℝ`. -/
@[expose] noncomputable def goodmanSharmaCoeffFun (n k : ℕ) (h : ℝ → ℝ) : ℝ :=
  if k = 0 then h 0
  else if k = n then h 1
  else ((n : ℝ) - 1) * ∫ t in (0 : ℝ)..1, bernsteinBasis (n - 2) ((k : ℤ) - 1) t * h t

/-- Definitional unfolding of `goodmanSharmaCoeffFun`. -/
lemma goodmanSharmaCoeffFun_def (n k : ℕ) (h : ℝ → ℝ) :
    goodmanSharmaCoeffFun n k h = if k = 0 then h 0 else if k = n then h 1
      else ((n : ℝ) - 1) * ∫ t in (0 : ℝ)..1, bernsteinBasis (n - 2) ((k : ℤ) - 1) t * h t := rfl

/-- Boundary coefficient $u_{n, 0}(h) = h(0)$. -/
@[simp] lemma goodmanSharmaCoeffFun_zero (n : ℕ) (h : ℝ → ℝ) :
    goodmanSharmaCoeffFun n 0 h = h 0 := by simp [goodmanSharmaCoeffFun_def]

/-- Boundary coefficient $u_{n, n}(h) = h(1)$ for $n \ne 0$. -/
@[simp] lemma goodmanSharmaCoeffFun_self {n : ℕ} (hn : n ≠ 0) (h : ℝ → ℝ) :
    goodmanSharmaCoeffFun n n h = h 1 := by simp [goodmanSharmaCoeffFun_def, hn]

/-- Interior coefficient $u_{n, k}(h)$ for $0 < k < n$. -/
lemma goodmanSharmaCoeffFun_of_lt {n k : ℕ} (hk0 : k ≠ 0) (hkn : k < n) (h : ℝ → ℝ) :
    goodmanSharmaCoeffFun n k h =
      ((n : ℝ) - 1) * ∫ t in (0 : ℝ)..1, bernsteinBasis (n - 2) ((k : ℤ) - 1) t * h t := by
  simp [goodmanSharmaCoeffFun_def, hk0, Nat.ne_of_lt hkn]

/-- `goodmanSharmaCoeffFun` agrees with `goodmanSharmaCoeff` on `evalUnit f`. -/
@[simp] lemma goodmanSharmaCoeffFun_evalUnit (n k : ℕ) (f : C(unitInterval, ℝ)) :
    goodmanSharmaCoeffFun n k (evalUnit f) = goodmanSharmaCoeff n k f := by
  simp [goodmanSharmaCoeffFun_def, goodmanSharmaCoeff_def]

private lemma continuous_modifiedBernsteinBasis_on_unit (n : ℕ) (k : ℤ) :
    Continuous (fun x : unitInterval ↦ modifiedBernsteinBasis n k (x : ℝ)) := by
  have heq : (fun x : unitInterval ↦ modifiedBernsteinBasis n k (x : ℝ)) =
      fun x : unitInterval ↦ bernsteinBasis n k (x : ℝ) -
        (1 / (n : ℝ)) * (jacobiWeight (x : ℝ) * iteratedDeriv 2 (bernsteinBasis n k) (x : ℝ)) := by
    ext x; rw [modifiedBernsteinBasis_def]; congr 2
    rcases x.2.1.eq_or_lt with hx0 | hx0; · simp [← hx0]
    rcases x.2.2.eq_or_lt with hx1 | hx1; · simp [hx1]
    exact weightedSecondDerivFun_of_mem_Ioo _ ⟨hx0, hx1⟩
  rw [heq]; exact ((contDiff_bernsteinBasis n k).continuous.comp continuous_subtype_val).sub
    (continuous_const.mul (((continuous_id.mul (continuous_const.sub continuous_id)).mul
      ((contDiff_bernsteinBasis n k).continuous_iteratedDeriv 2 (by simp))).comp
      continuous_subtype_val))

/-- Goodman--Sharma operator $U_n h \in C([0, 1])$ evaluated on `h : ℝ → ℝ`. -/
@[expose] noncomputable def goodmanSharmaOpFun (n : ℕ) (h : ℝ → ℝ) : C(unitInterval, ℝ) :=
  ⟨fun x : unitInterval ↦
    ∑ k ∈ Finset.range (n + 1), goodmanSharmaCoeffFun n k h * bernsteinBasis n (k : ℤ) (x : ℝ),
    by
      have hterm : ∀ k ∈ Finset.range (n + 1),
          Continuous (fun x : unitInterval ↦
            goodmanSharmaCoeffFun n k h * bernsteinBasis n (k : ℤ) (x : ℝ)) :=
        fun k _ ↦ continuous_const.mul
          ((contDiff_bernsteinBasis n (k : ℤ)).continuous.comp continuous_subtype_val)
      fun_prop⟩

/-- Definitional unfolding of `goodmanSharmaOpFun`. -/
lemma goodmanSharmaOpFun_def (n : ℕ) (h : ℝ → ℝ) : goodmanSharmaOpFun n h =
    ⟨fun x : unitInterval ↦ ∑ k ∈ Finset.range (n + 1),
      goodmanSharmaCoeffFun n k h * bernsteinBasis n (k : ℤ) (x : ℝ),
      (goodmanSharmaOpFun n h).continuous⟩ := rfl

/-- Pointwise evaluation of `goodmanSharmaOpFun n h`. -/
@[simp] lemma goodmanSharmaOpFun_apply (n : ℕ) (h : ℝ → ℝ) (x : unitInterval) :
    goodmanSharmaOpFun n h x = ∑ k ∈ Finset.range (n + 1),
      goodmanSharmaCoeffFun n k h * bernsteinBasis n (k : ℤ) (x : ℝ) := rfl

/-- `goodmanSharmaOpFun` agrees with `goodmanSharmaOp` on `evalUnit f`. -/
@[simp] lemma goodmanSharmaOpFun_evalUnit (n : ℕ) (f : C(unitInterval, ℝ)) :
    goodmanSharmaOpFun n (evalUnit f) = goodmanSharmaOp n f := by ext x; simp

/-- Modified Goodman--Sharma operator $\widetilde{U}_n h \in C([0, 1])$ evaluated on `h : ℝ → ℝ`. -/
@[expose] noncomputable def modifiedGoodmanSharmaOpFun (n : ℕ) (h : ℝ → ℝ) :
    C(unitInterval, ℝ) :=
  ⟨fun x : unitInterval ↦
    ∑ k ∈ Finset.range (n + 1),
      goodmanSharmaCoeffFun n k h * modifiedBernsteinBasis n (k : ℤ) (x : ℝ),
    by
      have hterm : ∀ k ∈ Finset.range (n + 1),
          Continuous (fun x : unitInterval ↦
            goodmanSharmaCoeffFun n k h * modifiedBernsteinBasis n (k : ℤ) (x : ℝ)) :=
        fun k _ ↦ continuous_const.mul (continuous_modifiedBernsteinBasis_on_unit n (k : ℤ))
      fun_prop⟩

/-- Definitional unfolding of `modifiedGoodmanSharmaOpFun`. -/
lemma modifiedGoodmanSharmaOpFun_def (n : ℕ) (h : ℝ → ℝ) : modifiedGoodmanSharmaOpFun n h =
    ⟨fun x : unitInterval ↦ ∑ k ∈ Finset.range (n + 1),
      goodmanSharmaCoeffFun n k h * modifiedBernsteinBasis n (k : ℤ) (x : ℝ),
      (modifiedGoodmanSharmaOpFun n h).continuous⟩ := rfl

/-- Pointwise evaluation of `modifiedGoodmanSharmaOpFun n h`. -/
@[simp] lemma modifiedGoodmanSharmaOpFun_apply (n : ℕ) (h : ℝ → ℝ) (x : unitInterval) :
    modifiedGoodmanSharmaOpFun n h x = ∑ k ∈ Finset.range (n + 1),
      goodmanSharmaCoeffFun n k h * modifiedBernsteinBasis n (k : ℤ) (x : ℝ) := rfl

/-- `modifiedGoodmanSharmaOpFun` agrees with `modifiedGoodmanSharmaOp` on `evalUnit f`. -/
@[simp] lemma modifiedGoodmanSharmaOpFun_evalUnit (n : ℕ) (f : C(unitInterval, ℝ)) :
    modifiedGoodmanSharmaOpFun n (evalUnit f) = modifiedGoodmanSharmaOp n f := by ext x; simp

/-- Interval integrability of `bernsteinBasis n k t * evalUnit f t` on $[0, 1]$ for continuous
`f : C(unitInterval, ℝ)`. -/
lemma intervalIntegrable_bernstein_mul_evalUnit (n : ℕ) (k : ℤ)
    (f : C(unitInterval, ℝ)) :
    IntervalIntegrable (fun t : ℝ ↦ bernsteinBasis n k t * evalUnit f t) volume 0 1 :=
  ((contDiff_bernsteinBasis n k).continuous.continuousOn.mul
    (continuousOn_evalUnit f)).intervalIntegrable_of_Icc zero_le_one

private lemma goodmanSharmaCoeff_linear (n k : ℕ) (a b : ℝ) (f g : C(unitInterval, ℝ)) :
    goodmanSharmaCoeff n k (a • f + b • g) =
      a * goodmanSharmaCoeff n k f + b * goodmanSharmaCoeff n k g := by
  simp only [goodmanSharmaCoeff_def, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
  split_ifs with hk0 hkn
  · rfl
  · rfl
  · rw [show (fun t : ℝ ↦ bernsteinBasis (n - 2) ((k : ℤ) - 1) t * evalUnit (a • f + b • g) t) =
        fun t : ℝ ↦ a * (bernsteinBasis (n - 2) ((k : ℤ) - 1) t * evalUnit f t) +
          b * (bernsteinBasis (n - 2) ((k : ℤ) - 1) t * evalUnit g t) from by
        ext t
        by_cases ht : t ∈ unitInterval
        · simp [ht]; ring
        · simp [evalUnit_def, ht],
      intervalIntegral.integral_add ((intervalIntegrable_bernstein_mul_evalUnit _ _ f).const_mul a)
        ((intervalIntegrable_bernstein_mul_evalUnit _ _ g).const_mul b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring

/-- Additivity of `goodmanSharmaCoeff n k` on `C(unitInterval, ℝ)`. -/
lemma goodmanSharmaCoeff_add (n k : ℕ) (f g : C(unitInterval, ℝ)) :
    goodmanSharmaCoeff n k (f + g) = goodmanSharmaCoeff n k f + goodmanSharmaCoeff n k g := by
  simpa using goodmanSharmaCoeff_linear n k 1 1 f g

/-- Subtractivity of `goodmanSharmaCoeff n k` on `C(unitInterval, ℝ)`. -/
lemma goodmanSharmaCoeff_sub (n k : ℕ) (f g : C(unitInterval, ℝ)) :
    goodmanSharmaCoeff n k (f - g) = goodmanSharmaCoeff n k f - goodmanSharmaCoeff n k g := by
  simpa [sub_eq_add_neg, neg_one_smul] using goodmanSharmaCoeff_linear n k 1 (-1) f g

/-- Scalar homogeneity of `goodmanSharmaCoeff n k` on `C(unitInterval, ℝ)`. -/
lemma goodmanSharmaCoeff_smul (n k : ℕ) (c : ℝ) (f : C(unitInterval, ℝ)) :
    goodmanSharmaCoeff n k (c • f) = c * goodmanSharmaCoeff n k f := by
  simpa using goodmanSharmaCoeff_linear n k c 0 f 0

/-- Additivity of `goodmanSharmaOp` on `C(unitInterval, ℝ)`. -/
theorem goodmanSharmaOp_add (n : ℕ) (f g : C(unitInterval, ℝ)) :
    goodmanSharmaOp n (f + g) = goodmanSharmaOp n f + goodmanSharmaOp n g := by
  ext x; simp only [goodmanSharmaOp_apply, ContinuousMap.add_apply, ← Finset.sum_add_distrib,
    ← add_mul, goodmanSharmaCoeff_add]

/-- Subtractivity of `goodmanSharmaOp` on `C(unitInterval, ℝ)`. -/
theorem goodmanSharmaOp_sub (n : ℕ) (f g : C(unitInterval, ℝ)) :
    goodmanSharmaOp n (f - g) = goodmanSharmaOp n f - goodmanSharmaOp n g := by
  ext x; simp only [goodmanSharmaOp_apply, ContinuousMap.sub_apply, ← Finset.sum_sub_distrib,
    ← sub_mul, goodmanSharmaCoeff_sub]

/-- Scalar homogeneity of `goodmanSharmaOp` on `C(unitInterval, ℝ)`. -/
theorem goodmanSharmaOp_smul (n : ℕ) (c : ℝ) (f : C(unitInterval, ℝ)) :
    goodmanSharmaOp n (c • f) = c • goodmanSharmaOp n f := by
  ext x; simp only [goodmanSharmaOp_apply, ContinuousMap.smul_apply, smul_eq_mul, Finset.mul_sum,
    goodmanSharmaCoeff_smul, mul_assoc]

/-- Vanishing of `goodmanSharmaOp n 0`. -/
@[simp] theorem goodmanSharmaOp_zero (n : ℕ) : goodmanSharmaOp n 0 = 0 := by
  simpa using goodmanSharmaOp_smul n 0 0

/-- Positivity of `goodmanSharmaOp` on `C(unitInterval, ℝ)`. -/
theorem goodmanSharmaOp_nonneg (n : ℕ) {f : C(unitInterval, ℝ)} (hf : 0 ≤ f) :
    0 ≤ goodmanSharmaOp n f := by
  rw [ContinuousMap.le_def] at hf ⊢; intro x; rw [goodmanSharmaOp_apply]
  refine Finset.sum_nonneg fun k hk ↦ mul_nonneg ?_ (bernsteinBasis_nonneg x.2 n (k : ℤ))
  have hk_lt : k < n + 1 := Finset.mem_range.mp hk
  simp only [goodmanSharmaCoeff_def]
  split_ifs with hk0 hkn
  · exact hf 0
  · exact hf 1
  · have hn_pos : 1 ≤ n := by omega
    refine mul_nonneg
      (by have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos; linarith)
      (intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
        mul_nonneg (bernsteinBasis_nonneg ht (n - 2) ((k : ℤ) - 1))
          (by rw [evalUnit_of_mem f ht]; exact hf ⟨t, ht⟩))

/-! ### Beta Integral, Monomial Moments, Norm Contraction, and Korovkin Convergence -/

private lemma succ_mul_choose_succ (n k : ℕ) :
    (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k :=
  (mul_comm _ _).trans (Nat.add_one_mul_choose_eq n k).symm

private theorem integral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b =
      ((a.factorial * b.factorial : ℕ) : ℝ) / (((a + b + 1).factorial : ℕ) : ℝ) := by
  induction b generalizing a with
  | zero =>
    have hder : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ s ^ (a + 1) / ((a : ℝ) + 1)) (t ^ a) t := fun t _ ↦
      ((hasDerivAt_pow (a + 1) t).div_const ((a : ℝ) + 1)).congr_deriv
        (by push_cast; exact mul_div_cancel_left₀ _ (by positivity))
    have h01 := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((by fun_prop : Continuous fun t : ℝ ↦ t ^ a).intervalIntegrable 0 1)
    simp only [zero_pow (Nat.succ_ne_zero a), zero_div, sub_zero, one_pow] at h01
    simp only [pow_zero, mul_one, h01, Nat.factorial_zero, add_zero, Nat.factorial_succ]
    push_cast; have : ((a : ℝ) + 1) ≠ 0 := by positivity
    have : ((a.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    field_simp
  | succ b ih =>
    let F : ℝ → ℝ := fun t ↦ (t ^ (a + 1) / ((a : ℝ) + 1)) * (1 - t) ^ (b + 1)
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F
        (t ^ a * (1 - t) ^ (b + 1) -
          (((b : ℝ) + 1) / ((a : ℝ) + 1)) * (t ^ (a + 1) * (1 - t) ^ b)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ (a + 1) / ((a : ℝ) + 1)) (t ^ a) t :=
        ((hasDerivAt_pow (a + 1) t).div_const ((a : ℝ) + 1)).congr_deriv
          (by push_cast; exact mul_div_cancel_left₀ _ (by positivity))
      have h2 := ((hasDerivAt_pow (b + 1) (1 - t)).comp t
        (by simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t))).congr_deriv
        (by push_cast; ring : ((b + 1 : ℕ) : ℝ) * (1 - t) ^ (b + 1 - 1) * (-1) =
          -(((b : ℝ) + 1) * (1 - t) ^ b))
      exact (h1.mul h2).congr_deriv (by dsimp only [Function.comp_apply]; ring)
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ t ^ a * (1 - t) ^ (b + 1)) volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦ t ^ a * (1 - t) ^ (b + 1)).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable
        (fun t : ℝ ↦ (((b : ℝ) + 1) / ((a : ℝ) + 1)) * (t ^ (a + 1) * (1 - t) ^ b)) volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦
        (((b : ℝ) + 1) / ((a : ℝ) + 1)) * (t ^ (a + 1) * (1 - t) ^ b)).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
    simp only [F, zero_pow (Nat.succ_ne_zero a), zero_pow (Nat.succ_ne_zero b),
      zero_div, zero_mul, mul_zero, sub_self, sub_zero,
      intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hftc
    have hftc' : ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ (b + 1) =
        (((b : ℝ) + 1) / ((a : ℝ) + 1)) * ∫ t in (0 : ℝ)..1, t ^ (a + 1) * (1 - t) ^ b :=
      sub_eq_zero.mp hftc
    rw [hftc', ih (a + 1), Nat.factorial_succ a, Nat.factorial_succ b,
      show a + (b + 1) + 1 = (a + 1 + b) + 1 by omega,
      show (a + 1) + b + 1 = (a + 1 + b) + 1 by omega, Nat.factorial_succ]; push_cast
    have : ((a : ℝ) + 1) ≠ 0 := by positivity
    have : (((a + 1 + b : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    have : (((a + 1 + b).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp

private lemma factorial_add_range (m r : ℕ) (hm : 1 ≤ m) :
    (((m - 1 + r).factorial : ℕ) : ℝ) =
      (∏ j ∈ Finset.range r, ((m + j : ℕ) : ℝ)) * (((m - 1).factorial : ℕ) : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show m - 1 + (r + 1) = (m - 1 + r) + 1 by omega, Nat.factorial_succ,
      Finset.prod_range_succ, show m - 1 + r + 1 = m + r by omega]; push_cast at ih ⊢; rw [ih]; ring

/-- Beta-integral moment formula for interior Bernstein basis polynomials:
$(n - 1) \int_0^1 P_{n - 2, k - 1}(t)\, t^r\, dt = \prod_{j=0}^{r-1} \frac{k + j}{n + j}$. -/
lemma integral_bernsteinBasis_mul_pow {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n - 1) (r : ℕ) :
    ((n : ℝ) - 1) * ∫ t in (0 : ℝ)..1, bernsteinBasis (n - 2) ((k : ℤ) - 1) t * t ^ r =
      ((∏ j ∈ Finset.range r, ((k + j : ℕ) : ℝ)) /
        (∏ j ∈ Finset.range r, ((n + j : ℕ) : ℝ))) := by
  have hk_int : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
  have hsub : n - 2 - (k - 1) = n - 1 - k := by omega
  rw [show (fun t : ℝ ↦ bernsteinBasis (n - 2) ((k : ℤ) - 1) t * t ^ r) =
      fun t : ℝ ↦ (((n - 2).choose (k - 1) : ℕ) : ℝ) *
        (t ^ (k - 1 + r) * (1 - t) ^ (n - 1 - k)) from by
      ext t; rw [hk_int, bernsteinBasis_ofNat, hsub, pow_add]; ring,
    intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow]
  have hchoose := Nat.choose_mul_factorial_mul_factorial (show k - 1 ≤ n - 2 by omega)
  rw [hsub] at hchoose
  have hchoose_r : (((n - 2).choose (k - 1) : ℕ) : ℝ) *
      (((k - 1).factorial : ℕ) : ℝ) * (((n - 1 - k).factorial : ℕ) : ℝ) =
      (((n - 2).factorial : ℕ) : ℝ) := by exact_mod_cast hchoose
  rw [show k - 1 + r + (n - 1 - k) + 1 = n - 1 + r by omega, Nat.cast_mul,
    factorial_add_range k r hk1, factorial_add_range n r (by omega),
    show (((n - 1).factorial : ℕ) : ℝ) = ((n : ℝ) - 1) * (((n - 2).factorial : ℕ) : ℝ) from by
      rw [show n - 1 = (n - 2) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 2 ≤ n)]; ring]
  have : ((n : ℝ) - 1) ≠ 0 := by have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
  have : (((n - 2).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have : (∏ j ∈ Finset.range r, ((n + j : ℕ) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (by omega)
  field_simp
  exact hchoose_r

private lemma goodmanSharmaCoeff_unitPow {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) (r : ℕ) :
    goodmanSharmaCoeff n k ⟨fun x : unitInterval ↦ (x : ℝ) ^ r, by fun_prop⟩ =
      ((∏ j ∈ Finset.range r, ((k + j : ℕ) : ℝ)) /
        (∏ j ∈ Finset.range r, ((n + j : ℕ) : ℝ))) := by
  by_cases hk0 : k = 0
  · subst hk0; cases r with
    | zero => simp
    | succ r => simp [zero_pow (Nat.succ_ne_zero r), Finset.prod_range_succ']
  · by_cases hkeq : k = n
    · subst hkeq; simp only [goodmanSharmaCoeff_self (Nat.ne_of_gt hn), ContinuousMap.coe_mk,
        Set.Icc.coe_one, one_pow]
      exact (div_self (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (by omega))).symm
    · rw [goodmanSharmaCoeff_of_lt hk0 (lt_of_le_of_ne hkn hkeq),
        intervalIntegral.integral_congr (fun t ht ↦ by
          rw [uIcc_of_le zero_le_one] at ht; simp [ht] :
          EqOn (fun t ↦ bernsteinBasis (n - 2) ((k : ℤ) - 1) t *
            evalUnit ⟨fun x : unitInterval ↦ (x : ℝ) ^ r, by fun_prop⟩ t)
            (fun t ↦ bernsteinBasis (n - 2) ((k : ℤ) - 1) t * t ^ r) _)]
      exact integral_bernsteinBasis_mul_pow (by omega) (Nat.one_le_iff_ne_zero.mpr hk0) (by omega) r

/-- Partition of unity for `goodmanSharmaOp`: $U_n 1 = 1$ for $n \ge 1$. -/
theorem goodmanSharmaOp_one {n : ℕ} (hn : 1 ≤ n) : goodmanSharmaOp n 1 = 1 := by
  ext x; rw [goodmanSharmaOp_apply, ContinuousMap.one_apply,
    show (1 : C(unitInterval, ℝ)) = ⟨fun t : unitInterval ↦ (t : ℝ) ^ 0, by fun_prop⟩ from by
      ext t; simp,
    Finset.sum_congr rfl fun k hk ↦ by
      rw [goodmanSharmaCoeff_unitPow hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) 0]]
  have hbs := bernsteinBasis_sum n (x : ℝ)
  simp only [bernsteinBasis_ofNat] at hbs
  simpa using hbs

private lemma abs_goodmanSharma_interior_le {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    {h : ℝ → ℝ} {M : ℝ}
    (hbound : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), |h t| ≤ M) :
    |((n : ℝ) - 1) * ∫ t in (0 : ℝ)..1, bernsteinBasis (n - 2) ((k : ℤ) - 1) t * h t| ≤ M := by
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
  rw [abs_mul, abs_of_nonneg hn1]
  have hint_le : |∫ t in (0 : ℝ)..1, bernsteinBasis (n - 2) ((k : ℤ) - 1) t * h t| ≤
      ∫ t in (0 : ℝ)..1, bernsteinBasis (n - 2) ((k : ℤ) - 1) t * M := by
    rw [← Real.norm_eq_abs]; refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
      (((contDiff_bernsteinBasis (n - 2) ((k : ℤ) - 1)).continuous.mul
        continuous_const).intervalIntegrable 0 1)
    rw [← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hbound, ae_restrict_mem measurableSet_Ioc] with t ht_b ht_m
    have htu : t ∈ unitInterval := Ioc_subset_Icc_self ht_m
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (bernsteinBasis_nonneg htu (n - 2) ((k : ℤ) - 1))]
    exact mul_le_mul_of_nonneg_left ht_b (bernsteinBasis_nonneg htu (n - 2) ((k : ℤ) - 1))
  have hbeta := integral_bernsteinBasis_mul_pow hn hk1 hkn 0
  simp only [Finset.range_zero, Finset.prod_empty, div_one, pow_zero, mul_one] at hbeta
  calc ((n : ℝ) - 1) * |∫ t in (0 : ℝ)..1, bernsteinBasis (n - 2) ((k : ℤ) - 1) t * h t|
      ≤ (((n : ℝ) - 1) * ∫ t in (0 : ℝ)..1, bernsteinBasis (n - 2) ((k : ℤ) - 1) t) * M := by
        rw [mul_assoc, ← intervalIntegral.integral_mul_const]
        exact mul_le_mul_of_nonneg_left hint_le hn1
    _ = M := by rw [hbeta, one_mul]

/-- Uniform norm contraction $\|U_n f\| \le \|f\|$ for $n \ge 1$. -/
theorem norm_goodmanSharmaOp_le {n : ℕ} (hn : 1 ≤ n) (f : C(unitInterval, ℝ)) :
    ‖goodmanSharmaOp n f‖ ≤ ‖f‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg f)]; intro x
  rw [goodmanSharmaOp_apply, Real.norm_eq_abs]
  have hcoeff : ∀ k ∈ Finset.range (n + 1), |goodmanSharmaCoeff n k f| ≤ ‖f‖ := by
    intro k hk; have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hk0 : k = 0
    · subst hk0; rw [goodmanSharmaCoeff_zero]; exact ContinuousMap.norm_coe_le_norm f 0
    · by_cases hkeq : k = n
      · subst hkeq; rw [goodmanSharmaCoeff_self (Nat.ne_of_gt hn)]
        exact ContinuousMap.norm_coe_le_norm f 1
      · rw [goodmanSharmaCoeff_of_lt hk0 (lt_of_le_of_ne hkn hkeq)]
        refine abs_goodmanSharma_interior_le (by omega)
          (Nat.one_le_iff_ne_zero.mpr hk0) (by omega) ?_
        rw [ae_restrict_iff' measurableSet_Ioc]
        exact Filter.Eventually.of_forall fun t ht ↦
          abs_evalUnit_le_norm f (Ioc_subset_Icc_self ht)
  calc |∑ k ∈ Finset.range (n + 1), goodmanSharmaCoeff n k f * bernsteinBasis n (k : ℤ) (x : ℝ)|
      ≤ ∑ k ∈ Finset.range (n + 1), |goodmanSharmaCoeff n k f| * bernsteinBasis n (k : ℤ) (x : ℝ) :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ by
          rw [abs_mul, abs_of_nonneg (bernsteinBasis_nonneg x.2 n (k : ℤ))])
    _ ≤ ∑ k ∈ Finset.range (n + 1), ‖f‖ * bernsteinBasis n (k : ℤ) (x : ℝ) :=
        Finset.sum_le_sum fun k hk ↦
          mul_le_mul_of_nonneg_right (hcoeff k hk) (bernsteinBasis_nonneg x.2 n (k : ℤ))
    _ = ‖f‖ := by rw [← Finset.mul_sum, bernsteinBasis_sum n (x : ℝ), mul_one]

private lemma sum_nat_mul_bernsteinBasis (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) * bernsteinBasis n (k : ℤ) x = (n : ℝ) * x := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_mul, add_zero]
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (by
      have hbs := bernsteinBasis_sum n x
      simp only [bernsteinBasis_ofNat] at hbs
      rw [← Finset.mul_sum, hbs, mul_one])
    have hch_r : ((k + 1 : ℕ) : ℝ) * (((n + 1).choose (k + 1) : ℕ) : ℝ) =
        ((n + 1 : ℕ) : ℝ) * ((n.choose k : ℕ) : ℝ) := by exact_mod_cast succ_mul_choose_succ n k
    rw [bernsteinBasis_ofNat (n + 1) (k + 1) x, show n + 1 - (k + 1) = n - k by omega, pow_succ']
    linear_combination (x * x ^ k * (1 - x) ^ (n - k)) * hch_r

private lemma sum_falling2_mul_bernsteinBasis (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) * ((k : ℝ) - 1) * bernsteinBasis n (k : ℤ) x =
      (n : ℝ) * ((n : ℝ) - 1) * x ^ 2 := by
  rcases n with _ | _ | m
  · simp
  · simp [Finset.sum_range_succ']
  · rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, zero_add, sub_self,
      mul_zero, zero_mul, add_zero]
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
      (show ∑ k ∈ Finset.range (m + 1),
          ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * x ^ 2 *
            bernsteinBasis m (k : ℤ) x = _ from by
        rw [← Finset.mul_sum, bernsteinBasis_sum m x]; push_cast; ring)
    have hch : (k + 2) * (k + 1) * (m + 2).choose (k + 2) = (m + 2) * (m + 1) * m.choose k := by
      have := succ_mul_choose_succ (m + 1) (k + 1); have := succ_mul_choose_succ m k; nlinarith
    have hch_r : ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
        (((m + 2).choose (k + 2) : ℕ) : ℝ) =
        ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * ((m.choose k : ℕ) : ℝ) := by
      have hch' : ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          (((m + 2).choose (k + 2) : ℕ) : ℝ) =
          ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * ((m.choose k : ℕ) : ℝ) := by exact_mod_cast hch
      have hsub1 : (((k + 2 : ℕ) : ℝ) - 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      have hsub2 : (((m + 2 : ℕ) : ℝ) - 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hsub1, hsub2]; exact hch'
    rw [show m + 1 + 1 = m + 2 by omega,
      show ((k : ℝ) + 1 + 1) = ((k + 2 : ℕ) : ℝ) by push_cast; ring,
      show ((k : ℤ) + 1 + 1) = ((k + 2 : ℕ) : ℤ) by omega,
      bernsteinBasis_ofNat (m + 2) (k + 2) x, bernsteinBasis_ofNat m k x,
      show m + 2 - (k + 2) = m - k by omega, show x ^ (k + 2) = x ^ 2 * x ^ k by ring]
    linear_combination (x ^ 2 * x ^ k * (1 - x) ^ (m - k)) * hch_r

/-- Linear reproduction property of `goodmanSharmaOp`: $U_n(\mathrm{id}) = \mathrm{id}$ for
$n \ge 1$. -/
lemma goodmanSharmaOp_id {n : ℕ} (hn : 1 ≤ n) :
    goodmanSharmaOp n (ContinuousMap.restrict unitInterval (.id ℝ)) =
      ContinuousMap.restrict unitInterval (.id ℝ) := by
  ext x; rw [goodmanSharmaOp_apply, ContinuousMap.restrict_apply, ContinuousMap.id_apply,
    show ContinuousMap.restrict unitInterval (.id ℝ) =
      ⟨fun t : unitInterval ↦ (t : ℝ) ^ 1, by fun_prop⟩ from by ext t; simp,
    Finset.sum_congr rfl fun k hk ↦ by
      rw [goodmanSharmaCoeff_unitPow hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) 1]]
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Finset.prod_range_one, Nat.add_zero, div_eq_mul_inv, mul_right_comm _ ((n : ℝ)⁻¹),
    ← Finset.sum_mul, sum_nat_mul_bernsteinBasis]; field_simp

/-- Action of `goodmanSharmaOp` on $t^2$:
$U_n(t^2) = \frac{n - 1}{n + 1} t^2 + \frac{2}{n + 1} t$ for $n \ge 1$. -/
lemma goodmanSharmaOp_id_sq {n : ℕ} (hn : 1 ≤ n) :
    goodmanSharmaOp n (ContinuousMap.restrict unitInterval (.id ℝ) ^ 2) =
      (((n : ℝ) - 1) / ((n : ℝ) + 1)) • (ContinuousMap.restrict unitInterval (.id ℝ) ^ 2) +
        ((2 : ℝ) / ((n : ℝ) + 1)) • ContinuousMap.restrict unitInterval (.id ℝ) := by
  ext x; rw [goodmanSharmaOp_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    ContinuousMap.smul_apply, ContinuousMap.pow_apply, ContinuousMap.restrict_apply,
    ContinuousMap.id_apply, smul_eq_mul, smul_eq_mul,
    show ContinuousMap.restrict unitInterval (.id ℝ) ^ 2 =
      ⟨fun t : unitInterval ↦ (t : ℝ) ^ 2, by fun_prop⟩ from by ext t; simp,
    Finset.sum_congr rfl fun k hk ↦ by
      rw [goodmanSharmaCoeff_unitPow hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) 2]]
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); have : ((n : ℝ) + 1) ≠ 0 := by positivity
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.add_zero]
  push_cast
  have hsplit : ∀ k : ℕ, ((k : ℝ) * ((k : ℝ) + 1)) / ((n : ℝ) * ((n : ℝ) + 1)) *
      bernsteinBasis n (k : ℤ) (x : ℝ) =
      (1 / ((n : ℝ) * ((n : ℝ) + 1))) *
          ((k : ℝ) * ((k : ℝ) - 1) * bernsteinBasis n (k : ℤ) (x : ℝ)) +
        (2 / ((n : ℝ) * ((n : ℝ) + 1))) * ((k : ℝ) * bernsteinBasis n (k : ℤ) (x : ℝ)) := by
    intro k; field_simp; ring
  rw [Finset.sum_congr rfl fun k _ ↦ hsplit k, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum,
    sum_falling2_mul_bernsteinBasis, sum_nat_mul_bernsteinBasis]; field_simp

private noncomputable def goodmanSharmaPosLinearMap (n : ℕ) :
    C(Set.Icc (0 : ℝ) 1, ℝ) →ₚ[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun := goodmanSharmaOp n
  map_add' := goodmanSharmaOp_add n
  map_smul' c f := goodmanSharmaOp_smul n c f
  monotone' f g hfg := sub_nonneg.mp (goodmanSharmaOp_sub n g f ▸
    goodmanSharmaOp_nonneg n (sub_nonneg.mpr hfg))

/-- Bohman--Korovkin convergence $\lim_{n \to \infty} U_n f = f$ in $C([0, 1])$ for every
continuous function `f`. -/
theorem tendsto_goodmanSharmaOp (f : C(unitInterval, ℝ)) :
    Tendsto (fun n ↦ goodmanSharmaOp n f) atTop (𝓝 f) := by
  suffices hshift : Tendsto (fun n ↦ goodmanSharmaOp (n + 1) f) atTop (𝓝 f) from
    (tendsto_add_atTop_iff_nat 1).mp hshift
  let L : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ) →ₚ[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
    fun n ↦ goodmanSharmaPosLinearMap (n + 1)
  change Tendsto (fun n ↦ L n f) atTop (𝓝 f)
  refine (PositiveLinearMap.forall_tendsto_iff_korovkin_Icc L).mpr ⟨?_, ?_, ?_⟩ f
  · exact tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n ↦
      (goodmanSharmaOp_one (by omega : 1 ≤ n + 1)).symm)
  · exact tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n ↦
      (goodmanSharmaOp_id (by omega : 1 ≤ n + 1)).symm)
  · let τ : C(Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.restrict (Set.Icc (0 : ℝ) 1) (.id ℝ)
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
      have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two, one_div] using h0
    have hc1 : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) - 1) / (((n + 1 : ℕ) : ℝ) + 1))
        atTop (𝓝 1) := by
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub (hinv.const_mul 2)
      rw [show (1 : ℝ) - 2 * 0 = 1 by norm_num] at hsub
      refine hsub.congr fun n ↦ ?_
      push_cast
      have : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp; ring
    have hc2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
      have hmul := hinv.const_mul 2
      rw [mul_zero] at hmul
      refine hmul.congr fun n ↦ ?_; push_cast; ring
    have htau := (hc1.smul_const (τ ^ 2)).add (hc2.smul_const τ)
    rw [one_smul, zero_smul, add_zero] at htau
    refine htau.congr fun n ↦ ?_
    exact (goodmanSharmaOp_id_sq (by omega : 1 ≤ n + 1)).symm

/-! ### Bernstein Basis Calculus, Degree Elevation, and Consecutive Differences -/

private lemma Icc_one_eq_image_range (m : ℕ) :
    Finset.Icc 1 m = (Finset.range m).image (· + 1) := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨hj1, hjm⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨r, hr, h⟩ ↦ by omega⟩

/-- Second iterated derivative commutes with finite linear combinations of smooth functions. -/
theorem iteratedDeriv_two_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (g : ι → ℝ → ℝ) (hg : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (g i)) (x : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ ∑ i ∈ s, c i * g i t) x =
      ∑ i ∈ s, c i * iteratedDeriv 2 (g i) x := by
  have hd1 : ∀ i ∈ s, Differentiable ℝ (g i) := fun i hi ↦ (hg i hi).differentiable (by simp)
  have hd2 : ∀ i ∈ s, Differentiable ℝ (deriv (g i)) := fun i hi ↦ by
    rw [← iteratedDeriv_one]; exact (hg i hi).differentiable_iteratedDeriv 1 (by simp)
  have h1 : deriv (fun t : ℝ ↦ ∑ i ∈ s, c i * g i t) =
      fun t : ℝ ↦ ∑ i ∈ s, c i * deriv (g i) t := by
    ext t; rw [deriv_fun_sum fun i hi ↦ ((hd1 i hi) t).const_mul _]
    exact Finset.sum_congr rfl fun i hi ↦ deriv_const_mul _ ((hd1 i hi) t)
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1,
    deriv_fun_sum fun i hi ↦ ((hd2 i hi) x).const_mul _]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [deriv_const_mul _ ((hd2 i hi) x), iteratedDeriv_succ, iteratedDeriv_one]

/-- First derivative of the Bernstein basis polynomial:
$P_{n, k}'(x) = n (P_{n-1, k-1}(x) - P_{n-1, k}(x))$ for $n \ge 1$ and $k \in \mathbb{Z}$. -/
theorem hasDerivAt_bernsteinBasis {n : ℕ} (hn : 1 ≤ n) (k : ℤ) (x : ℝ) :
    HasDerivAt (bernsteinBasis n k)
      ((n : ℝ) * (bernsteinBasis (n - 1) (k - 1) x - bernsteinBasis (n - 1) k x)) x := by
  by_cases hk0 : k < 0
  · rw [show bernsteinBasis n k = fun _ ↦ (0 : ℝ) from funext (bernsteinBasis_of_neg n hk0),
      bernsteinBasis_of_neg (n - 1) (by omega) x, bernsteinBasis_of_neg (n - 1) hk0 x]
    simpa using hasDerivAt_const x (0 : ℝ)
  push Not at hk0; lift k to ℕ using hk0
  by_cases hkn : (n : ℤ) < (k : ℤ)
  · rw [show bernsteinBasis n (k : ℤ) = fun _ ↦ (0 : ℝ) from funext (bernsteinBasis_of_gt hkn),
      bernsteinBasis_of_gt (by omega : ((n - 1 : ℕ) : ℤ) < (k : ℤ) - 1),
      bernsteinBasis_of_gt (by omega : ((n - 1 : ℕ) : ℤ) < (k : ℤ))]
    simpa using hasDerivAt_const x (0 : ℝ)
  push Not at hkn; have hkn' : k ≤ n := Int.ofNat_le.mp hkn
  rw [show bernsteinBasis n (k : ℤ) =
      fun t : ℝ ↦ ((n.choose k : ℕ) : ℝ) * t ^ k * (1 - t) ^ (n - k) from
    funext (bernsteinBasis_ofNat n k)]
  refine (((hasDerivAt_pow k x).const_mul ((n.choose k : ℕ) : ℝ)).mul
    ((hasDerivAt_pow (n - k) (1 - x)).comp x
      (by simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)))).congr_deriv ?_
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
  · rw [Nat.sub_zero, bernsteinBasis_of_neg (n - 1) (by omega : ((0 : ℕ) : ℤ) - 1 < 0) x,
      bernsteinBasis_ofNat, Nat.sub_zero]; simp
  rcases eq_or_lt_of_le hkn' with rfl | hk_lt
  · rw [show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega, bernsteinBasis_ofNat,
      bernsteinBasis_of_gt (by omega : ((k - 1 : ℕ) : ℤ) < (k : ℤ))]; simp
  rw [show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega, bernsteinBasis_ofNat, bernsteinBasis_ofNat,
    show n - k - 1 = n - 1 - k by omega, show n - 1 - (k - 1) = n - k by omega]
  have hch1 : (k : ℝ) * ((n.choose k : ℕ) : ℝ) =
      (n : ℝ) * (((n - 1).choose (k - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by have h := succ_mul_choose_succ (n - 1) (k - 1)
                       rwa [Nat.sub_add_cancel hn, Nat.sub_add_cancel hk_pos] at h :
      k * n.choose k = n * (n - 1).choose (k - 1))
  have hch2 : ((n - k : ℕ) : ℝ) * ((n.choose k : ℕ) : ℝ) =
      (n : ℝ) * (((n - 1).choose k : ℕ) : ℝ) := by
    exact_mod_cast (by have h := succ_mul_choose_succ (n - 1) (n - 1 - k)
                       rw [Nat.sub_add_cancel hn, show n - 1 - k + 1 = n - k by omega] at h
                       rwa [← Nat.choose_symm hkn', ← Nat.choose_symm (by omega : k ≤ n - 1)] :
      (n - k) * n.choose k = n * (n - 1).choose k)
  dsimp only [Function.comp_apply]
  linear_combination x ^ (k - 1) * (1 - x) ^ (n - k) * hch1 -
    x ^ k * (1 - x) ^ (n - 1 - k) * hch2

private theorem iteratedDeriv_two_bernsteinBasis {n : ℕ} (hn : 2 ≤ n) (k : ℤ) (x : ℝ) :
    iteratedDeriv 2 (bernsteinBasis n k) x =
      (n : ℝ) * ((n : ℝ) - 1) *
        (bernsteinBasis (n - 2) (k - 2) x - 2 * bernsteinBasis (n - 2) (k - 1) x +
          bernsteinBasis (n - 2) k x) := by
  have h1 : deriv (bernsteinBasis n k) =
      fun t : ℝ ↦ (n : ℝ) * (bernsteinBasis (n - 1) (k - 1) t - bernsteinBasis (n - 1) k t) :=
    funext fun t ↦ (hasDerivAt_bernsteinBasis (by omega) k t).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
  refine (((hasDerivAt_bernsteinBasis (by omega : 1 ≤ n - 1) (k - 1) x).sub
    (hasDerivAt_bernsteinBasis (by omega : 1 ≤ n - 1) k x)).const_mul (n : ℝ)).deriv.trans ?_
  rw [show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring,
    show n - 1 - 1 = n - 2 by omega, show k - 1 - 1 = k - 2 by omega]; ring

/-- Jacobi-weight degree elevation identity
$\varphi(x) P_{n-2, j}(x) = \frac{(j + 1)(n - j - 1)}{n(n - 1)} P_{n, j+1}(x)$ for $n \ge 2$. -/
theorem jacobiWeight_mul_bernsteinBasis {n : ℕ} (hn : 2 ≤ n) (j : ℤ) (x : ℝ) :
    jacobiWeight x * bernsteinBasis (n - 2) j x =
      (((j + 1 : ℝ) * ((n : ℝ) - (j : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) *
        bernsteinBasis n (j + 1) x := by
  by_cases hj0 : j < 0
  · rw [bernsteinBasis_of_neg (n - 2) hj0 x, mul_zero]
    rcases eq_or_lt_of_le (Int.le_sub_one_of_lt hj0) with rfl | hj1
    · simp
    · rw [bernsteinBasis_of_neg n (by omega), mul_zero]
  push Not at hj0; lift j to ℕ using hj0
  by_cases hjn : n - 2 < j
  · rw [bernsteinBasis_of_gt (Int.ofNat_lt.mpr hjn) x, mul_zero]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hjn) with hjeq | hjgt
    · have : j = n - 1 := by omega
      subst this; rw [show (n : ℝ) - (((n - 1 : ℕ) : ℤ) : ℝ) - 1 = 0 by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring]; ring
    · rw [bernsteinBasis_of_gt (by omega : (n : ℤ) < (j : ℤ) + 1), mul_zero]
  push Not at hjn
  rw [show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by omega, bernsteinBasis_ofNat,
    bernsteinBasis_ofNat, jacobiWeight_def]
  have h1 : (j + 1) * n.choose (j + 1) = n * (n - 1).choose j := by
    have h := succ_mul_choose_succ (n - 1) j; rwa [Nat.sub_add_cancel (by omega)] at h
  have h2 : (n - j - 1) * (n - 1).choose j = (n - 1) * (n - 2).choose j := by
    have h := succ_mul_choose_succ (n - 2) (n - 2 - j)
    rw [show n - 2 + 1 = n - 1 by omega, show n - 2 - j + 1 = n - 1 - j by omega] at h
    rw [← Nat.choose_symm (by omega : j ≤ n - 1), ← Nat.choose_symm hjn,
      show n - j - 1 = n - 1 - j by omega]; exact h
  have hch_r : (((j : ℤ) : ℝ) + 1) * ((n : ℝ) - ((j : ℤ) : ℝ) - 1) *
      ((n.choose (j + 1) : ℕ) : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) * (((n - 2).choose j : ℕ) : ℝ) := by
    have hch' : ((j + 1 : ℕ) : ℝ) * ((n - j - 1 : ℕ) : ℝ) * ((n.choose (j + 1) : ℕ) : ℝ) =
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (((n - 2).choose j : ℕ) : ℝ) := by
      exact_mod_cast (show (j + 1) * (n - j - 1) * n.choose (j + 1) =
        n * (n - 1) * (n - 2).choose j by nlinarith)
    rw [Nat.cast_sub (by omega : 1 ≤ n - j), Nat.cast_sub (by omega : j ≤ n),
      Nat.cast_sub (by omega : 1 ≤ n)] at hch'; push_cast at hch' ⊢; linarith
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have : ((n : ℝ) - 1) ≠ 0 := by have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
  rw [show x * (1 - x) * ((((n - 2).choose j : ℕ) : ℝ) * x ^ j * (1 - x) ^ (n - 2 - j)) =
      (((n - 2).choose j : ℕ) : ℝ) * x ^ (j + 1) * (1 - x) ^ (n - (j + 1)) from by
    rw [← show n - 2 - j + 1 = n - (j + 1) by omega, pow_succ, pow_succ]; ring]
  field_simp; linear_combination -(x ^ (j + 1) * (1 - x) ^ (n - (j + 1))) * hch_r

/-- Discrete second-derivative formula for $U_n h$ on $(0, 1)$ when $n \ge 2$:
$\widetilde{D}(U_n h)(x) = \sum_{k=1}^{n-1} k(n-k) \Delta^2 u_{n,k}(h) P_{n,k}(x)$. -/
theorem weightedSecondDeriv_goodmanSharmaOpFun_discrete {n : ℕ} (hn : 2 ≤ n)
    (h : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    weightedSecondDeriv (goodmanSharmaOpFun n h) x =
      ∑ k ∈ Finset.Icc 1 (n - 1),
        (k : ℝ) * ((n : ℝ) - (k : ℝ)) *
          (goodmanSharmaCoeffFun n (k + 1) h - 2 * goodmanSharmaCoeffFun n k h +
            goodmanSharmaCoeffFun n (k - 1) h) *
          bernsteinBasis n (k : ℤ) x := by
  have heq_on : Set.EqOn (evalUnit (goodmanSharmaOpFun n h))
      (fun t : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        goodmanSharmaCoeffFun n k h * bernsteinBasis n (k : ℤ) t)
      (Set.Ioo (0 : ℝ) 1) :=
    fun t ht ↦ (evalUnit_of_mem (goodmanSharmaOpFun n h) (Ioo_subset_Icc_self ht)).trans
      (goodmanSharmaOpFun_apply n h ⟨t, Ioo_subset_Icc_self ht⟩)
  rw [weightedSecondDeriv_of_mem_Ioo _ hx,
    (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) heq_on).iteratedDeriv_eq 2,
    iteratedDeriv_two_sum (Finset.range (n + 1)) (fun k ↦ goodmanSharmaCoeffFun n k h)
      (fun k ↦ bernsteinBasis n (k : ℤ)) (fun k _ ↦ contDiff_bernsteinBasis n (k : ℤ)) x,
    Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      jacobiWeight x *
          (goodmanSharmaCoeffFun n k h * iteratedDeriv 2 (bernsteinBasis n (k : ℤ)) x) =
        goodmanSharmaCoeffFun n k h * ((k : ℝ) - 1) * ((n : ℝ) - (k : ℝ) + 1) *
          bernsteinBasis n ((k : ℤ) - 1) x -
        2 * goodmanSharmaCoeffFun n k h * (k : ℝ) * ((n : ℝ) - (k : ℝ)) *
          bernsteinBasis n (k : ℤ) x +
        goodmanSharmaCoeffFun n k h * ((k : ℝ) + 1) * ((n : ℝ) - (k : ℝ) - 1) *
          bernsteinBasis n ((k : ℤ) + 1) x := by
    intro k _
    rw [iteratedDeriv_two_bernsteinBasis hn (k : ℤ) x]
    have h1 := jacobiWeight_mul_bernsteinBasis hn ((k : ℤ) - 2) x
    have h2 := jacobiWeight_mul_bernsteinBasis hn ((k : ℤ) - 1) x
    have h3 := jacobiWeight_mul_bernsteinBasis hn (k : ℤ) x
    rw [show (k : ℤ) - 2 + 1 = (k : ℤ) - 1 by omega] at h1
    rw [show (k : ℤ) - 1 + 1 = (k : ℤ) by omega] at h2
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have : ((n : ℝ) - 1) ≠ 0 := by have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
    calc jacobiWeight x * (goodmanSharmaCoeffFun n k h * ((n : ℝ) * ((n : ℝ) - 1) *
          (bernsteinBasis (n - 2) ((k : ℤ) - 2) x - 2 * bernsteinBasis (n - 2) ((k : ℤ) - 1) x +
            bernsteinBasis (n - 2) (k : ℤ) x)))
        = goodmanSharmaCoeffFun n k h * ((n : ℝ) * ((n : ℝ) - 1) *
            (jacobiWeight x * bernsteinBasis (n - 2) ((k : ℤ) - 2) x -
              2 * (jacobiWeight x * bernsteinBasis (n - 2) ((k : ℤ) - 1) x) +
              jacobiWeight x * bernsteinBasis (n - 2) (k : ℤ) x)) := by ring
      _ = _ := by rw [h1, h2, h3]; push_cast; field_simp; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hn_eq : n + 1 = (n - 1) + 2 := by omega
  have hs1 : ∑ k ∈ Finset.range (n + 1),
        goodmanSharmaCoeffFun n k h * ((k : ℝ) - 1) * ((n : ℝ) - (k : ℝ) + 1) *
          bernsteinBasis n ((k : ℤ) - 1) x =
      ∑ j ∈ Finset.Icc 1 (n - 1),
        (j : ℝ) * ((n : ℝ) - (j : ℝ)) * goodmanSharmaCoeffFun n (j + 1) h *
          bernsteinBasis n (j : ℤ) x := by
    rw [hn_eq, Finset.sum_range_succ', Finset.sum_range_succ',
      Icc_one_eq_image_range (n - 1),
      Finset.sum_image (fun a _ b _ hab ↦ Nat.succ.inj hab)]
    simp only [Nat.cast_zero, zero_sub, zero_add, Nat.cast_one, sub_self,
      bernsteinBasis_of_neg n (by omega : (-1 : ℤ) < 0), mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show (((r + 1 + 1 : ℕ) : ℤ) - 1) = ((r + 1 : ℕ) : ℤ) by omega]; push_cast; ring
  have hs2 : ∑ k ∈ Finset.range (n + 1),
        2 * goodmanSharmaCoeffFun n k h * (k : ℝ) * ((n : ℝ) - (k : ℝ)) *
          bernsteinBasis n (k : ℤ) x =
      ∑ j ∈ Finset.Icc 1 (n - 1),
        (j : ℝ) * ((n : ℝ) - (j : ℝ)) * (2 * goodmanSharmaCoeffFun n j h) *
          bernsteinBasis n (j : ℤ) x := by
    rw [hn_eq, Finset.sum_range_succ, Finset.sum_range_succ', Icc_one_eq_image_range (n - 1),
      Finset.sum_image (fun a _ b _ hab ↦ Nat.succ.inj hab),
      show (n : ℝ) - ((n - 1 + 1 : ℕ) : ℝ) = 0 by rw [show n - 1 + 1 = n by omega]; ring]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hs3 : ∑ k ∈ Finset.range (n + 1),
        goodmanSharmaCoeffFun n k h * ((k : ℝ) + 1) * ((n : ℝ) - (k : ℝ) - 1) *
          bernsteinBasis n ((k : ℤ) + 1) x =
      ∑ j ∈ Finset.Icc 1 (n - 1),
        (j : ℝ) * ((n : ℝ) - (j : ℝ)) * goodmanSharmaCoeffFun n (j - 1) h *
          bernsteinBasis n (j : ℤ) x := by
    rw [hn_eq, Finset.sum_range_succ, Finset.sum_range_succ, Icc_one_eq_image_range (n - 1),
      Finset.sum_image (fun a _ b _ hab ↦ Nat.succ.inj hab),
      bernsteinBasis_of_gt (by omega : (n : ℤ) < ((n - 1 + 1 : ℕ) : ℤ) + 1) x,
      show (n : ℝ) - ((n - 1 : ℕ) : ℝ) - 1 = 0 by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring]
    simp only [mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show ((r : ℤ) + 1) = ((r + 1 : ℕ) : ℤ) by omega, Nat.add_sub_cancel r 1]; push_cast; ring
  rw [hs1, hs2, hs3, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem bernsteinBasis_degree_elevate (m : ℕ) (j : ℤ) (x : ℝ) :
    bernsteinBasis m j x =
      (((m : ℝ) + 1 - (j : ℝ)) / ((m : ℝ) + 1)) * bernsteinBasis (m + 1) j x +
        (((j : ℝ) + 1) / ((m : ℝ) + 1)) * bernsteinBasis (m + 1) (j + 1) x := by
  by_cases hj0 : j < 0
  · rw [bernsteinBasis_of_neg m hj0 x, bernsteinBasis_of_neg (m + 1) hj0 x]
    rcases eq_or_lt_of_le (Int.le_sub_one_of_lt hj0) with rfl | hj1
    · simp
    · rw [bernsteinBasis_of_neg (m + 1) (by omega) x]; ring
  push Not at hj0; lift j to ℕ using hj0
  by_cases hjm : m < j
  · rw [bernsteinBasis_of_gt (Int.ofNat_lt.mpr hjm) x]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hjm) with rfl | hjgt
    · rw [show ((m : ℝ) + 1 - (((m + 1 : ℕ) : ℤ) : ℝ)) = 0 by push_cast; ring,
        bernsteinBasis_of_gt (by omega : ((m + 1 : ℕ) : ℤ) < ((m + 1 : ℕ) : ℤ) + 1) x]; ring
    · rw [bernsteinBasis_of_gt (by omega : ((m + 1 : ℕ) : ℤ) < (j : ℤ)) x,
        bernsteinBasis_of_gt (by omega : ((m + 1 : ℕ) : ℤ) < (j : ℤ) + 1) x]; ring
  push Not at hjm
  rw [show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by omega, bernsteinBasis_ofNat,
    bernsteinBasis_ofNat, bernsteinBasis_ofNat,
    show m + 1 - j = (m - j) + 1 by omega, show m + 1 - (j + 1) = m - j by omega,
    pow_succ, pow_succ]
  have h1_r : ((m : ℝ) + 1 - (j : ℝ)) * (((m + 1).choose j : ℕ) : ℝ) =
      ((m : ℝ) + 1) * ((m.choose j : ℕ) : ℝ) := by
    have h1' : ((m + 1 - j : ℕ) : ℝ) * (((m + 1).choose j : ℕ) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * ((m.choose j : ℕ) : ℝ) := by
      exact_mod_cast (by have h := succ_mul_choose_succ m (m - j)
                         rw [show m - j + 1 = m + 1 - j by omega] at h
                         rwa [← Nat.choose_symm (by omega : j ≤ m + 1), ← Nat.choose_symm hjm] :
        (m + 1 - j) * (m + 1).choose j = (m + 1) * m.choose j)
    rw [Nat.cast_sub (by omega : j ≤ m + 1)] at h1'; push_cast at h1' ⊢; linarith
  have h2_r : ((j : ℝ) + 1) * (((m + 1).choose (j + 1) : ℕ) : ℝ) =
      ((m : ℝ) + 1) * ((m.choose j : ℕ) : ℝ) := by exact_mod_cast succ_mul_choose_succ m j
  have : ((m : ℝ) + 1) ≠ 0 := by positivity
  field_simp; push_cast
  linear_combination -(x ^ j * (1 - x) ^ (m - j) * (1 - x)) * h1_r -
    (x ^ j * x * (1 - x) ^ (m - j)) * h2_r

private lemma goodmanSharmaCoeff_degree_elevate {k i : ℕ} (hk : 1 ≤ k) (hik : i ≤ k)
    (f : C(unitInterval, ℝ)) :
    goodmanSharmaCoeff k i f =
      (((k : ℝ) - (i : ℝ)) / (k : ℝ)) * goodmanSharmaCoeff (k + 1) i f +
        ((i : ℝ) / (k : ℝ)) * goodmanSharmaCoeff (k + 1) (i + 1) f := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hi0 : i = 0
  · subst hi0; simp; field_simp
  by_cases hiek : i = k
  · subst hiek; rw [goodmanSharmaCoeff_self (by omega), goodmanSharmaCoeff_self (by omega)]
    simp; field_simp
  rw [goodmanSharmaCoeff_of_lt hi0 (by omega), goodmanSharmaCoeff_of_lt hi0 (by omega),
    goodmanSharmaCoeff_of_lt (by omega) (by omega),
    intervalIntegral.integral_congr (fun t _ ↦ by
      have hel := bernsteinBasis_degree_elevate (k - 2) ((i : ℤ) - 1) t
      have hk_cast : ((k - 2 : ℕ) : ℝ) + 1 = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 2 ≤ k)]; push_cast; ring
      rw [show k - 2 + 1 = k + 1 - 2 by omega,
        show (i : ℤ) - 1 + 1 = ((i + 1 : ℕ) : ℤ) - 1 by omega,
        show ((k - 2 : ℕ) : ℝ) + 1 - (((i : ℤ) - 1 : ℤ) : ℝ) = (k : ℝ) - (i : ℝ) by
          rw [hk_cast]; push_cast; ring,
        show (((i : ℤ) - 1 : ℤ) : ℝ) + 1 = (i : ℝ) by push_cast; ring, hk_cast] at hel
      dsimp only; rw [hel]; ring :
      EqOn (fun t ↦ bernsteinBasis (k - 2) ((i : ℤ) - 1) t * evalUnit f t)
        (fun t ↦ (((k : ℝ) - (i : ℝ)) / ((k : ℝ) - 1)) *
            (bernsteinBasis (k + 1 - 2) ((i : ℤ) - 1) t * evalUnit f t) +
          ((i : ℝ) / ((k : ℝ) - 1)) *
            (bernsteinBasis (k + 1 - 2) (((i + 1 : ℕ) : ℤ) - 1) t * evalUnit f t)) _),
    intervalIntegral.integral_add
      ((intervalIntegrable_bernstein_mul_evalUnit _ _ f).const_mul _)
      ((intervalIntegrable_bernstein_mul_evalUnit _ _ f).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have : ((k : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr (by omega); linarith
  rw [show ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) by push_cast; ring]; field_simp

/-- Consecutive difference identity
$U_k f(x) - U_{k+1} f(x) = \frac{1}{k(k+1)} \widetilde{D} U_{k+1} f(x)$
(Parvanov--Popov 1994, Lemma 4.1). -/
theorem goodmanSharmaOp_diff_succ {k : ℕ} (hk : 1 ≤ k) (f : C(unitInterval, ℝ))
    (x : unitInterval) :
    goodmanSharmaOp k f x - goodmanSharmaOp (k + 1) f x =
      (1 / ((k : ℝ) * ((k : ℝ) + 1))) *
        weightedSecondDeriv (goodmanSharmaOp (k + 1) f) (x : ℝ) := by
  rcases x.2.1.eq_or_lt with hx0 | hx0
  · have : x = 0 := Subtype.ext hx0.symm; subst this
    simp only [Set.Icc.coe_zero, weightedSecondDeriv_zero, mul_zero,
      goodmanSharmaOp_apply, bernsteinBasis_zero_eval]
    rw [Finset.sum_eq_single 0 (fun _ _ hb ↦ by simp [hb])
        (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h),
      Finset.sum_eq_single 0 (fun _ _ hb ↦ by simp [hb])
        (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]; simp
  rcases x.2.2.eq_or_lt with hx1 | hx1
  · have : x = 1 := Subtype.ext hx1; subst this
    simp only [Set.Icc.coe_one, weightedSecondDeriv_one, mul_zero, goodmanSharmaOp_apply,
      bernsteinBasis_one_eval]
    rw [Finset.sum_eq_single k (fun k' _ hb ↦ by simp [show (k' : ℤ) ≠ (k : ℤ) by omega])
        (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h),
      Finset.sum_eq_single (k + 1)
        (fun k' _ hb ↦ by simp [show (k' : ℤ) ≠ (k : ℤ) + 1 by omega])
        (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]; simp [Nat.ne_of_gt hk]
  rw [← goodmanSharmaOpFun_evalUnit (k + 1) f,
    weightedSecondDeriv_goodmanSharmaOpFun_discrete (by omega : 2 ≤ k + 1) (evalUnit f) ⟨hx0, hx1⟩]
  simp only [goodmanSharmaOpFun_evalUnit, goodmanSharmaCoeffFun_evalUnit, Nat.add_sub_cancel k 1]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hUk : goodmanSharmaOp k f x =
      goodmanSharmaCoeff k 0 f * bernsteinBasis (k + 1) 0 (x : ℝ) +
        (∑ i ∈ Finset.Icc 1 k,
          (((i : ℝ) / ((k : ℝ) + 1)) * goodmanSharmaCoeff k (i - 1) f +
            (((k : ℝ) + 1 - (i : ℝ)) / ((k : ℝ) + 1)) * goodmanSharmaCoeff k i f) *
            bernsteinBasis (k + 1) (i : ℤ) (x : ℝ)) +
        goodmanSharmaCoeff k k f * bernsteinBasis (k + 1) ((k + 1 : ℕ) : ℤ) (x : ℝ) := by
    have hel : goodmanSharmaOp k f x =
        (∑ j ∈ Finset.range (k + 1), goodmanSharmaCoeff k j f *
            (((k : ℝ) + 1 - (j : ℝ)) / ((k : ℝ) + 1)) *
            bernsteinBasis (k + 1) (j : ℤ) (x : ℝ)) +
          (∑ j ∈ Finset.range (k + 1), goodmanSharmaCoeff k j f *
            (((j : ℝ) + 1) / ((k : ℝ) + 1)) *
            bernsteinBasis (k + 1) ((j + 1 : ℕ) : ℤ) (x : ℝ)) := by
      rw [goodmanSharmaOp_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [bernsteinBasis_degree_elevate k (j : ℤ) (x : ℝ)]; push_cast; ring
    rw [hel, Finset.sum_range_succ', Finset.sum_range_succ, Icc_one_eq_image_range k]
    simp only [Finset.sum_image (fun a _ b _ hab ↦ Nat.succ.inj hab),
      Nat.cast_zero, sub_zero, div_self hk1, mul_one]
    refine eq_of_sub_eq_zero ?_
    rw [show ∀ A B C D E : ℝ, ((A + B) + (C + D)) - (B + E + D) = (A + C) - E from
      fun _ _ _ _ _ ↦ by ring, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun r _ ↦ by rw [Nat.add_sub_cancel r 1]; push_cast; ring
  have hUk1 : goodmanSharmaOp (k + 1) f x =
      goodmanSharmaCoeff (k + 1) 0 f * bernsteinBasis (k + 1) 0 (x : ℝ) +
        (∑ i ∈ Finset.Icc 1 k,
          goodmanSharmaCoeff (k + 1) i f * bernsteinBasis (k + 1) (i : ℤ) (x : ℝ)) +
        goodmanSharmaCoeff (k + 1) (k + 1) f *
          bernsteinBasis (k + 1) ((k + 1 : ℕ) : ℤ) (x : ℝ) := by
    rw [goodmanSharmaOp_apply, Finset.sum_range_succ, Finset.sum_range_succ',
      Icc_one_eq_image_range k]
    simp only [Finset.sum_image (fun a _ b _ hab ↦ Nat.succ.inj hab), Nat.cast_zero]; ring
  rw [hUk, hUk1, show goodmanSharmaCoeff k 0 f = goodmanSharmaCoeff (k + 1) 0 f by simp,
    show goodmanSharmaCoeff k k f = goodmanSharmaCoeff (k + 1) (k + 1) f by
      rw [goodmanSharmaCoeff_self (by omega), goodmanSharmaCoeff_self (by omega)],
    show ∀ A B C D : ℝ, (A + B + C) - (A + D + C) = B - D from fun _ _ _ _ ↦ by ring,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_bounds := Finset.mem_Icc.mp hi
  rw [← sub_mul, ← mul_assoc]; congr 1
  rw [goodmanSharmaCoeff_degree_elevate hk (by omega : i - 1 ≤ k) f,
    goodmanSharmaCoeff_degree_elevate hk hi_bounds.2 f,
    Nat.sub_add_cancel hi_bounds.1, Nat.cast_sub hi_bounds.1]
  push_cast; field_simp; ring

end Papers.arxiv_2410_06908
