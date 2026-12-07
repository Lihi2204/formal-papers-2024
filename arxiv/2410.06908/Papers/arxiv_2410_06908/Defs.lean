module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Gadjev, Parvan Parvanov, Rumen
   Uluchev, "Higher Order Approximation of Functions by Modified Goodman-Sharma Operators",
   arXiv:2410.06908v2, https://arxiv.org/abs/2410.06908v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions for Modified Goodman--Sharma Operators and Weighted $K$-Functionals

Core mathematical definitions and basic API lemmas for the modified Goodman--Sharma operators
$\widetilde{U}_n$, weighted differential operator $\widetilde{D} g(x) = x(1-x) g''(x)$, weighted
Sobolev spaces $W^2(\varphi)[0, 1]$ and $W^2_0(\varphi)[0, 1]$, and Peetre-type $K$-functional
$K(f, t)$ on $C([0, 1])$.

## Main declarations

- `Papers.arxiv_2410_06908.evalUnit`: zero-extended evaluation of `f : C(unitInterval, ℝ)` on
  $\mathbb{R}$.
- `Papers.arxiv_2410_06908.bernsteinBasis`,
  `Papers.arxiv_2410_06908.bernsteinCentralMoment`: integer-indexed Bernstein basis polynomials
  $P_{n, k}(x)$ and central moments $\mu_{n, i}(x)$.
- `Papers.arxiv_2410_06908.jacobiWeight`,
  `Papers.arxiv_2410_06908.weightedSecondDerivFun`,
  `Papers.arxiv_2410_06908.weightedSecondDeriv`,
  `Papers.arxiv_2410_06908.iteratedWeightedSecondDeriv`: weight $\varphi(x) = x(1-x)$ and
  iterated differential operators $\widetilde{D}^\ell$.
- `Papers.arxiv_2410_06908.linftyUnitNorm`,
  `Papers.arxiv_2410_06908.InWeightedSobolevW2Fun`,
  `Papers.arxiv_2410_06908.InWeightedSobolevW2`,
  `Papers.arxiv_2410_06908.InWeightedSobolevW2Zero`: weighted Sobolev spaces
  $W^2(\varphi)[0, 1]$ and $W^2_0(\varphi)[0, 1]$.
- `Papers.arxiv_2410_06908.goodmanSharmaCoeff`,
  `Papers.arxiv_2410_06908.goodmanSharmaOp`,
  `Papers.arxiv_2410_06908.modifiedBernsteinBasis`,
  `Papers.arxiv_2410_06908.modifiedGoodmanSharmaOp`: genuine Bernstein--Durrmeyer /
  Goodman--Sharma operators $U_n$ and modified operators $\widetilde{U}_n$.
- `Papers.arxiv_2410_06908.goodmanSharmaKFunctional`: weighted $K$-functional $K(f, t)$.
- `Papers.arxiv_2410_06908.auxiliaryT`, `Papers.arxiv_2410_06908.auxiliaryPhi`,
  `Papers.arxiv_2410_06908.tailLambda`, `Papers.arxiv_2410_06908.tailTheta`,
  `Papers.arxiv_2410_06908.bernsteinTypeConst`: auxiliary polynomials, series, and constant
  $\widetilde{C} = 6.5 + \sqrt{6}$.

## Source correspondence

- `main.tex` (arXiv:2410.06908v2):
  Eqs. (1.1)--(1.6), Eq. (2.7), Eqs. (2.11)--(2.12), Eq. (4.2).
-/

public section

namespace Papers.arxiv_2410_06908

open Filter MeasureTheory Set
open scoped ENNReal Topology unitInterval

/-! ### Evaluation on the Unit Interval -/

/-- Zero-extended evaluation of a continuous function `f : C(unitInterval, ℝ)` on $\mathbb{R}$. -/
@[expose] noncomputable def evalUnit (f : C(unitInterval, ℝ)) (x : ℝ) : ℝ :=
  if hx : x ∈ unitInterval then f ⟨x, hx⟩ else 0

/-- Definitional unfolding of `evalUnit`. -/
lemma evalUnit_def (f : C(unitInterval, ℝ)) (x : ℝ) :
    evalUnit f x = if hx : x ∈ unitInterval then f ⟨x, hx⟩ else 0 := rfl

/-- Evaluation of `evalUnit` at a point of `unitInterval`. -/
@[simp]
lemma evalUnit_of_mem (f : C(unitInterval, ℝ)) {x : ℝ} (hx : x ∈ unitInterval) :
    evalUnit f x = f ⟨x, hx⟩ := by
  simp [evalUnit, hx]

/-- Evaluation of `evalUnit` at `0`. -/
lemma evalUnit_zero (f : C(unitInterval, ℝ)) : evalUnit f 0 = f 0 :=
  evalUnit_of_mem f unitInterval.zero_mem

/-- Evaluation of `evalUnit` at `1`. -/
lemma evalUnit_one (f : C(unitInterval, ℝ)) : evalUnit f 1 = f 1 :=
  evalUnit_of_mem f unitInterval.one_mem

/-- `evalUnit f` is continuous on `unitInterval`. -/
theorem continuousOn_evalUnit (f : C(unitInterval, ℝ)) :
    ContinuousOn (evalUnit f) unitInterval := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hEq : unitInterval.domRestrict (evalUnit f) = fun x : unitInterval ↦ f x := by
    ext x
    exact evalUnit_of_mem f x.2
  rw [hEq]
  exact f.continuous

/-- Pointwise bound for `evalUnit f` on `unitInterval` by the supremum norm `‖f‖`. -/
theorem abs_evalUnit_le_norm (f : C(unitInterval, ℝ)) {x : ℝ} (hx : x ∈ unitInterval) :
    |evalUnit f x| ≤ ‖f‖ := by
  rw [evalUnit_of_mem f hx]
  exact ContinuousMap.norm_coe_le_norm f ⟨x, hx⟩

/-- Linearity of `evalUnit` under addition on `unitInterval`. -/
lemma evalUnit_add_of_mem (f g : C(unitInterval, ℝ)) {x : ℝ} (hx : x ∈ unitInterval) :
    evalUnit (f + g) x = evalUnit f x + evalUnit g x := by
  simp [hx]

/-- Linearity of `evalUnit` under subtraction on `unitInterval`. -/
lemma evalUnit_sub_of_mem (f g : C(unitInterval, ℝ)) {x : ℝ} (hx : x ∈ unitInterval) :
    evalUnit (f - g) x = evalUnit f x - evalUnit g x := by
  simp [hx]

/-- Linearity of `evalUnit` under scalar multiplication on `unitInterval`. -/
lemma evalUnit_smul_of_mem (c : ℝ) (f : C(unitInterval, ℝ)) {x : ℝ} (hx : x ∈ unitInterval) :
    evalUnit (c • f) x = c * evalUnit f x := by
  simp [hx]

/-! ### Bernstein Basis Polynomials and Central Moments -/

/-- Integer-indexed Bernstein basis polynomial $P_{n, k}(x) = \binom{n}{k} x^k (1-x)^{n-k}$ for
$0 \le k \le n$, extended by $0$ for $k < 0$ or $k > n$. -/
@[expose] noncomputable def bernsteinBasis (n : ℕ) (k : ℤ) (x : ℝ) : ℝ :=
  if 0 ≤ k then (bernsteinPolynomial ℝ n k.toNat).eval x else 0

/-- Definitional unfolding of `bernsteinBasis`. -/
lemma bernsteinBasis_def (n : ℕ) (k : ℤ) (x : ℝ) :
    bernsteinBasis n k x =
      if 0 ≤ k then (bernsteinPolynomial ℝ n k.toNat).eval x else 0 := rfl

/-- `bernsteinBasis` vanishes for negative indices $k < 0$. -/
@[simp]
lemma bernsteinBasis_of_neg (n : ℕ) {k : ℤ} (hk : k < 0) (x : ℝ) :
    bernsteinBasis n k x = 0 := by
  simp [bernsteinBasis, not_le.mpr hk]

/-- Explicit formula for `bernsteinBasis` at natural-number indices. -/
@[simp]
lemma bernsteinBasis_ofNat (n k : ℕ) (x : ℝ) :
    bernsteinBasis n (k : ℤ) x = (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) := by
  simp [bernsteinBasis, bernsteinPolynomial]

/-- `bernsteinBasis` vanishes for indices $k > n$. -/
lemma bernsteinBasis_of_gt {n : ℕ} {k : ℤ} (hk : (n : ℤ) < k) (x : ℝ) :
    bernsteinBasis n k x = 0 := by
  by_cases h0 : 0 ≤ k
  · lift k to ℕ using h0
    have hlt : n < k := Int.ofNat_lt.mp hk
    simp [Nat.choose_eq_zero_of_lt hlt]
  · simp [bernsteinBasis, h0]

/-- `bernsteinBasis` agrees with Mathlib's `bernstein` on `unitInterval`. -/
lemma bernsteinBasis_eq_bernstein (n k : ℕ) (x : unitInterval) :
    bernsteinBasis n (k : ℤ) (x : ℝ) = bernstein n k x := by
  simp [bernstein_apply]

/-- Nonnegativity of `bernsteinBasis` on `unitInterval`. -/
theorem bernsteinBasis_nonneg {x : ℝ} (hx : x ∈ unitInterval) (n : ℕ) (k : ℤ) :
    0 ≤ bernsteinBasis n k x := by
  by_cases h0 : 0 ≤ k
  · lift k to ℕ using h0
    rw [bernsteinBasis_eq_bernstein n k ⟨x, hx⟩]
    exact bernstein_nonneg
  · simp [not_le.mp h0]

/-- Partition of unity for `bernsteinBasis`: $\sum_{k=0}^n P_{n, k}(x) = 1$. -/
theorem bernsteinBasis_sum (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), bernsteinBasis n (k : ℤ) x = 1 := by
  have h := (add_pow x (1 - x) n).symm
  simp only [add_sub_cancel, one_pow] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [bernsteinBasis_ofNat]
  ring

/-- Upper bound $P_{n, k}(x) \le 1$ on `unitInterval`. -/
theorem bernsteinBasis_le_one {x : ℝ} (hx : x ∈ unitInterval) (n : ℕ) (k : ℤ) :
    bernsteinBasis n k x ≤ 1 := by
  by_cases h0 : 0 ≤ k
  · lift k to ℕ using h0
    by_cases hkn : k ≤ n
    · have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)
      have hle : bernsteinBasis n (k : ℤ) x ≤
          ∑ j ∈ Finset.range (n + 1), bernsteinBasis n (j : ℤ) x :=
        Finset.single_le_sum (f := fun j : ℕ ↦ bernsteinBasis n (j : ℤ) x)
          (fun j _ ↦ bernsteinBasis_nonneg hx n (j : ℤ)) hmem
      exact hle.trans_eq (bernsteinBasis_sum n x)
    · rw [bernsteinBasis_of_gt (Int.ofNat_lt.mpr (not_le.mp hkn))]
      norm_num
  · have hneg : k < 0 := not_le.mp h0
    rw [bernsteinBasis_of_neg n hneg]
    norm_num

/-- Evaluation of `bernsteinBasis` at `0`. -/
lemma bernsteinBasis_zero_eval (n : ℕ) (k : ℤ) :
    bernsteinBasis n k 0 = if k = 0 then 1 else 0 := by
  by_cases h0 : 0 ≤ k
  · lift k to ℕ using h0
    simp only [bernsteinBasis, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast,
      bernsteinPolynomial.eval_at_0, Nat.cast_eq_zero]
  · have hneg : k < 0 := not_le.mp h0
    simp [hneg, hneg.ne]

/-- Evaluation of `bernsteinBasis` at `1`. -/
lemma bernsteinBasis_one_eval (n : ℕ) (k : ℤ) :
    bernsteinBasis n k 1 = if k = (n : ℤ) then 1 else 0 := by
  by_cases h0 : 0 ≤ k
  · lift k to ℕ using h0
    simp only [bernsteinBasis, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast,
      bernsteinPolynomial.eval_at_1, Nat.cast_inj]
  · have hneg : k < 0 := not_le.mp h0
    have hne : k ≠ (n : ℤ) := by omega
    simp [hneg, hne]

/-- Reflection symmetry $P_{n, k}(1 - x) = P_{n, n - k}(x)$. -/
theorem bernsteinBasis_symm (n : ℕ) (k : ℤ) (x : ℝ) :
    bernsteinBasis n k (1 - x) = bernsteinBasis n ((n : ℤ) - k) x := by
  by_cases hk0 : 0 ≤ k
  · lift k to ℕ using hk0
    by_cases hkn : k ≤ n
    · rw [← Int.ofNat_sub hkn]
      simp only [bernsteinBasis_ofNat]
      rw [Nat.choose_symm hkn, Nat.sub_sub_self hkn]
      ring
    · have hlt1 : (n : ℤ) < (k : ℤ) := Int.ofNat_lt.mpr (not_le.mp hkn)
      have hlt2 : (n : ℤ) - (k : ℤ) < 0 := by omega
      rw [bernsteinBasis_of_gt hlt1, bernsteinBasis_of_neg n hlt2]
  · have hkneg : k < 0 := not_le.mp hk0
    have hgt : (n : ℤ) < (n : ℤ) - k := by omega
    rw [bernsteinBasis_of_neg n hkneg, bernsteinBasis_of_gt hgt]

/-- Smoothness (`ContDiff ℝ (⊤ : ℕ∞)`) of `bernsteinBasis n k` on $\mathbb{R}$. -/
theorem contDiff_bernsteinBasis (n : ℕ) (k : ℤ) : ContDiff ℝ (⊤ : ℕ∞) (bernsteinBasis n k) := by
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    have heq : bernsteinBasis n (k : ℤ) =
        fun x : ℝ ↦ (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) := by
      ext x
      exact bernsteinBasis_ofNat n k x
    rw [heq]
    fun_prop
  · have heq : bernsteinBasis n k = fun _ ↦ (0 : ℝ) := by
      ext x
      simp [bernsteinBasis, hk]
    rw [heq]
    exact contDiff_const

private theorem iteratedDeriv_comp_iteratedDeriv (p : ℝ → ℝ) (r k : ℕ) :
    iteratedDeriv r (iteratedDeriv k p) = iteratedDeriv (r + k) p := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ, ih, Nat.succ_add, iteratedDeriv_succ]

private theorem contDiff_iteratedDeriv_of_infty {p : ℝ → ℝ} (hp : ContDiff ℝ (⊤ : ℕ∞) p) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv k p) := by
  rw [contDiff_infty]
  intro m
  apply contDiff_of_differentiable_iteratedDeriv
  intro r _
  rw [iteratedDeriv_comp_iteratedDeriv]
  have hd : ContDiff ℝ (r + k + 1 : ℕ) p := hp.of_le (by simp)
  exact hd.differentiable_iteratedDeriv (r + k) (by norm_cast; omega)

/-- `bernsteinBasis n k` is differentiable everywhere on $\mathbb{R}$. -/
theorem differentiable_bernsteinBasis (n : ℕ) (k : ℤ) : Differentiable ℝ (bernsteinBasis n k) :=
  ContDiff.differentiable (contDiff_bernsteinBasis n k) (by simp)

/-- `deriv (bernsteinBasis n k)` is differentiable everywhere on $\mathbb{R}$. -/
theorem differentiable_deriv_bernsteinBasis (n : ℕ) (k : ℤ) :
    Differentiable ℝ (deriv (bernsteinBasis n k)) := by
  rw [← iteratedDeriv_one]
  exact ContDiff.differentiable
    (contDiff_iteratedDeriv_of_infty (contDiff_bernsteinBasis n k) 1) (by simp)

/-- Central moments $\mu_{n, i}(x) = \sum_{k=0}^n \left(\frac{k}{n} - x\right)^i P_{n, k}(x)$
of the Bernstein operator. -/
@[expose] noncomputable def bernsteinCentralMoment (n i : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((k : ℝ) / (n : ℝ) - x) ^ i * bernsteinBasis n (k : ℤ) x

/-- Definitional unfolding of `bernsteinCentralMoment`. -/
lemma bernsteinCentralMoment_def (n i : ℕ) (x : ℝ) :
    bernsteinCentralMoment n i x =
      ∑ k ∈ Finset.range (n + 1), ((k : ℝ) / (n : ℝ) - x) ^ i * bernsteinBasis n (k : ℤ) x := rfl

/-! ### Jacobi Weight, Weighted Differential Operator, and Weighted Sobolev Spaces -/

/-- Jacobi weight function $\varphi(x) = x(1-x)$ on $\mathbb{R}$. -/
@[expose] def jacobiWeight (x : ℝ) : ℝ := x * (1 - x)

/-- Definitional unfolding of `jacobiWeight`. -/
lemma jacobiWeight_def (x : ℝ) : jacobiWeight x = x * (1 - x) := rfl

/-- `jacobiWeight` vanishes at `0`. -/
@[simp]
lemma jacobiWeight_zero : jacobiWeight 0 = 0 := by simp [jacobiWeight]

/-- `jacobiWeight` vanishes at `1`. -/
@[simp]
lemma jacobiWeight_one : jacobiWeight 1 = 0 := by simp [jacobiWeight]

/-- Reflection symmetry $\varphi(1 - x) = \varphi(x)$. -/
lemma jacobiWeight_symm (x : ℝ) : jacobiWeight (1 - x) = jacobiWeight x := by
  simp only [jacobiWeight]
  ring

/-- Positivity of `jacobiWeight` on $(0, 1)$. -/
lemma jacobiWeight_pos {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 0 < jacobiWeight x := by
  simp only [jacobiWeight]
  have h1 : 0 < x := hx.1
  have h2 : 0 < 1 - x := sub_pos.mpr hx.2
  positivity

/-- Nonnegativity of `jacobiWeight` on `unitInterval`. -/
lemma jacobiWeight_nonneg {x : ℝ} (hx : x ∈ unitInterval) : 0 ≤ jacobiWeight x := by
  simp only [jacobiWeight]
  have h1 : 0 ≤ x := hx.1
  have h2 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  positivity

/-- Upper bound $\varphi(x) \le 1/4$ on $\mathbb{R}$. -/
lemma jacobiWeight_le_quarter (x : ℝ) : jacobiWeight x ≤ 1 / 4 := by
  simp only [jacobiWeight]
  nlinarith [sq_nonneg (x - 1 / 2)]

/-- Weighted second-order differential operator $\widetilde{D} h(x) = \varphi(x) h''(x)$ on
$(0, 1)$, extended by $0$ outside $(0, 1)$. -/
@[expose] noncomputable def weightedSecondDerivFun (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ∈ Set.Ioo (0 : ℝ) 1 then jacobiWeight x * iteratedDeriv 2 h x else 0

/-- Definitional unfolding of `weightedSecondDerivFun`. -/
lemma weightedSecondDerivFun_def (h : ℝ → ℝ) (x : ℝ) :
    weightedSecondDerivFun h x =
      if x ∈ Set.Ioo (0 : ℝ) 1 then jacobiWeight x * iteratedDeriv 2 h x else 0 := rfl

/-- Evaluation of `weightedSecondDerivFun` on $(0, 1)$. -/
lemma weightedSecondDerivFun_of_mem_Ioo (h : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    weightedSecondDerivFun h x = jacobiWeight x * iteratedDeriv 2 h x := by
  simp [weightedSecondDerivFun, hx]

/-- Evaluation of `weightedSecondDerivFun` outside $(0, 1)$. -/
lemma weightedSecondDerivFun_of_notMem_Ioo (h : ℝ → ℝ) {x : ℝ} (hx : x ∉ Set.Ioo (0 : ℝ) 1) :
    weightedSecondDerivFun h x = 0 := by
  simp [weightedSecondDerivFun, hx]

/-- `weightedSecondDerivFun` vanishes at `0`. -/
@[simp]
lemma weightedSecondDerivFun_zero (h : ℝ → ℝ) : weightedSecondDerivFun h 0 = 0 :=
  weightedSecondDerivFun_of_notMem_Ioo h (by simp)

/-- `weightedSecondDerivFun` vanishes at `1`. -/
@[simp]
lemma weightedSecondDerivFun_one (h : ℝ → ℝ) : weightedSecondDerivFun h 1 = 0 :=
  weightedSecondDerivFun_of_notMem_Ioo h (by simp)

/-- Weighted second-order differential operator $\widetilde{D} g$ for `g : C(unitInterval, ℝ)`. -/
@[expose] noncomputable def weightedSecondDeriv (g : C(unitInterval, ℝ)) (x : ℝ) : ℝ :=
  weightedSecondDerivFun (evalUnit g) x

/-- Definitional unfolding of `weightedSecondDeriv`. -/
lemma weightedSecondDeriv_def (g : C(unitInterval, ℝ)) (x : ℝ) :
    weightedSecondDeriv g x = weightedSecondDerivFun (evalUnit g) x := rfl

/-- Evaluation of `weightedSecondDeriv` on $(0, 1)$. -/
lemma weightedSecondDeriv_of_mem_Ioo (g : C(unitInterval, ℝ)) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    weightedSecondDeriv g x = jacobiWeight x * iteratedDeriv 2 (evalUnit g) x :=
  weightedSecondDerivFun_of_mem_Ioo (evalUnit g) hx

/-- `weightedSecondDeriv` vanishes at `0`. -/
@[simp]
lemma weightedSecondDeriv_zero (g : C(unitInterval, ℝ)) : weightedSecondDeriv g 0 = 0 :=
  weightedSecondDerivFun_zero _

/-- `weightedSecondDeriv` vanishes at `1`. -/
@[simp]
lemma weightedSecondDeriv_one (g : C(unitInterval, ℝ)) : weightedSecondDeriv g 1 = 0 :=
  weightedSecondDerivFun_one _

/-- Iterated weighted differential operator $\widetilde{D}^\ell h$ defined by
$\widetilde{D}^0 h = h$ and $\widetilde{D}^{\ell+1} h = \widetilde{D}(\widetilde{D}^\ell h)$. -/
@[expose] noncomputable def iteratedWeightedSecondDeriv : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, h => h
  | m + 1, h => weightedSecondDerivFun (iteratedWeightedSecondDeriv m h)

/-- Zero-fold iteration of `weightedSecondDerivFun`. -/
@[simp]
lemma iteratedWeightedSecondDeriv_zero (h : ℝ → ℝ) :
    iteratedWeightedSecondDeriv 0 h = h := rfl

/-- Successor step of `iteratedWeightedSecondDeriv`. -/
@[simp]
lemma iteratedWeightedSecondDeriv_succ (m : ℕ) (h : ℝ → ℝ) :
    iteratedWeightedSecondDeriv (m + 1) h =
      weightedSecondDerivFun (iteratedWeightedSecondDeriv m h) := rfl

/-- `weightedSecondDerivFun` depends only on the restriction of `h` to $(0, 1)$. -/
theorem weightedSecondDerivFun_congr_Ioo {h₁ h₂ : ℝ → ℝ}
    (hEq : Set.EqOn h₁ h₂ (Set.Ioo (0 : ℝ) 1)) :
    weightedSecondDerivFun h₁ = weightedSecondDerivFun h₂ := by
  ext x
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
  · rw [weightedSecondDerivFun_of_mem_Ioo h₁ hx, weightedSecondDerivFun_of_mem_Ioo h₂ hx]
    congr 1
    exact
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) hEq).iteratedDeriv_eq 2
  · rw [weightedSecondDerivFun_of_notMem_Ioo h₁ hx,
      weightedSecondDerivFun_of_notMem_Ioo h₂ hx]

/-- `weightedSecondDerivFun` vanishes on the zero function. -/
@[simp]
lemma weightedSecondDerivFun_zero_fun : weightedSecondDerivFun (fun _ ↦ 0) = fun _ ↦ 0 := by
  ext x
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
  · simp [weightedSecondDerivFun_of_mem_Ioo _ hx]
  · simp [weightedSecondDerivFun_of_notMem_Ioo _ hx]

/-- `weightedSecondDerivFun` is linear under scalar multiplication. -/
theorem weightedSecondDerivFun_smul (c : ℝ) (h : ℝ → ℝ) :
    weightedSecondDerivFun (fun x ↦ c * h x) = fun x ↦ c * weightedSecondDerivFun h x := by
  ext x
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
  · rw [weightedSecondDerivFun_of_mem_Ioo _ hx, weightedSecondDerivFun_of_mem_Ioo _ hx]
    have hsmul : (fun t ↦ c * h t) = c • h := rfl
    rw [hsmul, iteratedDeriv_const_smul_field]
    simp only [smul_eq_mul]
    ring
  · simp [weightedSecondDerivFun_of_notMem_Ioo _ hx]

/-- `weightedSecondDerivFun` is additive for twice-differentiable functions on $(0, 1)$. -/
theorem weightedSecondDerivFun_add {h₁ h₂ : ℝ → ℝ}
    (hh₁ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 h₁ x)
    (hh₂ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 h₂ x) :
    weightedSecondDerivFun (fun x ↦ h₁ x + h₂ x) =
      fun x ↦ weightedSecondDerivFun h₁ x + weightedSecondDerivFun h₂ x := by
  ext x
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
  · rw [weightedSecondDerivFun_of_mem_Ioo _ hx, weightedSecondDerivFun_of_mem_Ioo _ hx,
      weightedSecondDerivFun_of_mem_Ioo _ hx]
    have hadd : (fun t ↦ h₁ t + h₂ t) = h₁ + h₂ := rfl
    rw [hadd, iteratedDeriv_add (hh₁ x hx) (hh₂ x hx)]
    ring
  · simp [weightedSecondDerivFun_of_notMem_Ioo _ hx]

/-- `weightedSecondDerivFun` is subtractive for twice-differentiable functions on $(0, 1)$. -/
theorem weightedSecondDerivFun_sub {h₁ h₂ : ℝ → ℝ}
    (hh₁ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 h₁ x)
    (hh₂ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 h₂ x) :
    weightedSecondDerivFun (fun x ↦ h₁ x - h₂ x) =
      fun x ↦ weightedSecondDerivFun h₁ x - weightedSecondDerivFun h₂ x := by
  ext x
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
  · rw [weightedSecondDerivFun_of_mem_Ioo _ hx, weightedSecondDerivFun_of_mem_Ioo _ hx,
      weightedSecondDerivFun_of_mem_Ioo _ hx]
    have hsub : (fun t ↦ h₁ t - h₂ t) = h₁ - h₂ := rfl
    rw [hsub, iteratedDeriv_sub (hh₁ x hx) (hh₂ x hx)]
    ring
  · simp [weightedSecondDerivFun_of_notMem_Ioo _ hx]

/-- $L^\infty([0, 1])$ essential supremum norm of a real-valued function on $(0, 1)$. -/
@[expose] noncomputable def linftyUnitNorm (h : ℝ → ℝ) : ℝ :=
  (eLpNorm h ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1))).toReal

/-- Definitional unfolding of `linftyUnitNorm`. -/
lemma linftyUnitNorm_def (h : ℝ → ℝ) :
    linftyUnitNorm h = (eLpNorm h ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1))).toReal := rfl

/-- Nonnegativity of `linftyUnitNorm`. -/
theorem linftyUnitNorm_nonneg (h : ℝ → ℝ) : 0 ≤ linftyUnitNorm h :=
  ENNReal.toReal_nonneg

/-- Upper bound for `linftyUnitNorm` from a uniform pointwise bound on $(0, 1)$. -/
theorem linftyUnitNorm_le_of_bound {h : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |h x| ≤ M) :
    linftyUnitNorm h ≤ M := by
  by_cases hm : AEStronglyMeasurable h (volume.restrict (Set.Ioo (0 : ℝ) 1))
  · rw [linftyUnitNorm_def, eLpNorm_exponent_top hm, eLpNormEssSup_eq_essSup_eNorm]
    have hae : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ‖h x‖ₑ ≤ ENNReal.ofReal M := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hb x hx)
    have hle : essSup (fun x ↦ ‖h x‖ₑ) (volume.restrict (Set.Ioo (0 : ℝ) 1)) ≤ ENNReal.ofReal M :=
      essSup_le_of_ae_le (ENNReal.ofReal M) hae
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hM)
  · rw [linftyUnitNorm_def, eLpNorm_of_not_aestronglyMeasurable hm]
    simpa using hM

/-- Pointwise bound for a continuous function on `unitInterval` by `linftyUnitNorm`. -/
theorem abs_le_linftyUnitNorm_of_continuousOn {h : ℝ → ℝ} (hc : ContinuousOn h unitInterval)
    {x : ℝ} (hx : x ∈ unitInterval) :
    |h x| ≤ linftyUnitNorm h := by
  have hm : AEStronglyMeasurable h (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (hc.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hc
  have htop : eLpNormEssSup h (volume.restrict (Set.Ioo (0 : ℝ) 1)) ≠ ⊤ := by
    rw [eLpNormEssSup_eq_essSup_eNorm]
    have hleC : essSup (fun y ↦ ‖h y‖ₑ) (volume.restrict (Set.Ioo (0 : ℝ) 1)) ≤
        ENNReal.ofReal (max C 0) := by
      refine essSup_le_of_ae_le (ENNReal.ofReal (max C 0)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal
        ((hC y (Ioo_subset_Icc_self hy)).trans (le_max_left _ _))
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hleC
  have hae : ∀ᵐ y ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), |h y| ≤ linftyUnitNorm h := by
    have hae0 := ae_le_eLpNormEssSup (f := h) (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
    filter_upwards [hae0] with y hy
    rw [Real.eNorm_eq_ofReal_abs] at hy
    have hy' : (ENNReal.ofReal |h y|).toReal ≤
        (eLpNormEssSup h (volume.restrict (Set.Ioo (0 : ℝ) 1))).toReal :=
      ENNReal.toReal_mono htop hy
    rw [ENNReal.toReal_ofReal (abs_nonneg _)] at hy'
    rw [linftyUnitNorm_def, eLpNorm_exponent_top hm]
    exact hy'
  have hIoo : ∀ y ∈ Set.Ioo (0 : ℝ) 1, |h y| ≤ linftyUnitNorm h := by
    intro y hy
    by_contra hgt
    push Not at hgt
    have hcont_y : ContinuousAt (fun z ↦ |h z|) y :=
      (hc.continuousAt (Icc_mem_nhds hy.1 hy.2)).norm
    have hmem_nhds : {z : ℝ | linftyUnitNorm h < |h z|} ∈ 𝓝 y :=
      hcont_y.preimage_mem_nhds (Ioi_mem_nhds hgt)
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.mem_nhds_iff.mp (Filter.inter_mem hmem_nhds (isOpen_Ioo.mem_nhds hy))
    have hnull : volume.restrict (Set.Ioo (0 : ℝ) 1) (Metric.ball y δ) = 0 := by
      rw [ae_iff] at hae
      refine measure_mono_null (fun z hz ↦ ?_) hae
      simp only [Set.mem_ofPred_eq, not_le]
      exact (hball hz).1
    have hsub : Metric.ball y δ ⊆ Set.Ioo (0 : ℝ) 1 := fun z hz ↦ (hball hz).2
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet, inter_eq_left.mpr hsub] at hnull
    exact (Metric.measure_ball_pos volume y hδ).ne' hnull
  rcases hx.1.eq_or_lt with rfl | hx0
  · have hseq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      have h1' : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
        simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using h1
      simpa [one_div] using h1'
    have hmem : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 2) ∈ Set.Ioo (0 : ℝ) 1 := by
      intro n
      refine ⟨by positivity, ?_⟩
      rw [div_lt_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hwithin : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝[unitInterval] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
        (Filter.Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hmem n))
    have hlim : Tendsto (fun n : ℕ ↦ |h ((1 : ℝ) / ((n : ℝ) + 2))|) atTop (𝓝 |h 0|) :=
      (hc.norm 0 unitInterval.zero_mem).tendsto.comp hwithin
    exact le_of_tendsto' hlim fun n ↦ hIoo _ (hmem n)
  rcases hx.2.eq_or_lt with rfl | hx1
  · have hseq : Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      have h1 :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have h1' : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
          simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using h1
        simpa [one_div] using h1'
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
    have hmem : ∀ n : ℕ, 1 - (1 : ℝ) / ((n : ℝ) + 2) ∈ Set.Ioo (0 : ℝ) 1 := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hlt : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ⟨sub_pos.mpr hlt, sub_lt_self 1 hpos⟩
    have hwithin :
        Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝[unitInterval] 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
        (Filter.Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hmem n))
    have hlim : Tendsto (fun n : ℕ ↦ |h (1 - (1 : ℝ) / ((n : ℝ) + 2))|) atTop (𝓝 |h 1|) :=
      (hc.norm 1 unitInterval.one_mem).tendsto.comp hwithin
    exact le_of_tendsto' hlim fun n ↦ hIoo _ (hmem n)
  exact hIoo x ⟨hx0, hx1⟩

/-- `linftyUnitNorm` of `evalUnit F` equals `‖F‖` for `F : C(unitInterval, ℝ)`. -/
theorem linftyUnitNorm_evalUnit_eq_norm (F : C(unitInterval, ℝ)) :
    linftyUnitNorm (evalUnit F) = ‖F‖ := by
  apply le_antisymm
  · exact linftyUnitNorm_le_of_bound (norm_nonneg F) fun x hx ↦
      abs_evalUnit_le_norm F (Ioo_subset_Icc_self hx)
  · rw [ContinuousMap.norm_le F (linftyUnitNorm_nonneg _)]
    intro x
    simpa [Real.norm_eq_abs, evalUnit_of_mem F x.2] using
      abs_le_linftyUnitNorm_of_continuousOn (continuousOn_evalUnit F) x.2

/-- Membership predicate for the weighted Sobolev space $W^2(\varphi)[0, 1]$ on real-valued
functions: $h \in C([0, 1])$, $h, h' \in AC_{loc}(0, 1)$, and
$\widetilde{D} h \in L^\infty(0, 1)$. -/
@[expose] def InWeightedSobolevW2Fun (h : ℝ → ℝ) : Prop :=
  ContinuousOn h unitInterval ∧
    (∀ a b : ℝ, 0 < a → a ≤ b → b < 1 →
      AbsolutelyContinuousOnInterval h a b ∧
        AbsolutelyContinuousOnInterval (deriv h) a b) ∧
    MemLp (weightedSecondDerivFun h) ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1))

/-- Definitional unfolding of `InWeightedSobolevW2Fun`. -/
lemma inWeightedSobolevW2Fun_def (h : ℝ → ℝ) :
    InWeightedSobolevW2Fun h =
      (ContinuousOn h unitInterval ∧
        (∀ a b : ℝ, 0 < a → a ≤ b → b < 1 →
          AbsolutelyContinuousOnInterval h a b ∧
            AbsolutelyContinuousOnInterval (deriv h) a b) ∧
        MemLp (weightedSecondDerivFun h) ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1))) := rfl

/-- Membership predicate $g \in W^2(\varphi)[0, 1]$ for `g : C(unitInterval, ℝ)`. -/
@[expose] def InWeightedSobolevW2 (g : C(unitInterval, ℝ)) : Prop :=
  InWeightedSobolevW2Fun (evalUnit g)

/-- Definitional unfolding of `InWeightedSobolevW2`. -/
lemma inWeightedSobolevW2_def (g : C(unitInterval, ℝ)) :
    InWeightedSobolevW2 g = InWeightedSobolevW2Fun (evalUnit g) := rfl

/-- Membership predicate $g \in W^2_0(\varphi)[0, 1]$: $g \in W^2(\varphi)[0, 1]$ and
$\lim_{x \to 0^+} \widetilde{D} g(x) = 0 = \lim_{x \to 1^-} \widetilde{D} g(x)$. -/
@[expose] def InWeightedSobolevW2Zero (g : C(unitInterval, ℝ)) : Prop :=
  InWeightedSobolevW2 g ∧
    Tendsto (weightedSecondDeriv g) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (weightedSecondDeriv g) (𝓝[<] 1) (𝓝 0)

/-- Definitional unfolding of `InWeightedSobolevW2Zero`. -/
lemma inWeightedSobolevW2Zero_def (g : C(unitInterval, ℝ)) :
    InWeightedSobolevW2Zero g =
      (InWeightedSobolevW2 g ∧
        Tendsto (weightedSecondDeriv g) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (weightedSecondDeriv g) (𝓝[<] 1) (𝓝 0)) := rfl

/-- The zero function belongs to $W^2(\varphi)[0, 1]$. -/
theorem inWeightedSobolevW2Fun_zero : InWeightedSobolevW2Fun (fun _ ↦ 0) := by
  refine ⟨continuousOn_const, fun a b _ _ _ ↦ ⟨?_, ?_⟩, ?_⟩
  · exact (contDiff_const (n := 1)).contDiffOn.absolutelyContinuousOnInterval
  · have h0 : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := by ext x; simp
    rw [h0]
    exact (contDiff_const (n := 1)).contDiffOn.absolutelyContinuousOnInterval
  · rw [weightedSecondDerivFun_zero_fun]
    exact MemLp.zero

/-- The zero element of `C(unitInterval, ℝ)` belongs to $W^2_0(\varphi)[0, 1]$. -/
theorem inWeightedSobolevW2Zero_zero : InWeightedSobolevW2Zero 0 := by
  have hev : evalUnit (0 : C(unitInterval, ℝ)) = fun _ ↦ 0 := by
    ext x
    by_cases hx : x ∈ unitInterval
    · simp [hx]
    · simp [evalUnit_def, hx]
  have hD : weightedSecondDeriv (0 : C(unitInterval, ℝ)) = fun _ ↦ 0 := by
    ext x
    rw [weightedSecondDeriv_def, hev, weightedSecondDerivFun_zero_fun]
  refine ⟨?_, ?_, ?_⟩
  · rw [inWeightedSobolevW2_def, hev]
    exact inWeightedSobolevW2Fun_zero
  · rw [hD]
    exact tendsto_const_nhds
  · rw [hD]
    exact tendsto_const_nhds

/-- Every smooth function `p : ℝ → ℝ` (`ContDiff ℝ (⊤ : ℕ∞) p`) satisfies
`InWeightedSobolevW2Fun p`. -/
theorem inWeightedSobolevW2Fun_of_contDiff {p : ℝ → ℝ} (hp : ContDiff ℝ (⊤ : ℕ∞) p) :
    InWeightedSobolevW2Fun p := by
  refine ⟨hp.continuous.continuousOn, fun a b _ _ _ ↦ ⟨?_, ?_⟩, ?_⟩
  · exact (hp.of_le (by simp)).contDiffOn.absolutelyContinuousOnInterval
  · have hd : ContDiff ℝ (⊤ : ℕ∞) (deriv p) := by
      rw [← iteratedDeriv_one]
      exact contDiff_iteratedDeriv_of_infty hp 1
    exact (hd.of_le (by simp)).contDiffOn.absolutelyContinuousOnInterval
  · have hcont_prod : Continuous (fun x : ℝ ↦ jacobiWeight x * iteratedDeriv 2 p x) :=
      (continuous_id.mul (continuous_const.sub continuous_id)).mul
        (hp.continuous_iteratedDeriv 2 (by simp))
    have hcomp : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont_prod.continuousOn
    have hae_meas : AEStronglyMeasurable (weightedSecondDerivFun p)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      refine hcont_prod.aestronglyMeasurable.congr ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      filter_upwards with x hx
      exact (weightedSecondDerivFun_of_mem_Ioo p hx).symm
    refine memLp_top_of_bound hae_meas (max C 0) ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards with x hx
    rw [weightedSecondDerivFun_of_mem_Ioo p hx, Real.norm_eq_abs]
    exact (hC x (Ioo_subset_Icc_self hx)).trans (le_max_left _ _)

/-- Restriction of a smooth function `p : ℝ → ℝ` (`ContDiff ℝ (⊤ : ℕ∞) p`) to `unitInterval`
belongs to $W^2_0(\varphi)[0, 1]$, and its $\widetilde{D}$-image belongs to $W^2(\varphi)[0, 1]$. -/
theorem restrictUnit_inWeightedSobolevW2Zero_of_contDiff {p : ℝ → ℝ} (hp : ContDiff ℝ (⊤ : ℕ∞) p) :
    let g : C(unitInterval, ℝ) :=
      ⟨unitInterval.domRestrict p, hp.continuous.continuousOn.domRestrict⟩
    InWeightedSobolevW2Zero g ∧ InWeightedSobolevW2Fun (weightedSecondDeriv g) := by
  intro g
  have hEq_Ioo : Set.EqOn (evalUnit g) p (Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    exact evalUnit_of_mem g (Ioo_subset_Icc_self hx)
  have hD_eq : weightedSecondDeriv g = weightedSecondDerivFun p := by
    ext x
    rw [weightedSecondDeriv_def, weightedSecondDerivFun_congr_Ioo hEq_Ioo]
  have h2_smooth : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv 2 p) :=
    contDiff_iteratedDeriv_of_infty hp 2
  have hprod_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ jacobiWeight x * iteratedDeriv 2 p x) :=
    (contDiff_id.mul (contDiff_const.sub contDiff_id)).mul h2_smooth
  have hD_Ioo : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      weightedSecondDerivFun p x = jacobiWeight x * iteratedDeriv 2 p x :=
    fun _ hx ↦ weightedSecondDerivFun_of_mem_Ioo p hx
  have hD_unit : Set.EqOn (weightedSecondDerivFun p)
      (fun x : ℝ ↦ jacobiWeight x * iteratedDeriv 2 p x) unitInterval := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | hx0
    · simp
    rcases hx.2.eq_or_lt with rfl | hx1
    · simp
    exact weightedSecondDerivFun_of_mem_Ioo p ⟨hx0, hx1⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [inWeightedSobolevW2_def, inWeightedSobolevW2Fun_def]
    refine ⟨continuousOn_evalUnit g, fun a b ha hab hb ↦ ⟨?_, ?_⟩, ?_⟩
    · have hcongr : Set.EqOn p (evalUnit g) (uIcc a b) := by
        intro x hx
        rw [uIcc_of_le hab] at hx
        exact (hEq_Ioo ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hb⟩).symm
      exact ((hp.of_le (by simp)).contDiffOn.absolutelyContinuousOnInterval).congr hcongr
    · have hder_eq : Set.EqOn (deriv p) (deriv (evalUnit g)) (uIcc a b) := by
        intro x hx
        rw [uIcc_of_le hab] at hx
        have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hb⟩
        exact (Filter.EventuallyEq.deriv_eq
          (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hxIoo) hEq_Ioo)).symm
      have hd : ContDiff ℝ (⊤ : ℕ∞) (deriv p) := by
        rw [← iteratedDeriv_one]
        exact contDiff_iteratedDeriv_of_infty hp 1
      exact (hd.of_le (by simp)).contDiffOn.absolutelyContinuousOnInterval.congr hder_eq
    · rw [weightedSecondDerivFun_congr_Ioo hEq_Ioo]
      exact (inWeightedSobolevW2Fun_of_contDiff hp).2.2
  · rw [hD_eq]
    have ht0 : Tendsto (fun x : ℝ ↦ jacobiWeight x * iteratedDeriv 2 p x) (𝓝[>] 0) (𝓝 0) := by
      have hc0 := hprod_smooth.continuous.continuousWithinAt (s := Set.Ioi 0) (x := 0)
      simpa [ContinuousWithinAt] using hc0
    refine ht0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with x hx
    exact (hD_Ioo x hx).symm
  · rw [hD_eq]
    have ht1 : Tendsto (fun x : ℝ ↦ jacobiWeight x * iteratedDeriv 2 p x) (𝓝[<] 1) (𝓝 0) := by
      have hc1 := hprod_smooth.continuous.continuousWithinAt (s := Set.Iio 1) (x := 1)
      simpa [ContinuousWithinAt] using hc1
    refine ht1.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with x hx
    exact (hD_Ioo x hx).symm
  · rw [hD_eq, inWeightedSobolevW2Fun_def]
    have hsm := inWeightedSobolevW2Fun_of_contDiff hprod_smooth
    refine ⟨hsm.1.congr hD_unit, fun a b ha hab hb ↦ ⟨?_, ?_⟩, ?_⟩
    · have hcongr : Set.EqOn (fun x : ℝ ↦ jacobiWeight x * iteratedDeriv 2 p x)
          (weightedSecondDerivFun p) (uIcc a b) := by
        intro x hx
        rw [uIcc_of_le hab] at hx
        exact (hD_Ioo x ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hb⟩).symm
      exact (hsm.2.1 a b ha hab hb).1.congr hcongr
    · have hder_eq : Set.EqOn (deriv (fun x : ℝ ↦ jacobiWeight x * iteratedDeriv 2 p x))
          (deriv (weightedSecondDerivFun p)) (uIcc a b) := by
        intro x hx
        rw [uIcc_of_le hab] at hx
        have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hb⟩
        exact (Filter.EventuallyEq.deriv_eq
          (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hxIoo) hD_Ioo)).symm
      exact (hsm.2.1 a b ha hab hb).2.congr hder_eq
    · rw [weightedSecondDerivFun_congr_Ioo hD_Ioo]
      exact hsm.2.2

/-! ### Goodman--Sharma Operators, Modified Operators, and Weighted $K$-Functional -/

/-- Coefficients $u_{n, k}(f)$ of the genuine Bernstein--Durrmeyer / Goodman--Sharma operator
$U_n f$. -/
@[expose] noncomputable def goodmanSharmaCoeff (n k : ℕ) (f : C(unitInterval, ℝ)) : ℝ :=
  if k = 0 then f 0
  else if k = n then f 1
  else ((n : ℝ) - 1) * ∫ t in (0 : ℝ)..1, bernsteinBasis (n - 2) ((k : ℤ) - 1) t * evalUnit f t

/-- Definitional unfolding of `goodmanSharmaCoeff`. -/
lemma goodmanSharmaCoeff_def (n k : ℕ) (f : C(unitInterval, ℝ)) :
    goodmanSharmaCoeff n k f =
      if k = 0 then f 0
      else if k = n then f 1
      else ((n : ℝ) - 1) *
        ∫ t in (0 : ℝ)..1, bernsteinBasis (n - 2) ((k : ℤ) - 1) t * evalUnit f t := rfl

/-- Boundary coefficient $u_{n, 0}(f) = f(0)$. -/
@[simp]
lemma goodmanSharmaCoeff_zero (n : ℕ) (f : C(unitInterval, ℝ)) :
    goodmanSharmaCoeff n 0 f = f 0 := by
  simp [goodmanSharmaCoeff]

/-- Boundary coefficient $u_{n, n}(f) = f(1)$ for $n \ne 0$. -/
@[simp]
lemma goodmanSharmaCoeff_self {n : ℕ} (hn : n ≠ 0) (f : C(unitInterval, ℝ)) :
    goodmanSharmaCoeff n n f = f 1 := by
  simp [goodmanSharmaCoeff, hn]

/-- Interior coefficient $u_{n, k}(f)$ for $0 < k < n$. -/
lemma goodmanSharmaCoeff_of_lt {n k : ℕ} (hk0 : k ≠ 0) (hkn : k < n) (f : C(unitInterval, ℝ)) :
    goodmanSharmaCoeff n k f =
      ((n : ℝ) - 1) *
        ∫ t in (0 : ℝ)..1, bernsteinBasis (n - 2) ((k : ℤ) - 1) t * evalUnit f t := by
  simp [goodmanSharmaCoeff, hk0, Nat.ne_of_lt hkn]

/-- Genuine Bernstein--Durrmeyer / Goodman--Sharma operator
$U_n f(x) = \sum_{k=0}^n u_{n, k}(f) P_{n, k}(x)$ on `C(unitInterval, ℝ)`. -/
@[expose] noncomputable def goodmanSharmaOp (n : ℕ) (f : C(unitInterval, ℝ)) :
    C(unitInterval, ℝ) :=
  ⟨fun x : unitInterval ↦
    ∑ k ∈ Finset.range (n + 1), goodmanSharmaCoeff n k f * bernsteinBasis n (k : ℤ) (x : ℝ),
    by
      have hterm : ∀ k ∈ Finset.range (n + 1),
          Continuous (fun x : unitInterval ↦
            goodmanSharmaCoeff n k f * bernsteinBasis n (k : ℤ) (x : ℝ)) :=
        fun k _ ↦ continuous_const.mul
          ((contDiff_bernsteinBasis n (k : ℤ)).continuous.comp continuous_subtype_val)
      fun_prop⟩

/-- Definitional unfolding of `goodmanSharmaOp`. -/
lemma goodmanSharmaOp_def (n : ℕ) (f : C(unitInterval, ℝ)) :
    goodmanSharmaOp n f =
      ⟨fun x : unitInterval ↦
        ∑ k ∈ Finset.range (n + 1), goodmanSharmaCoeff n k f * bernsteinBasis n (k : ℤ) (x : ℝ),
        (goodmanSharmaOp n f).continuous⟩ := rfl

/-- Pointwise evaluation of `goodmanSharmaOp n f`. -/
@[simp]
lemma goodmanSharmaOp_apply (n : ℕ) (f : C(unitInterval, ℝ)) (x : unitInterval) :
    goodmanSharmaOp n f x =
      ∑ k ∈ Finset.range (n + 1), goodmanSharmaCoeff n k f * bernsteinBasis n (k : ℤ) (x : ℝ) :=
  rfl

/-- Modified Bernstein basis polynomial
$\widetilde{P}_{n, k}(x) = P_{n, k}(x) - \frac{1}{n} \widetilde{D} P_{n, k}(x)$. -/
@[expose] noncomputable def modifiedBernsteinBasis (n : ℕ) (k : ℤ) (x : ℝ) : ℝ :=
  bernsteinBasis n k x - (1 / (n : ℝ)) * weightedSecondDerivFun (bernsteinBasis n k) x

/-- Definitional unfolding of `modifiedBernsteinBasis`. -/
lemma modifiedBernsteinBasis_def (n : ℕ) (k : ℤ) (x : ℝ) :
    modifiedBernsteinBasis n k x =
      bernsteinBasis n k x - (1 / (n : ℝ)) * weightedSecondDerivFun (bernsteinBasis n k) x := rfl

private lemma continuous_modifiedBernsteinBasis_unit (n : ℕ) (k : ℤ) :
    Continuous (fun x : unitInterval ↦ modifiedBernsteinBasis n k (x : ℝ)) := by
  have hEq : (fun x : unitInterval ↦ modifiedBernsteinBasis n k (x : ℝ)) =
      fun x : unitInterval ↦ bernsteinBasis n k (x : ℝ) -
        (1 / (n : ℝ)) * (jacobiWeight (x : ℝ) *
          iteratedDeriv 2 (bernsteinBasis n k) (x : ℝ)) := by
    ext x
    rw [modifiedBernsteinBasis_def]
    congr 2
    rcases x.2.1.eq_or_lt with hx0 | hx0
    · simp [← hx0]
    rcases x.2.2.eq_or_lt with hx1 | hx1
    · simp [hx1]
    exact weightedSecondDerivFun_of_mem_Ioo _ ⟨hx0, hx1⟩
  rw [hEq]
  have h1 : Continuous (fun x : unitInterval ↦ bernsteinBasis n k (x : ℝ)) :=
    (contDiff_bernsteinBasis n k).continuous.comp continuous_subtype_val
  have h2 : Continuous (fun x : unitInterval ↦
      jacobiWeight (x : ℝ) * iteratedDeriv 2 (bernsteinBasis n k) (x : ℝ)) :=
    ((continuous_id.mul (continuous_const.sub continuous_id)).mul
      ((contDiff_bernsteinBasis n k).continuous_iteratedDeriv 2 (by simp))).comp
      continuous_subtype_val
  exact h1.sub (continuous_const.mul h2)

/-- Modified Goodman--Sharma operator
$\widetilde{U}_n f(x) = \sum_{k=0}^n u_{n, k}(f) \widetilde{P}_{n, k}(x)$ on
`C(unitInterval, ℝ)`. -/
@[expose] noncomputable def modifiedGoodmanSharmaOp (n : ℕ) (f : C(unitInterval, ℝ)) :
    C(unitInterval, ℝ) :=
  ⟨fun x : unitInterval ↦
    ∑ k ∈ Finset.range (n + 1),
      goodmanSharmaCoeff n k f * modifiedBernsteinBasis n (k : ℤ) (x : ℝ),
    by
      have hterm : ∀ k ∈ Finset.range (n + 1),
          Continuous (fun x : unitInterval ↦
            goodmanSharmaCoeff n k f * modifiedBernsteinBasis n (k : ℤ) (x : ℝ)) :=
        fun k _ ↦ continuous_const.mul (continuous_modifiedBernsteinBasis_unit n (k : ℤ))
      fun_prop⟩

/-- Definitional unfolding of `modifiedGoodmanSharmaOp`. -/
lemma modifiedGoodmanSharmaOp_def (n : ℕ) (f : C(unitInterval, ℝ)) :
    modifiedGoodmanSharmaOp n f =
      ⟨fun x : unitInterval ↦
        ∑ k ∈ Finset.range (n + 1),
          goodmanSharmaCoeff n k f * modifiedBernsteinBasis n (k : ℤ) (x : ℝ),
        (modifiedGoodmanSharmaOp n f).continuous⟩ := rfl

/-- Pointwise evaluation of `modifiedGoodmanSharmaOp n f`. -/
@[simp]
lemma modifiedGoodmanSharmaOp_apply (n : ℕ) (f : C(unitInterval, ℝ)) (x : unitInterval) :
    modifiedGoodmanSharmaOp n f x =
      ∑ k ∈ Finset.range (n + 1),
        goodmanSharmaCoeff n k f * modifiedBernsteinBasis n (k : ℤ) (x : ℝ) :=
  rfl

/-- Weighted $K$-functional
$K(f, t) = \inf \{ \|f - g\| + t \|\widetilde{D}^2 g\| :
g \in W^2_0(\varphi)[0, 1], \ \widetilde{D} g \in W^2(\varphi)[0, 1] \}$. -/
@[expose] noncomputable def goodmanSharmaKFunctional (f : C(unitInterval, ℝ)) (t : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ g : C(unitInterval, ℝ), InWeightedSobolevW2Zero g ∧
    InWeightedSobolevW2Fun (weightedSecondDeriv g) ∧
    r = ‖f - g‖ + t * linftyUnitNorm (iteratedWeightedSecondDeriv 2 (evalUnit g))}

/-- Definitional unfolding of `goodmanSharmaKFunctional`. -/
lemma goodmanSharmaKFunctional_def (f : C(unitInterval, ℝ)) (t : ℝ) :
    goodmanSharmaKFunctional f t =
      sInf {r : ℝ | ∃ g : C(unitInterval, ℝ), InWeightedSobolevW2Zero g ∧
        InWeightedSobolevW2Fun (weightedSecondDeriv g) ∧
        r = ‖f - g‖ + t * linftyUnitNorm (iteratedWeightedSecondDeriv 2 (evalUnit g))} := rfl

private lemma nonempty_kFunctionalSet (f : C(unitInterval, ℝ)) (t : ℝ) :
    {r : ℝ | ∃ g : C(unitInterval, ℝ), InWeightedSobolevW2Zero g ∧
      InWeightedSobolevW2Fun (weightedSecondDeriv g) ∧
      r = ‖f - g‖ + t * linftyUnitNorm (iteratedWeightedSecondDeriv 2 (evalUnit g))}.Nonempty := by
  refine ⟨‖f - 0‖ + t * linftyUnitNorm (iteratedWeightedSecondDeriv 2 (evalUnit 0)),
    0, inWeightedSobolevW2Zero_zero, ?_, rfl⟩
  have hev : evalUnit (0 : C(unitInterval, ℝ)) = fun _ ↦ 0 := by
    ext x
    by_cases hx : x ∈ unitInterval
    · simp [hx]
    · simp [evalUnit_def, hx]
  have hD : weightedSecondDeriv (0 : C(unitInterval, ℝ)) = fun _ ↦ 0 := by
    ext x
    rw [weightedSecondDeriv_def, hev, weightedSecondDerivFun_zero_fun]
  rw [hD]
  exact inWeightedSobolevW2Fun_zero

/-- Nonnegativity $0 \le K(f, t)$ for $t \ge 0$. -/
theorem goodmanSharmaKFunctional_nonneg (f : C(unitInterval, ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ goodmanSharmaKFunctional f t := by
  refine le_csInf (nonempty_kFunctionalSet f t) ?_
  rintro r ⟨g, _, _, rfl⟩
  have h1 : 0 ≤ ‖f - g‖ := norm_nonneg _
  have h2 : 0 ≤ linftyUnitNorm (iteratedWeightedSecondDeriv 2 (evalUnit g)) :=
    linftyUnitNorm_nonneg _
  positivity

/-- Upper bound for `goodmanSharmaKFunctional f t` by any admissible test function `g`. -/
theorem goodmanSharmaKFunctional_le (f : C(unitInterval, ℝ)) {t : ℝ} (ht : 0 ≤ t)
    {g : C(unitInterval, ℝ)} (hg₀ : InWeightedSobolevW2Zero g)
    (hg₁ : InWeightedSobolevW2Fun (weightedSecondDeriv g)) :
    goodmanSharmaKFunctional f t ≤
      ‖f - g‖ + t * linftyUnitNorm (iteratedWeightedSecondDeriv 2 (evalUnit g)) := by
  refine csInf_le ⟨0, ?_⟩ ⟨g, hg₀, hg₁, rfl⟩
  rintro r ⟨g', _, _, rfl⟩
  have h1 : 0 ≤ ‖f - g'‖ := norm_nonneg _
  have h2 : 0 ≤ linftyUnitNorm (iteratedWeightedSecondDeriv 2 (evalUnit g')) :=
    linftyUnitNorm_nonneg _
  positivity

/-! ### Auxiliary Functions, Series, and Constants -/

/-- Auxiliary function $T_{n, k}(x)$ satisfying
$\widetilde{D} P_{n, k}(x) = T_{n, k}(x) P_{n, k}(x)$. -/
@[expose] noncomputable def auxiliaryT (n : ℕ) (k : ℤ) (x : ℝ) : ℝ :=
  (k : ℝ) * ((k : ℝ) - 1) * ((1 - x) / x) - 2 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) +
    ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) * (x / (1 - x))

/-- Definitional unfolding of `auxiliaryT`. -/
lemma auxiliaryT_def (n : ℕ) (k : ℤ) (x : ℝ) :
    auxiliaryT n k x =
      (k : ℝ) * ((k : ℝ) - 1) * ((1 - x) / x) - 2 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) +
        ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) * (x / (1 - x)) := rfl

/-- Auxiliary quadratic sum
$\Phi(\alpha) = \sum_{k=0}^n (\alpha - \frac{1}{n} T_{n, k}(x))^2 P_{n, k}(x)$. -/
@[expose] noncomputable def auxiliaryPhi (n : ℕ) (x α : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (α - (1 / (n : ℝ)) * auxiliaryT n (k : ℤ) x) ^ 2 * bernsteinBasis n (k : ℤ) x

/-- Definitional unfolding of `auxiliaryPhi`. -/
lemma auxiliaryPhi_def (n : ℕ) (x α : ℝ) :
    auxiliaryPhi n x α =
      ∑ k ∈ Finset.range (n + 1),
        (α - (1 / (n : ℝ)) * auxiliaryT n (k : ℤ) x) ^ 2 * bernsteinBasis n (k : ℤ) x := rfl

/-- Tail series $\lambda(n) = \sum_{k=n}^\infty \frac{1}{k^2(k+1)}$. -/
@[expose] noncomputable def tailLambda (n : ℕ) : ℝ :=
  ∑' k : ℕ, if n ≤ k then 1 / ((k : ℝ) ^ 2 * ((k : ℝ) + 1)) else 0

/-- Definitional unfolding of `tailLambda`. -/
lemma tailLambda_def (n : ℕ) :
    tailLambda n = ∑' k : ℕ, if n ≤ k then 1 / ((k : ℝ) ^ 2 * ((k : ℝ) + 1)) else 0 := rfl

/-- Tail series $\theta(n) = \sum_{k=n}^\infty \frac{1}{k^2(k+1)^2}$. -/
@[expose] noncomputable def tailTheta (n : ℕ) : ℝ :=
  ∑' k : ℕ, if n ≤ k then 1 / ((k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2) else 0

/-- Definitional unfolding of `tailTheta`. -/
lemma tailTheta_def (n : ℕ) :
    tailTheta n = ∑' k : ℕ, if n ≤ k then 1 / ((k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2) else 0 := rfl

/-- Constant $\widetilde{C} = 6.5 + \sqrt{6}$ in the Bernstein-type inequality. -/
@[expose] noncomputable def bernsteinTypeConst : ℝ := (13 / 2 : ℝ) + Real.sqrt 6

/-- Definitional unfolding of `bernsteinTypeConst`. -/
lemma bernsteinTypeConst_def : bernsteinTypeConst = (13 / 2 : ℝ) + Real.sqrt 6 := rfl

/-- Positivity of `bernsteinTypeConst`. -/
lemma bernsteinTypeConst_pos : 0 < bernsteinTypeConst := by
  rw [bernsteinTypeConst_def]
  positivity

end Papers.arxiv_2410_06908
