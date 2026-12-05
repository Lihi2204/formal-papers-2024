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

public import Papers.arxiv_2410_06908.Preliminaries

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Derivative Decomposition and Bounds for Modified Bernstein Basis Polynomials

Formalization of the derivative decomposition of $\widetilde{D} \widetilde{P}_{n, k}(x)$ and
the component estimates $a_n(x)$, $b_n(x)$, $c_n(x)$, and $d_n(x)$ used in the Bernstein-type
inequality, proved using standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_06908.termA`, `Papers.arxiv_2410_06908.termB`,
  `Papers.arxiv_2410_06908.termC`, `Papers.arxiv_2410_06908.auxiliaryA`,
  `Papers.arxiv_2410_06908.auxiliaryB`, `Papers.arxiv_2410_06908.auxiliaryC`,
  `Papers.arxiv_2410_06908.auxiliaryD`: individual terms and absolute sums in the expansion of
  $\widetilde{D} \widetilde{P}_{n, k}(x)$.
- `Papers.arxiv_2410_06908.weightedSecondDerivFun_modifiedBernsteinBasis_eq`: decomposition
  $\widetilde{D} \widetilde{P}_{n, k}(x) = -A_{n, k}(x) + B_{n, k}(x) + C_{n, k}(x)$ on
  $(0, 1)$.
- `Papers.arxiv_2410_06908.auxiliaryA_eq`, `Papers.arxiv_2410_06908.auxiliaryC_le`: exact
  identity $a_n(x) = 2(n - 1)$ and Cauchy--Schwarz bound $c_n(x) \le \sqrt{6}\,n$.
- `Papers.arxiv_2410_06908.sum_termB_eq`,
  `Papers.arxiv_2410_06908.auxiliaryB_eq_four_pred_add_two_max`,
  `Papers.arxiv_2410_06908.termB_neg_imp`: summation-by-parts identity and sign analysis of
  $B_{n, k}(x)$ on $(0, 1/2]$.

## Source correspondence

- `main.tex` (arXiv:2410.06908v1):
  Section 4, proof of Lemma 4.2 (`\label{le:4.2}`, `\eqref{eq:4.3}`, `\eqref{eq:4.4}`,
  `\eqref{eq:4.11}`).
-/

public section

namespace Papers.arxiv_2410_06908

open Filter Set
open scoped Topology unitInterval

/-! ### Expansion Terms and Auxiliary Sums -/

/-- First term $\frac{\varphi(x)}{n} T_{n, k}''(x) P_{n, k}(x)$ in the expansion of
$-\widetilde{D} \widetilde{P}_{n, k}(x)$. -/
noncomputable def termA (n : ℕ) (k : ℤ) (x : ℝ) : ℝ :=
  (jacobiWeight x / (n : ℝ)) * iteratedDeriv 2 (auxiliaryT n k) x * bernsteinBasis n k x

/-- Definitional unfolding of `termA`. -/
lemma termA_def (n : ℕ) (k : ℤ) (x : ℝ) :
    termA n k x =
      (jacobiWeight x / (n : ℝ)) * iteratedDeriv 2 (auxiliaryT n k) x *
        bernsteinBasis n k x := by rw [termA]

/-- Second term $-\frac{2\varphi(x)}{n} T_{n, k}'(x) P_{n, k}'(x)$ in the expansion of
$\widetilde{D} \widetilde{P}_{n, k}(x)$. -/
noncomputable def termB (n : ℕ) (k : ℤ) (x : ℝ) : ℝ :=
  -(2 * jacobiWeight x / (n : ℝ)) * deriv (auxiliaryT n k) x * deriv (bernsteinBasis n k) x

/-- Definitional unfolding of `termB`. -/
lemma termB_def (n : ℕ) (k : ℤ) (x : ℝ) :
    termB n k x =
      -(2 * jacobiWeight x / (n : ℝ)) * deriv (auxiliaryT n k) x *
        deriv (bernsteinBasis n k) x := by rw [termB]

/-- Third term $(1 - \frac{1}{n} T_{n, k}(x)) T_{n, k}(x) P_{n, k}(x)$ in the expansion of
$\widetilde{D} \widetilde{P}_{n, k}(x)$. -/
noncomputable def termC (n : ℕ) (k : ℤ) (x : ℝ) : ℝ :=
  (1 - (1 / (n : ℝ)) * auxiliaryT n k x) * auxiliaryT n k x * bernsteinBasis n k x

/-- Definitional unfolding of `termC`. -/
lemma termC_def (n : ℕ) (k : ℤ) (x : ℝ) :
    termC n k x =
      (1 - (1 / (n : ℝ)) * auxiliaryT n k x) * auxiliaryT n k x *
        bernsteinBasis n k x := by rw [termC]

/-- Sum $a_n(x) = \sum_{k=0}^n |A_{n, k}(x)|$. -/
noncomputable def auxiliaryA (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), |termA n (k : ℤ) x|

/-- Definitional unfolding of `auxiliaryA`. -/
lemma auxiliaryA_def (n : ℕ) (x : ℝ) :
    auxiliaryA n x = ∑ k ∈ Finset.range (n + 1), |termA n (k : ℤ) x| := by rw [auxiliaryA]

/-- Sum $b_n(x) = \sum_{k=0}^n |B_{n, k}(x)|$. -/
noncomputable def auxiliaryB (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), |termB n (k : ℤ) x|

/-- Definitional unfolding of `auxiliaryB`. -/
lemma auxiliaryB_def (n : ℕ) (x : ℝ) :
    auxiliaryB n x = ∑ k ∈ Finset.range (n + 1), |termB n (k : ℤ) x| := by rw [auxiliaryB]

/-- Sum $c_n(x) = \sum_{k=0}^n |C_{n, k}(x)|$. -/
noncomputable def auxiliaryC (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), |termC n (k : ℤ) x|

/-- Definitional unfolding of `auxiliaryC`. -/
lemma auxiliaryC_def (n : ℕ) (x : ℝ) :
    auxiliaryC n x = ∑ k ∈ Finset.range (n + 1), |termC n (k : ℤ) x| := by rw [auxiliaryC]

/-- Combined first-two-term sum $d_n(x) = \sum_{k=0}^n |-A_{n, k}(x) + B_{n, k}(x)|$. -/
noncomputable def auxiliaryD (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), |-termA n (k : ℤ) x + termB n (k : ℤ) x|

/-- Definitional unfolding of `auxiliaryD`. -/
lemma auxiliaryD_def (n : ℕ) (x : ℝ) :
    auxiliaryD n x =
      ∑ k ∈ Finset.range (n + 1), |-termA n (k : ℤ) x + termB n (k : ℤ) x| := by rw [auxiliaryD]

/-! ### Weighted Second Derivative Decomposition -/

private lemma hasDerivAt_deriv_auxiliaryT (n : ℕ) (k : ℤ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv (auxiliaryT n k)) (iteratedDeriv 2 (auxiliaryT n k) x) x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  let g : ℝ → ℝ := fun y ↦
    -((k : ℝ) * ((k : ℝ) - 1) / y ^ 2) +
      ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) / (1 - y) ^ 2
  have heq : deriv (auxiliaryT n k) =ᶠ[𝓝 x] g := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact deriv_auxiliaryT n k hy
  have hg : DifferentiableAt ℝ g x := by
    have hd1 : DifferentiableAt ℝ (fun y : ℝ ↦ (k : ℝ) * ((k : ℝ) - 1) / y ^ 2) x :=
      (differentiableAt_const _).div (differentiableAt_id.pow 2) (pow_ne_zero 2 hx0)
    have hd2 : DifferentiableAt ℝ
        (fun y : ℝ ↦ ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) / (1 - y) ^ 2) x :=
      (differentiableAt_const _).div
        (((differentiableAt_const (1 : ℝ)).sub differentiableAt_id).pow 2) (pow_ne_zero 2 hx1)
    exact hd1.neg.add hd2
  simpa [iteratedDeriv_succ, iteratedDeriv_one] using (hg.congr_of_eventuallyEq heq).hasDerivAt

/-- Expansion of $\widetilde{D} \widetilde{P}_{n, k}(x)$ on $(0, 1)$ into $-A + B + C$. -/
theorem weightedSecondDerivFun_modifiedBernsteinBasis_eq {n : ℕ} (hn : 2 ≤ n) (k : ℤ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    weightedSecondDerivFun (modifiedBernsteinBasis n k) x =
      -termA n k x + termB n k x + termC n k x := by
  let u : ℝ → ℝ := fun t ↦ 1 - (1 / (n : ℝ)) * auxiliaryT n k t
  let v : ℝ → ℝ := bernsteinBasis n k
  let f : ℝ → ℝ := fun t ↦ u t * v t
  let df : ℝ → ℝ := fun t ↦
    (-(1 / (n : ℝ)) * deriv (auxiliaryT n k) t) * v t + u t * deriv v t
  have hu_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt u (-(1 / (n : ℝ)) * deriv (auxiliaryT n k) t) t := by
    intro t ht
    have hT : HasDerivAt (auxiliaryT n k) (deriv (auxiliaryT n k) t) t := by
      rw [deriv_auxiliaryT n k ht]; exact hasDerivAt_auxiliaryT n k ht
    simpa [u] using (hasDerivAt_const t (1 : ℝ)).fun_sub (hT.const_mul (1 / (n : ℝ)))
  have heq_f : modifiedBernsteinBasis n k =ᶠ[𝓝 x] f := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    rw [modifiedBernsteinBasis_def, proposition_2_3_a_Ioo hn k ht]
    simp only [f, u, v]; ring
  have heq_df : deriv f =ᶠ[𝓝 x] df := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact ((hu_deriv t ht).fun_mul (differentiable_bernsteinBasis n k t).hasDerivAt).deriv
  have hv_x : HasDerivAt v (deriv v x) x := (differentiable_bernsteinBasis n k x).hasDerivAt
  have hT'_x : HasDerivAt (deriv (auxiliaryT n k)) (iteratedDeriv 2 (auxiliaryT n k) x) x :=
    hasDerivAt_deriv_auxiliaryT n k hx
  have hv'_x : HasDerivAt (deriv v) (iteratedDeriv 2 v x) x := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using
      (differentiable_deriv_bernsteinBasis n k x).hasDerivAt
  have hleft := (hT'_x.const_mul (-(1 / (n : ℝ)))).fun_mul hv_x
  have hright := (hu_deriv x hx).fun_mul hv'_x
  have h2_eq : iteratedDeriv 2 (modifiedBernsteinBasis n k) x =
      ((-(1 / (n : ℝ)) * iteratedDeriv 2 (auxiliaryT n k) x) * v x +
          (-(1 / (n : ℝ)) * deriv (auxiliaryT n k) x) * deriv v x) +
        ((-(1 / (n : ℝ)) * deriv (auxiliaryT n k) x) * deriv v x +
          u x * iteratedDeriv 2 v x) := by
    rw [heq_f.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one, heq_df.deriv_eq,
      (hleft.fun_add hright).deriv]
  have hP2 : jacobiWeight x * iteratedDeriv 2 v x = auxiliaryT n k x * v x := by
    rw [← weightedSecondDerivFun_of_mem_Ioo v hx]; exact proposition_2_3_a_Ioo hn k hx
  rw [weightedSecondDerivFun_of_mem_Ioo _ hx, h2_eq, termA_def, termB_def, termC_def]
  have hcalc : jacobiWeight x *
      (((-(1 / (n : ℝ)) * iteratedDeriv 2 (auxiliaryT n k) x) * v x +
          (-(1 / (n : ℝ)) * deriv (auxiliaryT n k) x) * deriv v x) +
        ((-(1 / (n : ℝ)) * deriv (auxiliaryT n k) x) * deriv v x +
          u x * iteratedDeriv 2 v x)) =
      -(jacobiWeight x / (n : ℝ)) * iteratedDeriv 2 (auxiliaryT n k) x * v x +
        -(2 * jacobiWeight x / (n : ℝ)) * deriv (auxiliaryT n k) x * deriv v x +
        u x * (jacobiWeight x * iteratedDeriv 2 v x) := by ring
  rw [hcalc, hP2]
  simp only [u, v]; ring

/-! ### Estimates for $a_n(x)$ and $c_n(x)$ -/

/-- Nonnegativity of `termA n k x` on $(0, 1)$ for $0 \le k \le n$. -/
theorem termA_nonneg {n : ℕ} {k : ℤ} (hk0 : 0 ≤ k) (hkn : k ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ termA n k x := by
  rw [termA_def]
  have hphi : 0 ≤ jacobiWeight x := (jacobiWeight_pos hx).le
  have hT2 : 0 ≤ iteratedDeriv 2 (auxiliaryT n k) x :=
    iteratedDeriv_two_auxiliaryT_nonneg k hk0 hkn hx
  have hP : 0 ≤ bernsteinBasis n k x := bernsteinBasis_nonneg (Ioo_subset_Icc_self hx) n k
  positivity

/-- Exact identity $a_n(x) = 2(n - 1)$ on $(0, 1)$ for $n \ge 2$. -/
theorem auxiliaryA_eq {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    auxiliaryA n x = 2 * ((n : ℝ) - 1) := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hsum : auxiliaryA n x = ∑ k ∈ Finset.range (n + 1), termA n (k : ℤ) x := by
    rw [auxiliaryA_def]
    refine Finset.sum_congr rfl fun k hk ↦ abs_of_nonneg (termA_nonneg
      (Int.natCast_nonneg k) (by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hx)
  have hterm : ∀ k ∈ Finset.range (n + 1), termA n (k : ℤ) x =
      (2 * jacobiWeight x / ((n : ℝ) * x ^ 3)) *
          ((k : ℝ) * ((k : ℝ) - 1) * bernsteinBasis n (k : ℤ) x) +
        (2 * jacobiWeight x / ((n : ℝ) * (1 - x) ^ 3)) *
          (((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) * bernsteinBasis n (k : ℤ) x) := by
    intro k _; rw [termA_def, iteratedDeriv_two_auxiliaryT n (k : ℤ) hx]
    simp only [Int.cast_natCast]; field_simp
  rw [hsum, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_mul_pred_bernsteinBasis, sum_sub_mul_pred_bernsteinBasis,
    jacobiWeight_def]
  field_simp; ring

/-- Upper bound $c_n(x) \le \sqrt{6}\,n$ on $(0, 1)$ for $n \ge 2$. -/
theorem auxiliaryC_le {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    auxiliaryC n x ≤ Real.sqrt 6 * (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let f : ℕ → ℝ := fun k ↦
    |1 - (1 / (n : ℝ)) * auxiliaryT n (k : ℤ) x| * Real.sqrt (bernsteinBasis n (k : ℤ) x)
  let g : ℕ → ℝ := fun k ↦
    |auxiliaryT n (k : ℤ) x| * Real.sqrt (bernsteinBasis n (k : ℤ) x)
  have hfg : auxiliaryC n x = ∑ k ∈ Finset.range (n + 1), f k * g k := by
    rw [auxiliaryC_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hP : 0 ≤ bernsteinBasis n (k : ℤ) x := bernsteinBasis_nonneg (Ioo_subset_Icc_self hx) n k
    rw [termC_def, abs_mul, abs_mul, abs_of_nonneg hP, ← Real.mul_self_sqrt hP]
    simp only [f, g]; ring
  have hf2 : ∑ k ∈ Finset.range (n + 1), f k ^ 2 = 3 - 2 / (n : ℝ) := by
    have ht : ∀ k ∈ Finset.range (n + 1), f k ^ 2 =
        (1 - (1 / (n : ℝ)) * auxiliaryT n (k : ℤ) x) ^ 2 * bernsteinBasis n (k : ℤ) x := by
      intro k _
      have hP := bernsteinBasis_nonneg (Ioo_subset_Icc_self hx) n (k : ℤ)
      simp only [f, mul_pow, sq_abs, Real.sq_sqrt hP]
    rw [Finset.sum_congr rfl ht, ← auxiliaryPhi_def, proposition_2_3_b (by omega) hx 1]; ring
  have hg2 : ∑ k ∈ Finset.range (n + 1), g k ^ 2 = (n : ℝ) ^ 2 * (2 - 2 / (n : ℝ)) := by
    have ht : ∀ k ∈ Finset.range (n + 1), g k ^ 2 = (n : ℝ) ^ 2 *
        ((0 - (1 / (n : ℝ)) * auxiliaryT n (k : ℤ) x) ^ 2 * bernsteinBasis n (k : ℤ) x) := by
      intro k _
      have hP := bernsteinBasis_nonneg (Ioo_subset_Icc_self hx) n (k : ℤ)
      simp only [g, mul_pow, sq_abs, Real.sq_sqrt hP]; field_simp; ring
    rw [Finset.sum_congr rfl ht, ← Finset.mul_sum, ← auxiliaryPhi_def,
      proposition_2_3_b (by omega) hx 0]; ring
  have hcs : auxiliaryC n x ^ 2 ≤ (3 - 2 / (n : ℝ)) * ((n : ℝ) ^ 2 * (2 - 2 / (n : ℝ))) := by
    rw [hfg, ← hf2, ← hg2]
    exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n + 1)) f g
  have hdiv1 : 2 / (n : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hn2
  have hdiv0 : 0 ≤ 2 / (n : ℝ) := by positivity
  have hprod : (3 - 2 / (n : ℝ)) * (2 - 2 / (n : ℝ)) ≤ 6 := by nlinarith
  have hsq : auxiliaryC n x ^ 2 ≤ (Real.sqrt 6 * (n : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    exact hcs.trans (by nlinarith [sq_nonneg (n : ℝ)])
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-! ### Reflection Symmetries -/

/-- Reflection symmetry $A_{n, k}(1 - x) = A_{n, n - k}(x)$ on $(0, 1)$. -/
theorem termA_symm {n : ℕ} {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ}
    (hk : k ≤ n) :
    termA n (k : ℤ) (1 - x) = termA n ((n - k : ℕ) : ℤ) x := by
  have hx' : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hx.2, sub_lt_self 1 hx.1⟩
  rw [termA_def, termA_def, jacobiWeight_symm, iteratedDeriv_two_auxiliaryT n (k : ℤ) hx',
    iteratedDeriv_two_auxiliaryT n ((n - k : ℕ) : ℤ) hx, bernsteinBasis_symm, ← Int.ofNat_sub hk]
  have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk
  simp only [Int.cast_natCast, hsub]; ring_nf

/-- Reflection symmetry $B_{n, k}(1 - x) = B_{n, n - k}(x)$ on $(0, 1)$. -/
theorem termB_symm {n : ℕ} {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ}
    (hk : k ≤ n) :
    termB n (k : ℤ) (1 - x) = termB n ((n - k : ℕ) : ℤ) x := by
  have hx' : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hx.2, sub_lt_self 1 hx.1⟩
  have hT' : deriv (auxiliaryT n (k : ℤ)) (1 - x) =
      -deriv (auxiliaryT n ((n - k : ℕ) : ℤ)) x := by
    rw [deriv_auxiliaryT n (k : ℤ) hx', deriv_auxiliaryT n ((n - k : ℕ) : ℤ) hx]
    have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk
    simp only [Int.cast_natCast, hsub]; ring_nf
  have hP' : deriv (bernsteinBasis n (k : ℤ)) (1 - x) =
      -deriv (bernsteinBasis n ((n - k : ℕ) : ℤ)) x := by
    let g : ℝ → ℝ := fun y ↦ bernsteinBasis n (k : ℤ) (1 - y)
    have hg_eq : g = bernsteinBasis n ((n - k : ℕ) : ℤ) := by
      ext y; simp only [g, bernsteinBasis_symm, ← Int.ofNat_sub hk]
    have hg_deriv : HasDerivAt g (deriv (bernsteinBasis n (k : ℤ)) (1 - x) * (-1)) x :=
      (differentiable_bernsteinBasis n (k : ℤ) (1 - x)).hasDerivAt.comp x
        (by simpa using (hasDerivAt_id x).const_sub 1)
    linarith [hg_deriv.deriv.symm.trans (congrArg (fun h ↦ deriv h x) hg_eq)]
  rw [termB_def, termB_def, jacobiWeight_symm, hT', hP']; ring

/-- Reflection symmetry $b_n(1 - x) = b_n(x)$ on $(0, 1)$. -/
theorem auxiliaryB_symm {n : ℕ} {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    auxiliaryB n (1 - x) = auxiliaryB n x := by
  rw [auxiliaryB_def, auxiliaryB_def]
  have hcongr : ∑ k ∈ Finset.range (n + 1), |termB n (k : ℤ) (1 - x)| =
      ∑ k ∈ Finset.range (n + 1), |termB n ((n + 1 - 1 - k : ℕ) : ℤ) x| := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [termB_symm hx hk', show n + 1 - 1 - k = n - k by omega]
  rw [hcongr, Finset.sum_range_reflect (fun k ↦ |termB n (k : ℤ) x|) (n + 1)]

/-- Reflection symmetry $d_n(1 - x) = d_n(x)$ on $(0, 1)$. -/
theorem auxiliaryD_symm {n : ℕ} {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    auxiliaryD n (1 - x) = auxiliaryD n x := by
  rw [auxiliaryD_def, auxiliaryD_def]
  have hcongr :
      ∑ k ∈ Finset.range (n + 1), |-termA n (k : ℤ) (1 - x) + termB n (k : ℤ) (1 - x)| =
        ∑ k ∈ Finset.range (n + 1),
          |-termA n ((n + 1 - 1 - k : ℕ) : ℤ) x + termB n ((n + 1 - 1 - k : ℕ) : ℤ) x| := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [termA_symm hx hk', termB_symm hx hk', show n + 1 - 1 - k = n - k by omega]
  rw [hcongr, Finset.sum_range_reflect
    (fun k ↦ |-termA n (k : ℤ) x + termB n (k : ℤ) x|) (n + 1)]

/-! ### Summation by Parts and Sign Analysis for $B_{n, k}(x)$ -/

/-- Signed sum identity $\sum_{k=0}^n B_{n, k}(x) = 4(n - 1)$ on $(0, 1)$ for $n \ge 2$. -/
theorem sum_termB_eq {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∑ k ∈ Finset.range (n + 1), termB n (k : ℤ) x = 4 * ((n : ℝ) - 1) := by
  have hn1 : 1 ≤ n := by omega
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
  have hfactor : ∑ k ∈ Finset.range (n + 1), termB n (k : ℤ) x =
      -(2 * jacobiWeight x / (n : ℝ)) *
        ∑ k ∈ Finset.range (n + 1),
          deriv (auxiliaryT n (k : ℤ)) x * deriv (bernsteinBasis n (k : ℤ)) x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [termB_def]; ring
  have hderivP :
      ∑ k ∈ Finset.range (n + 1),
        deriv (auxiliaryT n (k : ℤ)) x * deriv (bernsteinBasis n (k : ℤ)) x =
      (n : ℝ) * (∑ k ∈ Finset.range (n + 1),
          deriv (auxiliaryT n (k : ℤ)) x * bernsteinBasis (n - 1) ((k : ℤ) - 1) x -
        ∑ k ∈ Finset.range (n + 1),
          deriv (auxiliaryT n (k : ℤ)) x * bernsteinBasis (n - 1) (k : ℤ) x) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [deriv_bernsteinBasis hn1 (k : ℤ) x]; ring
  have hsum1 :
      ∑ k ∈ Finset.range (n + 1),
        deriv (auxiliaryT n (k : ℤ)) x * bernsteinBasis (n - 1) ((k : ℤ) - 1) x =
      ∑ k ∈ Finset.range n,
        deriv (auxiliaryT n ((k + 1 : ℕ) : ℤ)) x * bernsteinBasis (n - 1) (k : ℤ) x := by
    rw [Finset.sum_range_succ', bernsteinBasis_of_neg (n - 1) (by norm_num : ((0 : ℕ) : ℤ) - 1 < 0),
      mul_zero, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring]
  have hsum2 :
      ∑ k ∈ Finset.range (n + 1),
        deriv (auxiliaryT n (k : ℤ)) x * bernsteinBasis (n - 1) (k : ℤ) x =
      ∑ k ∈ Finset.range n,
        deriv (auxiliaryT n (k : ℤ)) x * bernsteinBasis (n - 1) (k : ℤ) x := by
    rw [Finset.sum_range_succ, bernsteinBasis_of_gt (by omega : ((n - 1 : ℕ) : ℤ) < (n : ℤ)),
      mul_zero, add_zero]
  have hdiff : ∀ k : ℕ,
      deriv (auxiliaryT n ((k + 1 : ℕ) : ℤ)) x - deriv (auxiliaryT n (k : ℤ)) x =
        (-2 / x ^ 2) * (k : ℝ) + (-2 / (1 - x) ^ 2) * (((n - 1 : ℕ) : ℝ) - (k : ℝ)) := by
    intro k
    rw [deriv_auxiliaryT n ((k + 1 : ℕ) : ℤ) hx, deriv_auxiliaryT n (k : ℤ) hx, hcast]
    push_cast; ring
  have hrange : Finset.range n = Finset.range (n - 1 + 1) := by congr 1; omega
  have hsbp :
      ∑ k ∈ Finset.range (n + 1),
        deriv (auxiliaryT n (k : ℤ)) x * deriv (bernsteinBasis n (k : ℤ)) x =
      (n : ℝ) * ((-2 / x ^ 2) * (((n - 1 : ℕ) : ℝ) * x) +
        (-2 / (1 - x) ^ 2) * (((n - 1 : ℕ) : ℝ) * (1 - x))) := by
    rw [hderivP, hsum1, hsum2, ← Finset.sum_sub_distrib, hrange]
    have hcongr :
        ∑ k ∈ Finset.range (n - 1 + 1),
          (deriv (auxiliaryT n ((k + 1 : ℕ) : ℤ)) x * bernsteinBasis (n - 1) (k : ℤ) x -
            deriv (auxiliaryT n (k : ℤ)) x * bernsteinBasis (n - 1) (k : ℤ) x) =
          ∑ k ∈ Finset.range (n - 1 + 1),
            ((-2 / x ^ 2) * ((k : ℝ) * bernsteinBasis (n - 1) (k : ℤ) x) +
              (-2 / (1 - x) ^ 2) *
                ((((n - 1 : ℕ) : ℝ) - (k : ℝ)) * bernsteinBasis (n - 1) (k : ℤ) x)) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [← sub_mul, hdiff k]; ring
    rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_mul_bernsteinBasis, sum_sub_mul_bernsteinBasis]
  rw [hfactor, hsbp, hcast, jacobiWeight_def]; field_simp; ring

/-- Identity $b_n(x) = 4(n - 1) + 2 \sum_{k=0}^n \max(-B_{n, k}(x), 0)$ on $(0, 1)$. -/
theorem auxiliaryB_eq_four_pred_add_two_max {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    auxiliaryB n x =
      4 * ((n : ℝ) - 1) + 2 * ∑ k ∈ Finset.range (n + 1), max (-termB n (k : ℤ) x) 0 := by
  have habs : ∀ r : ℝ, |r| = r + 2 * max (-r) 0 := fun r ↦ by
    rcases le_total r 0 with hr | hr
    · rw [abs_of_nonpos hr, max_eq_left (neg_nonneg.mpr hr)]; ring
    · rw [abs_of_nonneg hr, max_eq_right (neg_nonpos.mpr hr)]; ring
  rw [auxiliaryB_def]
  have hsplit : ∑ k ∈ Finset.range (n + 1), |termB n (k : ℤ) x| =
      ∑ k ∈ Finset.range (n + 1), (termB n (k : ℤ) x + 2 * max (-termB n (k : ℤ) x) 0) :=
    Finset.sum_congr rfl fun k _ ↦ habs (termB n (k : ℤ) x)
  rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, sum_termB_eq hn hx]

/-- Explicit derivative formula for `bernsteinBasis n k` when $1 \le k \le n - 1$. -/
theorem deriv_bernsteinBasis_interior {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (x : ℝ) :
    deriv (bernsteinBasis n (k : ℤ)) x =
      ((n.choose k : ℕ) : ℝ) * x ^ (k - 1) * (1 - x) ^ (n - k - 1) *
        ((k : ℝ) - (n : ℝ) * x) := by
  obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
  have heq : bernsteinBasis n (k : ℤ) =
      fun y : ℝ ↦ ((n.choose k : ℝ) * y ^ (j + 1)) * (1 - y) ^ (m + 1) := by
    ext y; rw [bernsteinBasis_ofNat, ← hj, hm]
  have h1 : HasDerivAt (fun y : ℝ ↦ (n.choose k : ℝ) * y ^ (j + 1))
      ((n.choose k : ℝ) * (((j + 1 : ℕ) : ℝ) * x ^ j)) x :=
    (hasDerivAt_pow (j + 1) x).const_mul (n.choose k : ℝ)
  have h2 : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ (m + 1))
      (((m + 1 : ℕ) : ℝ) * (1 - x) ^ m * (-1)) x :=
    (hasDerivAt_pow (m + 1) (1 - x)).comp x (by simpa using (hasDerivAt_id x).const_sub 1)
  have hprod := h1.fun_mul h2
  rw [← heq] at hprod
  rw [hprod.deriv, show k - 1 = j by omega, show n - k - 1 = m by omega,
    show (k : ℝ) = (j : ℝ) + 1 by rw [hj]; push_cast; ring,
    show (n : ℝ) = (j : ℝ) + 1 + ((m : ℝ) + 1) by
      rw [show n = (j + 1) + (m + 1) by omega]; push_cast; ring]
  push_cast; ring

/-- Weighted derivative identity $\varphi(x) P_{n, k}'(x) = (k - n x) P_{n, k}(x)$ for
$0 \le k \le n$ and $n \ge 1$. -/
theorem jacobiWeight_mul_deriv_bernsteinBasis {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (x : ℝ) :
    jacobiWeight x * deriv (bernsteinBasis n (k : ℤ)) x =
      ((k : ℝ) - (n : ℝ) * x) * bernsteinBasis n (k : ℤ) x := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with hkz | hk1
  · subst hkz
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have heq : bernsteinBasis n ((0 : ℕ) : ℤ) = fun y : ℝ ↦ (1 - y) ^ (m + 1) := by
      ext y; rw [bernsteinBasis_ofNat]; simp [hm]
    have hd : HasDerivAt (bernsteinBasis n ((0 : ℕ) : ℤ))
        (((m + 1 : ℕ) : ℝ) * (1 - x) ^ m * (-1)) x := by
      rw [heq]
      exact (hasDerivAt_pow (m + 1) (1 - x)).comp x
        (by simpa using (hasDerivAt_id x).const_sub 1)
    rw [hd.deriv, jacobiWeight_def, bernsteinBasis_ofNat]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, tsub_zero, Nat.cast_zero]
    rw [hm, pow_succ']; push_cast; ring
  · rcases eq_or_lt_of_le hk with hkn_eq | hkn
    · obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have heq : bernsteinBasis n (n : ℤ) = fun y : ℝ ↦ y ^ (m + 1) := by
        ext y; rw [bernsteinBasis_ofNat]; simp [hm]
      have hd : HasDerivAt (bernsteinBasis n (n : ℤ)) (((m + 1 : ℕ) : ℝ) * x ^ m) x := by
        rw [heq]; exact hasDerivAt_pow (m + 1) x
      rw [hkn_eq, hd.deriv, jacobiWeight_def, bernsteinBasis_ofNat]
      simp only [Nat.choose_self, Nat.cast_one, one_mul, tsub_self, pow_zero, mul_one]
      rw [hm, pow_succ']; push_cast; ring
    · rw [deriv_bernsteinBasis_interior hk1 (by omega) x, jacobiWeight_def,
        bernsteinBasis_ofNat,
        show x ^ k = x * x ^ (k - 1) by conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ'],
        show (1 - x) ^ (n - k) = (1 - x) * (1 - x) ^ (n - k - 1) by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n - k), pow_succ']]
      ring

private lemma termB_eq_of_le {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (x : ℝ) :
    termB n (k : ℤ) x =
      (2 / (n : ℝ)) * deriv (auxiliaryT n (k : ℤ)) x * ((n : ℝ) * x - (k : ℝ)) *
        bernsteinBasis n (k : ℤ) x := by
  have hj := jacobiWeight_mul_deriv_bernsteinBasis hn hk x
  rw [termB_def]
  calc
    -(2 * jacobiWeight x / (n : ℝ)) * deriv (auxiliaryT n (k : ℤ)) x *
        deriv (bernsteinBasis n (k : ℤ)) x =
        -(2 / (n : ℝ)) * deriv (auxiliaryT n (k : ℤ)) x *
          (jacobiWeight x * deriv (bernsteinBasis n (k : ℤ)) x) := by ring
    _ = -(2 / (n : ℝ)) * deriv (auxiliaryT n (k : ℤ)) x *
          (((k : ℝ) - (n : ℝ) * x) * bernsteinBasis n (k : ℤ) x) := by rw [hj]
    _ = (2 / (n : ℝ)) * deriv (auxiliaryT n (k : ℤ)) x * ((n : ℝ) * x - (k : ℝ)) *
          bernsteinBasis n (k : ℤ) x := by ring

/-- Nonnegativity of $B_{n, 0}(x)$ on $(0, 1)$ for $n \ge 2$. -/
theorem termB_nonneg_of_zero {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ termB n 0 x := by
  have hx0 : 0 ≤ x := hx.1.le
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hT' : 0 ≤ deriv (auxiliaryT n 0) x := by
    rw [deriv_auxiliaryT n 0 hx]
    simp only [Int.cast_zero, zero_mul, sub_zero, zero_div, neg_zero, zero_add]
    exact div_nonneg (by nlinarith) (by positivity)
  have hP := bernsteinBasis_nonneg (Ioo_subset_Icc_self hx) n 0
  have heq := termB_eq_of_le (by omega) (Nat.zero_le n) x
  simp only [Nat.cast_zero, sub_zero] at heq
  rw [heq]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hT') (by nlinarith)) hP

/-- Nonnegativity of $B_{n, k}(x)$ on $(0, 1/2]$ when $n \le 2k$. -/
theorem termB_nonneg_of_ge_half {n k : ℕ} (hn : 2 ≤ n) (hnk : n ≤ 2 * k) (hk : k ≤ n)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    0 ≤ termB n (k : ℤ) x := by
  have hx : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx1.trans_lt (by norm_num)⟩
  have hnk_real : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hnk
  have hlin : (n : ℝ) * x - (k : ℝ) ≤ 0 := by nlinarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hT'_le : deriv (auxiliaryT n (k : ℤ)) x ≤ 0 := by
    rw [deriv_auxiliaryT n (k : ℤ) hx]; simp only [Int.cast_natCast]
    have hcoeff_le : ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
      rcases eq_or_lt_of_le hk with rfl | hkn
      · simp only [sub_self, zero_mul]; nlinarith
      · have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show k + 1 ≤ n by omega)
        nlinarith
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hsq : x ^ 2 ≤ (1 - x) ^ 2 := by nlinarith
    have hdiv : ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) / (1 - x) ^ 2 ≤
        (k : ℝ) * ((k : ℝ) - 1) / x ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact mul_le_mul hcoeff_le hsq (by positivity) (by nlinarith)
    linarith
  have hprod := mul_nonneg_of_nonpos_of_nonpos hT'_le hlin
  have hP := bernsteinBasis_nonneg (Ioo_subset_Icc_self hx) n (k : ℤ)
  rw [termB_eq_of_le (by omega) hk x]
  have h2n : 0 ≤ (2 / (n : ℝ)) := by positivity
  exact mul_nonneg (by nlinarith) hP

private lemma deriv_auxiliaryT_mono_on_Ioo {n k : ℕ} (hk2 : 2 ≤ k) (hnk : 2 * k < n)
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Set.Ioo (0 : ℝ) 1) (hy₂ : y₂ ∈ Set.Ioo (0 : ℝ) 1) (hy : y₁ ≤ y₂) :
    deriv (auxiliaryT n (k : ℤ)) y₁ ≤ deriv (auxiliaryT n (k : ℤ)) y₂ := by
  rw [deriv_auxiliaryT n (k : ℤ) hy₁, deriv_auxiliaryT n (k : ℤ) hy₂]
  simp only [Int.cast_natCast]
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hn_real : 2 * (k : ℝ) < (n : ℝ) := by exact_mod_cast hnk
  have hc1 : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
  have hc2 : 0 ≤ ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) := by nlinarith
  have h1y1_pos : 0 < 1 - y₁ := sub_pos.mpr hy₁.2
  have h1y2_pos : 0 < 1 - y₂ := sub_pos.mpr hy₂.2
  have hp1 := div_le_div_of_nonneg_left hc1 (sq_pos_of_pos hy₁.1)
    (by nlinarith [hy₁.1, hy₂.1] : y₁ ^ 2 ≤ y₂ ^ 2)
  have hp2 := div_le_div_of_nonneg_left hc2 (sq_pos_of_pos h1y2_pos)
    (by nlinarith : (1 - y₂) ^ 2 ≤ (1 - y₁) ^ 2)
  linarith

/-- Sign characterization: if $B_{n, k}(x) < 0$ for $x \in (0, 1/2]$, then $1 \le k < n/2$,
$\frac{k - 1}{n} < x < \frac{k}{n}$, and $T_{n, k}'(x) > 0$ for $k \ge 2$. -/
theorem termB_neg_imp {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x ≤ 1 / 2) :
    termB n (k : ℤ) x < 0 →
      1 ≤ k ∧ 2 * k < n ∧ ((k : ℝ) - 1) / (n : ℝ) < x ∧ x < (k : ℝ) / (n : ℝ) ∧
        (2 ≤ k → 0 < deriv (auxiliaryT n (k : ℤ)) x) := by
  intro ht
  have hx : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx1.trans_lt (by norm_num)⟩
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq; simp only [Nat.cast_zero] at ht; linarith [termB_nonneg_of_zero hn hx]
  have hnk : 2 * k < n := by
    by_contra hle; exact (not_le_of_gt ht) (termB_nonneg_of_ge_half hn (by omega) hk hx0 hx1)
  have hP := bernsteinBasis_nonneg (Ioo_subset_Icc_self hx) n (k : ℤ)
  have hprod_neg : deriv (auxiliaryT n (k : ℤ)) x * ((n : ℝ) * x - (k : ℝ)) < 0 := by
    by_contra hnonneg; push Not at hnonneg
    have h2n : 0 ≤ (2 / (n : ℝ)) := by positivity
    have hB : 0 ≤ termB n (k : ℤ) x := by
      rw [termB_eq_of_le (by omega) hk x]; exact mul_nonneg (by nlinarith) hP
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rcases eq_or_lt_of_le hk1 with hkeq | hk2
  · subst hkeq
    have hn3_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 3 ≤ n by omega)
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hT' : 0 < deriv (auxiliaryT n (1 : ℤ)) x := by
      rw [deriv_auxiliaryT n (1 : ℤ) hx]; norm_num; exact div_pos (by nlinarith) (by positivity)
    have hlin : (n : ℝ) * x - 1 < 0 := by simp only [Nat.cast_one] at hprod_neg; nlinarith
    have hx_lt : x < (1 : ℝ) / (n : ℝ) := (lt_div_iff₀ hn_pos).mpr (by linarith)
    exact ⟨le_rfl, hnk, by simpa using hx0, by simpa using hx_lt, fun h2 ↦ by omega⟩
  · let y₀ : ℝ := ((k : ℝ) - 1) / (n : ℝ)
    let y₁ : ℝ := (k : ℝ) / (n : ℝ)
    have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hnk_real : 2 * (k : ℝ) < (n : ℝ) := by exact_mod_cast hnk
    have hy₀ : y₀ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith) hn_pos, (div_lt_one hn_pos).mpr (by linarith)⟩
    have hy₁ : y₁ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith) hn_pos, (div_lt_one hn_pos).mpr (by linarith)⟩
    have hy₀_mul : (n : ℝ) * y₀ = (k : ℝ) - 1 := by simp only [y₀]; field_simp [hn_pos.ne']
    have hy₁_mul : (n : ℝ) * y₁ = (k : ℝ) := by simp only [y₁]; field_simp [hn_pos.ne']
    have hT'_y₀ : deriv (auxiliaryT n (k : ℤ)) y₀ < 0 := by
      rw [deriv_auxiliaryT n (k : ℤ) hy₀]; simp only [Int.cast_natCast, y₀]
      have hk1' : (k : ℝ) - 1 ≠ 0 := by linarith
      have hnk1' : (n : ℝ) - (k : ℝ) + 1 ≠ 0 := by linarith
      have hn' : (n : ℝ) ≠ 0 := hn_pos.ne'
      have h1y0 : 1 - ((k : ℝ) - 1) / (n : ℝ) = ((n : ℝ) - (k : ℝ) + 1) / (n : ℝ) := by
        field_simp; ring
      have hrew : -((k : ℝ) * ((k : ℝ) - 1) / (((k : ℝ) - 1) / (n : ℝ)) ^ 2) +
            ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) /
              (1 - ((k : ℝ) - 1) / (n : ℝ)) ^ 2 =
          (n : ℝ) ^ 2 * (-((k : ℝ) / ((k : ℝ) - 1)) +
            ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) / ((n : ℝ) - (k : ℝ) + 1) ^ 2) := by
        rw [h1y0]; field_simp
      rw [hrew]
      have hleft : 1 < (k : ℝ) / ((k : ℝ) - 1) := (one_lt_div (by linarith)).mpr (by linarith)
      have hright : ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) /
          ((n : ℝ) - (k : ℝ) + 1) ^ 2 < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
      exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
    have hT'_y₁ : 0 < deriv (auxiliaryT n (k : ℤ)) y₁ := by
      rw [deriv_auxiliaryT n (k : ℤ) hy₁]; simp only [Int.cast_natCast, y₁]
      have hk0' : (k : ℝ) ≠ 0 := by linarith
      have hnk0' : (n : ℝ) - (k : ℝ) ≠ 0 := by linarith
      have hn' : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hy1_ne : (k : ℝ) / (n : ℝ) ≠ 0 := hy₁.1.ne'
      have h1y1_ne : 1 - (k : ℝ) / (n : ℝ) ≠ 0 := (sub_pos.mpr hy₁.2).ne'
      have hrew : -((k : ℝ) * ((k : ℝ) - 1) / ((k : ℝ) / (n : ℝ)) ^ 2) +
            ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) / (1 - (k : ℝ) / (n : ℝ)) ^ 2 =
          (n : ℝ) ^ 2 * (1 / (k : ℝ) - 1 / ((n : ℝ) - (k : ℝ))) := by field_simp; ring
      rw [hrew]
      exact mul_pos (by positivity)
        (sub_pos.mpr (one_div_lt_one_div_of_lt (by linarith) (by linarith)))
    have hy₀_lt_x : y₀ < x := by
      by_contra hle; push Not at hle
      have hT'_le := (deriv_auxiliaryT_mono_on_Ioo hk2 hnk hx hy₀ hle).trans_lt hT'_y₀
      have hlin_le : (n : ℝ) * x - (k : ℝ) < 0 := by
        linarith [mul_le_mul_of_nonneg_left hle hn_pos.le]
      nlinarith
    have hx_lt_y₁ : x < y₁ := by
      by_contra hle; push Not at hle
      have hT'_ge := hT'_y₁.trans_le (deriv_auxiliaryT_mono_on_Ioo hk2 hnk hy₁ hx hle)
      have hlin_ge : 0 ≤ (n : ℝ) * x - (k : ℝ) := by
        linarith [mul_le_mul_of_nonneg_left hle hn_pos.le]
      nlinarith
    have hlin_neg : (n : ℝ) * x - (k : ℝ) < 0 := by
      linarith [mul_lt_mul_of_pos_left hx_lt_y₁ hn_pos]
    exact ⟨hk1, hnk, hy₀_lt_x, hx_lt_y₁, fun _ ↦ by nlinarith⟩

end Papers.arxiv_2410_06908
