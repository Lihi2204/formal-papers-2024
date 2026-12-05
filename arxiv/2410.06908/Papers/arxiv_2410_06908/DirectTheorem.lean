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

public import Papers.arxiv_2410_06908.GoodmanSharmaProps
public import Papers.arxiv_2410_06908.Preliminaries

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Direct Theorem for Modified Goodman--Sharma Operators

Uniform operator norm bound $\|\widetilde{U}_n f\| \le \sqrt{3}\|f\|$, weighted Sobolev
Jackson-type inequality $\|\widetilde{U}_n f - f\| \le \frac{1}{n^2}\|\widetilde{D}^2 f\|$, and
direct $K$-functional estimate $\|\widetilde{U}_n f - f\| \le (1 + \sqrt{3}) K(f, 1/n^2)$, proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_06908.lemma_3_1`: uniform operator norm bound
  $\|\widetilde{U}_n f\| \le \sqrt{3}\,\|f\|$ for $n \ge 1$.
- `Papers.arxiv_2410_06908.lemma_3_2`: Jackson-type inequality
  $\|\widetilde{U}_n f - f\| \le \frac{1}{n^2} \|\widetilde{D}^2 f\|_{L^\infty}$ for $n \ge 1$,
  $f \in W^2_0(\varphi)[0, 1]$, and $\widetilde{D} f \in W^2(\varphi)[0, 1]$.
- `Papers.arxiv_2410_06908.theorem_1_1`: direct approximation inequality
  $\|\widetilde{U}_n f - f\| \le (1 + \sqrt{3}) K(f, 1/n^2)$ for $n \ge 2$ and $f \in C([0, 1])$.

## Source correspondence

- `main.tex` (arXiv:2410.06908v1):
  Section 3 (`le:3.1`, `le:3.2`, `\eqref{eq:3.1}`, `\eqref{eq:3.2}`, `\eqref{eq:3.3}`) and
  Section 1 Theorem `th:1.1`.
-/

public section

namespace Papers.arxiv_2410_06908

open Filter MeasureTheory Set
open scoped Topology unitInterval

private lemma weightedSecondDeriv_goodmanSharmaOp_one (f : C(unitInterval, ℝ)) :
    weightedSecondDeriv (goodmanSharmaOp 1 f) = 0 := by
  ext x
  rw [Pi.zero_apply]
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
  · rw [weightedSecondDeriv_of_mem_Ioo _ hx]
    have hEq : Set.EqOn (evalUnit (goodmanSharmaOp 1 f))
        (fun t : ℝ ↦ f 0 * (1 - t) + f 1 * t) (Set.Ioo (0 : ℝ) 1) := by
      intro t ht
      rw [evalUnit_of_mem _ (Ioo_subset_Icc_self ht), goodmanSharmaOp_apply,
        Finset.sum_range_succ, Finset.sum_range_one]
      rw [goodmanSharmaCoeff_zero, goodmanSharmaCoeff_self one_ne_zero,
        ← Nat.cast_zero, ← Nat.cast_one, bernsteinBasis_ofNat, bernsteinBasis_ofNat]
      simp
    have hD2 : iteratedDeriv 2 (evalUnit (goodmanSharmaOp 1 f)) x =
        iteratedDeriv 2 (fun t : ℝ ↦ f 0 * (1 - t) + f 1 * t) x :=
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) hEq).iteratedDeriv_eq 2
    have hderiv1 : deriv (fun t : ℝ ↦ f 0 * (1 - t) + f 1 * t) =
        fun _ : ℝ ↦ -f 0 + f 1 := by
      ext t
      have hd1 : HasDerivAt (fun s : ℝ ↦ f 0 * (1 - s)) (f 0 * (-1)) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).const_mul (f 0)
      have hd2 : HasDerivAt (fun s : ℝ ↦ f 1 * s) (f 1 * 1) t := by
        simpa using (hasDerivAt_id t).const_mul (f 1)
      simpa [mul_neg, mul_one] using (hd1.fun_add hd2).deriv
    rw [hD2, iteratedDeriv_succ, iteratedDeriv_one, hderiv1, deriv_const', mul_zero]
  · rw [weightedSecondDeriv_def, weightedSecondDerivFun_of_notMem_Ioo _ hx]

private lemma abs_goodmanSharmaCoeff_le {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    (f : C(unitInterval, ℝ)) :
    |goodmanSharmaCoeff n k f| ≤ ‖f‖ := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [goodmanSharmaCoeff_zero]
    exact ContinuousMap.norm_coe_le_norm f 0
  · by_cases hkn : k = n
    · subst hkn
      rw [goodmanSharmaCoeff_self (Nat.ne_of_gt hn)]
      exact ContinuousMap.norm_coe_le_norm f 1
    · have hklt : k < n := lt_of_le_of_ne hk hkn
      have hn2 : 2 ≤ n := by omega
      have hn1_nonneg : (0 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
        linarith
      rw [goodmanSharmaCoeff_of_lt hk0 hklt, abs_mul, abs_of_nonneg hn1_nonneg]
      have hint :
          |∫ t in (0 : ℝ)..1, bernsteinBasis (n - 2) ((k : ℤ) - 1) t * evalUnit f t| ≤
            ∫ t in (0 : ℝ)..1, bernsteinBasis (n - 2) ((k : ℤ) - 1) t * ‖f‖ := by
        rw [← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
          (((contDiff_bernsteinBasis (n - 2) ((k : ℤ) - 1)).continuous.mul
            continuous_const).intervalIntegrable 0 1)
        rw [← ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have htu : t ∈ unitInterval := Ioc_subset_Icc_self ht
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (bernsteinBasis_nonneg htu (n - 2) ((k : ℤ) - 1))]
        exact mul_le_mul_of_nonneg_left (abs_evalUnit_le_norm f htu)
          (bernsteinBasis_nonneg htu (n - 2) ((k : ℤ) - 1))
      have hbeta := integral_bernsteinBasis_mul_pow hn2 (Nat.one_le_iff_ne_zero.mpr hk0)
        (by omega : k ≤ n - 1) 0
      simp only [Finset.range_zero, Finset.prod_empty, div_one, pow_zero, mul_one] at hbeta
      calc ((n : ℝ) - 1) *
            |∫ t in (0 : ℝ)..1, bernsteinBasis (n - 2) ((k : ℤ) - 1) t * evalUnit f t|
          ≤ (((n : ℝ) - 1) *
              ∫ t in (0 : ℝ)..1, bernsteinBasis (n - 2) ((k : ℤ) - 1) t) * ‖f‖ := by
            rw [mul_assoc, ← intervalIntegral.integral_mul_const]
            exact mul_le_mul_of_nonneg_left hint hn1_nonneg
        _ = ‖f‖ := by rw [hbeta, one_mul]

/-- **Lemma 3.1**: Uniform operator norm bound $\|\widetilde{U}_n f\| \le \sqrt{3}\,\|f\|$
for $n \ge 1$ and $f \in C([0, 1])$ (`main.tex` `le:3.1`, `\eqref{eq:3.1}`). -/
theorem lemma_3_1 {n : ℕ} (hn : 1 ≤ n) (f : C(unitInterval, ℝ)) :
    ‖modifiedGoodmanSharmaOp n f‖ ≤ Real.sqrt 3 * ‖f‖ := by
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  by_cases hn1 : n = 1
  · subst hn1
    have heq : modifiedGoodmanSharmaOp 1 f = goodmanSharmaOp 1 f := by
      ext x
      rw [modifiedGoodmanSharmaOp_apply_eq_sub 1 f x,
        weightedSecondDeriv_goodmanSharmaOp_one f, Pi.zero_apply, mul_zero, sub_zero]
    rw [heq]
    exact (norm_goodmanSharmaOp_le (le_refl 1) f).trans
      (le_mul_of_one_le_left (norm_nonneg f) hsqrt_ge)
  · have hn2 : 2 ≤ n := by omega
    rw [ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg 3) (norm_nonneg f))]
    intro x
    rw [Real.norm_eq_abs]
    rcases x.2.1.eq_or_lt with hx0 | hx0
    · have hx_eq : x = 0 := Subtype.ext hx0.symm
      subst hx_eq
      rw [modifiedGoodmanSharmaOp_apply_eq_sub n f 0, Set.Icc.coe_zero,
        weightedSecondDeriv_zero, mul_zero, sub_zero]
      have hU0 : goodmanSharmaOp n f 0 = f 0 := by
        rw [goodmanSharmaOp_apply,
          Finset.sum_eq_single 0 (fun _ _ hb ↦ by simp [bernsteinBasis_zero_eval, hb])
            (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
        simp [bernsteinBasis_zero_eval]
      rw [hU0]
      exact (ContinuousMap.norm_coe_le_norm f 0).trans
        (le_mul_of_one_le_left (norm_nonneg f) hsqrt_ge)
    rcases x.2.2.eq_or_lt with hx1 | hx1
    · have hx_eq : x = 1 := Subtype.ext hx1
      subst hx_eq
      rw [modifiedGoodmanSharmaOp_apply_eq_sub n f 1, Set.Icc.coe_one,
        weightedSecondDeriv_one, mul_zero, sub_zero]
      have hU1 : goodmanSharmaOp n f 1 = f 1 := by
        rw [goodmanSharmaOp_apply, Finset.sum_eq_single n
          (fun b _ hb ↦ by simp [bernsteinBasis_one_eval, show (b : ℤ) ≠ (n : ℤ) by omega])
          (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
        simp [bernsteinBasis_one_eval, Nat.ne_of_gt hn]
      rw [hU1]
      exact (ContinuousMap.norm_coe_le_norm f 1).trans
        (le_mul_of_one_le_left (norm_nonneg f) hsqrt_ge)
    have hxIoo : (x : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
    let c : ℕ → ℝ := fun k ↦ 1 - (1 / (n : ℝ)) * auxiliaryT n (k : ℤ) (x : ℝ)
    let p : ℕ → ℝ := fun k ↦ bernsteinBasis n (k : ℤ) (x : ℝ)
    have hp_nonneg : ∀ k : ℕ, 0 ≤ p k := fun k ↦ bernsteinBasis_nonneg x.2 n (k : ℤ)
    have hP_eq : ∀ k : ℕ,
        modifiedBernsteinBasis n (k : ℤ) (x : ℝ) = c k * p k := fun k ↦ by
      rw [modifiedBernsteinBasis_def, proposition_2_3_a_Ioo hn2 (k : ℤ) hxIoo]
      dsimp [c, p]
      ring
    have hsum_abs_le :
        ∑ k ∈ Finset.range (n + 1), |c k| * p k ≤ Real.sqrt 3 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n + 1))
        (fun k ↦ |c k| * Real.sqrt (p k)) (fun k ↦ Real.sqrt (p k))
      have hleft :
          ∑ k ∈ Finset.range (n + 1), (|c k| * Real.sqrt (p k)) * Real.sqrt (p k) =
            ∑ k ∈ Finset.range (n + 1), |c k| * p k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_assoc, Real.mul_self_sqrt (hp_nonneg k)]
      have hright1 :
          ∑ k ∈ Finset.range (n + 1), (|c k| * Real.sqrt (p k)) ^ 2 =
            auxiliaryPhi n (x : ℝ) 1 := by
        rw [auxiliaryPhi_def]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_pow, sq_abs, Real.sq_sqrt (hp_nonneg k)]
      have hright2 : ∑ k ∈ Finset.range (n + 1), (Real.sqrt (p k)) ^ 2 = 1 := by
        rw [← bernsteinBasis_sum n (x : ℝ)]
        refine Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (hp_nonneg k)
      rw [hleft, hright1, hright2, mul_one, proposition_2_3_b hn hxIoo 1] at hcs
      have hphi_le : (1 : ℝ) ^ 2 + 2 - 2 / (n : ℝ) ≤ 3 := by
        have hpos : (0 : ℝ) < 2 / (n : ℝ) := by positivity
        linarith
      exact Real.le_sqrt_of_sq_le (hcs.trans hphi_le)
    rw [modifiedGoodmanSharmaOp_apply]
    calc |∑ k ∈ Finset.range (n + 1),
            goodmanSharmaCoeff n k f * modifiedBernsteinBasis n (k : ℤ) (x : ℝ)|
        ≤ ∑ k ∈ Finset.range (n + 1),
            |goodmanSharmaCoeff n k f * modifiedBernsteinBasis n (k : ℤ) (x : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range (n + 1), |goodmanSharmaCoeff n k f| * (|c k| * p k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hP_eq k, abs_mul, abs_mul, abs_of_nonneg (hp_nonneg k)]
      _ ≤ ∑ k ∈ Finset.range (n + 1), ‖f‖ * (|c k| * p k) :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
            (abs_goodmanSharmaCoeff_le hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) f)
            (mul_nonneg (abs_nonneg _) (hp_nonneg k))
      _ = ‖f‖ * ∑ k ∈ Finset.range (n + 1), |c k| * p k := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖f‖ * Real.sqrt 3 := mul_le_mul_of_nonneg_left hsum_abs_le (norm_nonneg f)
      _ = Real.sqrt 3 * ‖f‖ := mul_comm _ _

private lemma tailLambda_le_one_div_sq {n : ℕ} (hn : 1 ≤ n) :
    tailLambda n ≤ 1 / (n : ℝ) ^ 2 := by
  by_cases hn1 : n = 1
  · subst hn1
    have h1 : HasSum (fun k : ℕ ↦ if k = 1 then (1 / 2 : ℝ) else 0) (1 / 2) :=
      hasSum_ite_eq 1 (1 / 2 : ℝ)
    have h2 : HasSum (fun k : ℕ ↦ if 2 ≤ k then 1 / ((k : ℝ) ^ 2 * ((k : ℝ) + 1)) else 0)
        (tailLambda 2) := by
      rw [tailLambda_def]
      exact (summable_tailLambda 2).hasSum
    have hsplit : (fun k : ℕ ↦ if 1 ≤ k then 1 / ((k : ℝ) ^ 2 * ((k : ℝ) + 1)) else 0) =
        fun k : ℕ ↦ (if k = 1 then (1 / 2 : ℝ) else 0) +
          (if 2 ≤ k then 1 / ((k : ℝ) ^ 2 * ((k : ℝ) + 1)) else 0) := by
      ext k
      rcases k with _ | _ | m
      · simp
      · norm_num
      · simp [show 1 ≤ m + 2 by omega]
    have hsum1 : tailLambda 1 = 1 / 2 + tailLambda 2 := by
      rw [tailLambda_def, hsplit]
      exact (h1.add h2).tsum_eq
    have h2_le := (proposition_2_4 (le_refl 2)).2.1
    rw [hsum1]
    norm_num at h2_le ⊢
    linarith
  · exact (proposition_2_4 (by omega : 2 ≤ n)).2.1

/-- **Lemma 3.2**: Weighted Sobolev Jackson-type inequality
$\|\widetilde{U}_n f - f\| \le \frac{1}{n^2} \|\widetilde{D}^2 f\|_{L^\infty}$ for $n \ge 1$,
$f \in W^2_0(\varphi)[0, 1]$, and $\widetilde{D} f \in W^2(\varphi)[0, 1]$
(`main.tex` `le:3.2`, `\eqref{eq:3.2}`). -/
theorem lemma_3_2 {n : ℕ} (hn : 1 ≤ n) {f : C(unitInterval, ℝ)}
    (hf₀ : InWeightedSobolevW2Zero f) (hf₁ : InWeightedSobolevW2Fun (weightedSecondDeriv f)) :
    ‖modifiedGoodmanSharmaOp n f - f‖ ≤
      (1 / (n : ℝ) ^ 2) * linftyUnitNorm (iteratedWeightedSecondDeriv 2 (evalUnit f)) := by
  let Dg : C(unitInterval, ℝ) :=
    ⟨unitInterval.domRestrict (weightedSecondDeriv f), hf₁.1.domRestrict⟩
  have heval_Dg : evalUnit Dg = weightedSecondDeriv f := by
    ext t
    by_cases ht : t ∈ unitInterval
    · simp [evalUnit_of_mem _ ht, Dg]
    · rw [evalUnit_def, dite_eq_right_iff.mpr (fun h ↦ absurd h ht), weightedSecondDeriv_def,
        weightedSecondDerivFun_of_notMem_Ioo _ (fun h ↦ ht (Ioo_subset_Icc_self h))]
  have hDg_W2 : InWeightedSobolevW2 Dg := by
    rw [inWeightedSobolevW2_def, heval_Dg]
    exact hf₁
  have hD_Dg : weightedSecondDeriv Dg = iteratedWeightedSecondDeriv 2 (evalUnit f) := by
    ext t
    rw [weightedSecondDeriv_def, heval_Dg, iteratedWeightedSecondDeriv_succ,
      iteratedWeightedSecondDeriv_succ, iteratedWeightedSecondDeriv_zero]
    rfl
  let M : ℝ := linftyUnitNorm (iteratedWeightedSecondDeriv 2 (evalUnit f))
  have hM0 : 0 ≤ M := linftyUnitNorm_nonneg _
  have hcomm_all : ∀ k : ℕ, 1 ≤ k → ∀ x : unitInterval,
      weightedSecondDeriv (goodmanSharmaOp k f) (x : ℝ) = goodmanSharmaOp k Dg x := by
    intro k hk x
    by_cases hk1 : k = 1
    · subst hk1
      rw [weightedSecondDeriv_goodmanSharmaOp_one f, Pi.zero_apply, goodmanSharmaOp_apply,
        Finset.sum_range_succ, Finset.sum_range_one]
      have h0 : goodmanSharmaCoeff 1 0 Dg = 0 := by
        rw [goodmanSharmaCoeff_zero]
        exact weightedSecondDeriv_zero f
      have h1 : goodmanSharmaCoeff 1 1 Dg = 0 := by
        rw [goodmanSharmaCoeff_self one_ne_zero]
        exact weightedSecondDeriv_one f
      rw [h0, h1, zero_mul, zero_mul, add_zero]
    · have hk2 : 2 ≤ k := by omega
      rw [proposition_2_2_a_apply hk2 hf₀ x, ← heval_Dg, goodmanSharmaOpFun_evalUnit]
  have hstep : ∀ k : ℕ, 1 ≤ k →
      ‖modifiedGoodmanSharmaOp k f - modifiedGoodmanSharmaOp (k + 1) f‖ ≤
        (1 / ((k : ℝ) ^ 2 * ((k : ℝ) + 1))) * M := by
    intro k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hcoeff_pos : (0 : ℝ) < 1 / ((k : ℝ) ^ 2 * ((k : ℝ) + 1)) := by positivity
    rw [ContinuousMap.norm_le _ (mul_nonneg hcoeff_pos.le hM0)]
    intro x
    rw [ContinuousMap.sub_apply, Real.norm_eq_abs,
      modifiedGoodmanSharmaOp_apply_eq_sub k f x,
      modifiedGoodmanSharmaOp_apply_eq_sub (k + 1) f x,
      hcomm_all k hk x, hcomm_all (k + 1) (by omega) x]
    have hdiff_f := goodmanSharmaOp_diff_succ hk f x
    rw [hcomm_all (k + 1) (by omega) x] at hdiff_f
    have hdiff_Dg := goodmanSharmaOp_diff_succ hk Dg x
    have hident :
        (goodmanSharmaOp k f x - (1 / (k : ℝ)) * goodmanSharmaOp k Dg x) -
          (goodmanSharmaOp (k + 1) f x -
            (1 / ((k : ℝ) + 1)) * goodmanSharmaOp (k + 1) Dg x) =
          -(1 / ((k : ℝ) ^ 2 * ((k : ℝ) + 1))) *
            weightedSecondDeriv (goodmanSharmaOp (k + 1) Dg) (x : ℝ) := by
      have h1 : goodmanSharmaOp k f x - goodmanSharmaOp (k + 1) f x =
          (1 / ((k : ℝ) * ((k : ℝ) + 1))) * goodmanSharmaOp (k + 1) Dg x := by
        simpa [Nat.cast_add, Nat.cast_one] using hdiff_f
      have h2 : goodmanSharmaOp k Dg x - goodmanSharmaOp (k + 1) Dg x =
          (1 / ((k : ℝ) * ((k : ℝ) + 1))) *
            weightedSecondDeriv (goodmanSharmaOp (k + 1) Dg) (x : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using hdiff_Dg
      calc (goodmanSharmaOp k f x - (1 / (k : ℝ)) * goodmanSharmaOp k Dg x) -
            (goodmanSharmaOp (k + 1) f x -
              (1 / ((k : ℝ) + 1)) * goodmanSharmaOp (k + 1) Dg x)
          = (goodmanSharmaOp k f x - goodmanSharmaOp (k + 1) f x) +
              (1 / ((k : ℝ) + 1)) * goodmanSharmaOp (k + 1) Dg x -
              (1 / (k : ℝ)) * goodmanSharmaOp k Dg x := by ring
        _ = (1 / ((k : ℝ) * ((k : ℝ) + 1)) + 1 / ((k : ℝ) + 1)) *
              goodmanSharmaOp (k + 1) Dg x - (1 / (k : ℝ)) * goodmanSharmaOp k Dg x := by
            rw [h1]; ring
        _ = -(1 / (k : ℝ)) * (goodmanSharmaOp k Dg x - goodmanSharmaOp (k + 1) Dg x) := by
            have hfrac : 1 / ((k : ℝ) * ((k : ℝ) + 1)) + 1 / ((k : ℝ) + 1) = 1 / (k : ℝ) := by
              field_simp; ring
            rw [hfrac]; ring
        _ = -(1 / ((k : ℝ) ^ 2 * ((k : ℝ) + 1))) *
              weightedSecondDeriv (goodmanSharmaOp (k + 1) Dg) (x : ℝ) := by
            rw [h2]; field_simp
    rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring, hident, abs_mul, abs_neg,
      abs_of_pos hcoeff_pos]
    refine mul_le_mul_of_nonneg_left ?_ hcoeff_pos.le
    have hbound1 := abs_le_linftyUnitNorm_of_continuousOn
      (goodmanSharmaOp_inWeightedSobolevW2Zero (k + 1) Dg).2.1 x.2
    have hbound2 := proposition_2_2_g (by omega : 2 ≤ k + 1) hDg_W2
    rw [hD_Dg] at hbound2
    exact hbound1.trans hbound2
  have htele : ∀ r : ℕ,
      ‖modifiedGoodmanSharmaOp n f - modifiedGoodmanSharmaOp (n + r) f‖ ≤
        (1 / (n : ℝ) ^ 2) * M := by
    intro r
    have hsum_eq : modifiedGoodmanSharmaOp n f - modifiedGoodmanSharmaOp (n + r) f =
        ∑ j ∈ Finset.range r,
          (modifiedGoodmanSharmaOp (n + j) f - modifiedGoodmanSharmaOp (n + j + 1) f) := by
      induction r with
      | zero => simp
      | succ r ih => rw [Finset.sum_range_succ, ← ih]; abel
    have hsum_le :
        ∑ j ∈ Finset.range r,
            (1 / (((n + j : ℕ) : ℝ) ^ 2 * (((n + j : ℕ) : ℝ) + 1))) ≤
          1 / (n : ℝ) ^ 2 := by
      let a : ℕ → ℝ := fun k ↦ if n ≤ k then 1 / ((k : ℝ) ^ 2 * ((k : ℝ) + 1)) else 0
      have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := fun k ↦ by
        dsimp [a]
        split_ifs <;> positivity
      calc ∑ j ∈ Finset.range r,
            (1 / (((n + j : ℕ) : ℝ) ^ 2 * (((n + j : ℕ) : ℝ) + 1)))
          = ∑ j ∈ Finset.range r, a (n + j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [a]
        _ = ∑ k ∈ (Finset.range r).image (n + ·), a k :=
            (Finset.sum_image fun _ _ _ _ h ↦ by omega).symm
        _ ≤ ∑ k ∈ Finset.range (n + r), a k :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk ↦ by
                obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
                exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
              fun k _ _ ↦ ha_nonneg k
        _ ≤ tailLambda n := by
            rw [tailLambda_def]
            exact (summable_tailLambda n).sum_le_tsum (Finset.range (n + r))
              fun k _ ↦ ha_nonneg k
        _ ≤ 1 / (n : ℝ) ^ 2 := tailLambda_le_one_div_sq hn
    rw [hsum_eq]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Finset.range r,
          ‖modifiedGoodmanSharmaOp (n + j) f - modifiedGoodmanSharmaOp (n + j + 1) f‖
        ≤ ∑ j ∈ Finset.range r,
            (1 / (((n + j : ℕ) : ℝ) ^ 2 * (((n + j : ℕ) : ℝ) + 1))) * M :=
          Finset.sum_le_sum fun j _ ↦ hstep (n + j) (by omega)
      _ = (∑ j ∈ Finset.range r,
            (1 / (((n + j : ℕ) : ℝ) ^ 2 * (((n + j : ℕ) : ℝ) + 1)))) * M :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (1 / (n : ℝ) ^ 2) * M := mul_le_mul_of_nonneg_right hsum_le hM0
  have ht : Tendsto (fun r : ℕ ↦ modifiedGoodmanSharmaOp (n + r) f) atTop (𝓝 f) := by
    simpa [Nat.add_comm] using
      (tendsto_add_atTop_iff_nat n).mpr (proposition_2_2_f hf₀.1)
  exact le_of_tendsto' (tendsto_const_nhds.sub ht).norm htele

/-- **Theorem 1.1**: Direct approximation inequality
$\|\widetilde{U}_n f - f\| \le (1 + \sqrt{3})\, K(f, 1/n^2)$ for $n \ge 2$ and
$f \in C([0, 1])$ (`main.tex` `th:1.1`). -/
theorem theorem_1_1 {n : ℕ} (hn : 2 ≤ n) (f : C(unitInterval, ℝ)) :
    ‖modifiedGoodmanSharmaOp n f - f‖ ≤
      (1 + Real.sqrt 3) * goodmanSharmaKFunctional f (1 / (n : ℝ) ^ 2) := by
  let c : ℝ := 1 + Real.sqrt 3
  have hc_pos : 0 < c := by positivity
  have h1_le_c : 1 ≤ c := by
    dsimp [c]
    linarith [Real.sqrt_nonneg 3]
  have hne : {r : ℝ | ∃ g : C(unitInterval, ℝ), InWeightedSobolevW2Zero g ∧
      InWeightedSobolevW2Fun (weightedSecondDeriv g) ∧
      r = ‖f - g‖ + (1 / (n : ℝ) ^ 2) *
        linftyUnitNorm (iteratedWeightedSecondDeriv 2 (evalUnit g))}.Nonempty := by
    refine ⟨‖f - 0‖ + (1 / (n : ℝ) ^ 2) *
        linftyUnitNorm (iteratedWeightedSecondDeriv 2 (evalUnit 0)),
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
  have hdiv : ‖modifiedGoodmanSharmaOp n f - f‖ / c ≤
      goodmanSharmaKFunctional f (1 / (n : ℝ) ^ 2) := by
    rw [goodmanSharmaKFunctional_def]
    refine le_csInf hne ?_
    rintro r ⟨g, hg₀, hg₁, rfl⟩
    rw [div_le_iff₀ hc_pos]
    have hsplit : modifiedGoodmanSharmaOp n f - f =
        modifiedGoodmanSharmaOp n (f - g) + (modifiedGoodmanSharmaOp n g - g) + (g - f) := by
      rw [modifiedGoodmanSharmaOp_sub]
      abel
    have htri : ‖modifiedGoodmanSharmaOp n f - f‖ ≤
        ‖modifiedGoodmanSharmaOp n (f - g)‖ + ‖modifiedGoodmanSharmaOp n g - g‖ + ‖g - f‖ := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have h31 := lemma_3_1 (by omega : 1 ≤ n) (f - g)
    have h32 := lemma_3_2 (by omega : 1 ≤ n) hg₀ hg₁
    have hgf : ‖g - f‖ = ‖f - g‖ := norm_sub_rev g f
    have hterm2_nonneg : 0 ≤ (1 / (n : ℝ) ^ 2) *
        linftyUnitNorm (iteratedWeightedSecondDeriv 2 (evalUnit g)) :=
      mul_nonneg (by positivity) (linftyUnitNorm_nonneg _)
    have hbound : ‖modifiedGoodmanSharmaOp n f - f‖ ≤
        c * (‖f - g‖ + (1 / (n : ℝ) ^ 2) *
          linftyUnitNorm (iteratedWeightedSecondDeriv 2 (evalUnit g))) := by
      calc ‖modifiedGoodmanSharmaOp n f - f‖
          ≤ Real.sqrt 3 * ‖f - g‖ +
              (1 / (n : ℝ) ^ 2) * linftyUnitNorm (iteratedWeightedSecondDeriv 2 (evalUnit g)) +
              ‖f - g‖ := by linarith
        _ = c * ‖f - g‖ +
              1 * ((1 / (n : ℝ) ^ 2) *
                linftyUnitNorm (iteratedWeightedSecondDeriv 2 (evalUnit g))) := by
            dsimp [c]; ring
        _ ≤ c * ‖f - g‖ +
              c * ((1 / (n : ℝ) ^ 2) *
                linftyUnitNorm (iteratedWeightedSecondDeriv 2 (evalUnit g))) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right h1_le_c hterm2_nonneg)
        _ = c * (‖f - g‖ + (1 / (n : ℝ) ^ 2) *
              linftyUnitNorm (iteratedWeightedSecondDeriv 2 (evalUnit g))) := by ring
    exact hbound.trans_eq (mul_comm c _)
  exact ((div_le_iff₀ hc_pos).mp hdiv).trans_eq (mul_comm _ c)

end Papers.arxiv_2410_06908
