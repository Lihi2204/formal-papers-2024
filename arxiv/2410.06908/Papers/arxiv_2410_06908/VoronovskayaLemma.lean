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

public import Papers.arxiv_2410_06908.DirectTheorem

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Voronovskaya-Type Lemma for Modified Goodman--Sharma Operators

Voronovskaya-type asymptotic remainder estimate
$\|\widetilde{U}_n f - f + \lambda(n) \widetilde{D}^2 f\| \le \theta(n) \|\widetilde{D}^3 f\|$
for $n \ge 1$ and $f, \widetilde{D} f \in W^2_0(\varphi)[0, 1]$ with
$\widetilde{D}^2 f \in W^2(\varphi)[0, 1]$, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_06908.InWeightedSobolevW2ZeroFun`,
  `Papers.arxiv_2410_06908.inWeightedSobolevW2ZeroFun_def`,
  `Papers.arxiv_2410_06908.inWeightedSobolevW2Zero_mk_of_fun`,
  `Papers.arxiv_2410_06908.inWeightedSobolevW2ZeroFun_of_inWeightedSobolevW2Zero`: weighted
  Sobolev space $W^2_0(\varphi)[0, 1]$ predicate on real-valued functions and conversions with
  $C([0, 1])$.
- `Papers.arxiv_2410_06908.abs_modifiedGoodmanSharmaOp_sub_add_tailLambda_le`: pointwise
  Voronovskaya-type remainder bound.
- `Papers.arxiv_2410_06908.lemma_4_1`: supremum-norm Voronovskaya-type lemma in
  $C([0, 1])$.

## Source correspondence

- `main.tex` (arXiv:2410.06908v1):
  Section 4, Lemma `le:4.1` and `\eqref{eq:4.1}`, using `\eqref{eq:2.6}`
  (`norm_goodmanSharmaOp_sub_le`). Note that `main.tex` line 568 states only
  $f, \widetilde{D} f \in W^2_0(\varphi)[0, 1]$ and $\widetilde{D}^3 f \in L_\infty[0, 1]$,
  implicitly requiring $\widetilde{D}^2 f \in W^2(\varphi)[0, 1]$ when applying
  `\eqref{eq:2.6}` to $\widetilde{D}^2 f$ on line 586; we state this regularity explicitly as
  `hf₂ : InWeightedSobolevW2Fun (iteratedWeightedSecondDeriv 2 (evalUnit f))`.
-/

public section

namespace Papers.arxiv_2410_06908

open Filter MeasureTheory Set
open scoped Topology unitInterval

/-! ### Function-Valued $W^2_0(\varphi)[0, 1]$ Predicate -/

/-- Membership predicate for $W^2_0(\varphi)[0, 1]$ on real-valued functions:
$h \in W^2(\varphi)[0, 1]$ and $\lim_{x \to 0^+} \widetilde{D} h(x) = 0 =
\lim_{x \to 1^-} \widetilde{D} h(x)$. -/
@[expose] def InWeightedSobolevW2ZeroFun (h : ℝ → ℝ) : Prop :=
  InWeightedSobolevW2Fun h ∧
    Tendsto (weightedSecondDerivFun h) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (weightedSecondDerivFun h) (𝓝[<] 1) (𝓝 0)

/-- Definitional unfolding of `InWeightedSobolevW2ZeroFun`. -/
lemma inWeightedSobolevW2ZeroFun_def (h : ℝ → ℝ) :
    InWeightedSobolevW2ZeroFun h =
      (InWeightedSobolevW2Fun h ∧
        Tendsto (weightedSecondDerivFun h) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (weightedSecondDerivFun h) (𝓝[<] 1) (𝓝 0)) := rfl

/-- Restricting a function satisfying `InWeightedSobolevW2ZeroFun` to `unitInterval` yields a
continuous map satisfying `InWeightedSobolevW2Zero`. -/
theorem inWeightedSobolevW2Zero_mk_of_fun {h : ℝ → ℝ} (hh : InWeightedSobolevW2ZeroFun h) :
    InWeightedSobolevW2Zero ⟨unitInterval.domRestrict h, hh.1.1.domRestrict⟩ := by
  let g : C(unitInterval, ℝ) := ⟨unitInterval.domRestrict h, hh.1.1.domRestrict⟩
  have hEq_Ioo : Set.EqOn h (evalUnit g) (Set.Ioo (0 : ℝ) 1) := fun t ht ↦
    (evalUnit_of_mem g (Ioo_subset_Icc_self ht)).symm
  have hD_eq : weightedSecondDeriv g = weightedSecondDerivFun h := by
    ext t
    rw [weightedSecondDeriv_def, weightedSecondDerivFun_congr_Ioo hEq_Ioo.symm]
  refine ⟨?_, ?_, ?_⟩
  · rw [inWeightedSobolevW2_def, inWeightedSobolevW2Fun_def]
    refine ⟨continuousOn_evalUnit g, fun a b ha hab hb ↦ ⟨?_, ?_⟩, ?_⟩
    · have hcongr : Set.EqOn h (evalUnit g) (uIcc a b) := by
        intro t ht
        rw [uIcc_of_le hab] at ht
        exact hEq_Ioo ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩
      exact (hh.1.2.1 a b ha hab hb).1.congr hcongr
    · have hder_eq : Set.EqOn (deriv h) (deriv (evalUnit g)) (uIcc a b) := by
        intro t ht
        rw [uIcc_of_le hab] at ht
        have htIoo : t ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩
        exact (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds htIoo) hEq_Ioo).deriv_eq
      exact (hh.1.2.1 a b ha hab hb).2.congr hder_eq
    · rw [weightedSecondDerivFun_congr_Ioo hEq_Ioo.symm]
      exact hh.1.2.2
  · rw [hD_eq]
    exact hh.2.1
  · rw [hD_eq]
    exact hh.2.2

/-- If `g : C(unitInterval, ℝ)` satisfies `InWeightedSobolevW2Zero g`, then its zero-extension
`evalUnit g` satisfies `InWeightedSobolevW2ZeroFun`. -/
theorem inWeightedSobolevW2ZeroFun_of_inWeightedSobolevW2Zero {g : C(unitInterval, ℝ)}
    (hg : InWeightedSobolevW2Zero g) :
    InWeightedSobolevW2ZeroFun (evalUnit g) := by
  rw [inWeightedSobolevW2Zero_def, inWeightedSobolevW2_def] at hg
  rw [inWeightedSobolevW2ZeroFun_def]
  have hD : weightedSecondDerivFun (evalUnit g) = weightedSecondDeriv g :=
    funext fun t ↦ (weightedSecondDeriv_def g t).symm
  rw [hD]
  exact hg

/-! ### Voronovskaya-Type Lemma (Lemma 4.1) -/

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

/-- **Lemma 4.1 (pointwise)**: Pointwise Voronovskaya-type remainder bound
$|\widetilde{U}_n f(x) - f(x) + \lambda(n) \widetilde{D}^2 f(x)| \le
\theta(n) \|\widetilde{D}^3 f\|_{L^\infty}$ for $n \ge 1$ and $x \in [0, 1]$. -/
theorem abs_modifiedGoodmanSharmaOp_sub_add_tailLambda_le {n : ℕ} (hn : 1 ≤ n)
    {f : C(unitInterval, ℝ)} (hf₀ : InWeightedSobolevW2Zero f)
    (hf₁ : InWeightedSobolevW2ZeroFun (weightedSecondDeriv f))
    (hf₂ : InWeightedSobolevW2Fun (iteratedWeightedSecondDeriv 2 (evalUnit f)))
    (x : unitInterval) :
    |modifiedGoodmanSharmaOp n f x - f x +
      tailLambda n * iteratedWeightedSecondDeriv 2 (evalUnit f) (x : ℝ)| ≤
      tailTheta n * linftyUnitNorm (iteratedWeightedSecondDeriv 3 (evalUnit f)) := by
  let Dg : C(unitInterval, ℝ) :=
    ⟨unitInterval.domRestrict (weightedSecondDeriv f), hf₁.1.1.domRestrict⟩
  have heval_Dg : evalUnit Dg = weightedSecondDeriv f := by
    ext t
    by_cases ht : t ∈ unitInterval
    · simp [evalUnit_of_mem _ ht, Dg]
    · rw [evalUnit_def, dite_eq_right_iff.mpr (fun h ↦ absurd h ht), weightedSecondDeriv_def,
        weightedSecondDerivFun_of_notMem_Ioo _ (fun h ↦ ht (Ioo_subset_Icc_self h))]
  have hDg_zero : InWeightedSobolevW2Zero Dg := inWeightedSobolevW2Zero_mk_of_fun hf₁
  let D2f : C(unitInterval, ℝ) :=
    ⟨unitInterval.domRestrict (iteratedWeightedSecondDeriv 2 (evalUnit f)), hf₂.1.domRestrict⟩
  have heval_D2f : evalUnit D2f = iteratedWeightedSecondDeriv 2 (evalUnit f) := by
    ext t
    by_cases ht : t ∈ unitInterval
    · simp [evalUnit_of_mem _ ht, D2f]
    · rw [evalUnit_def, dite_eq_right_iff.mpr (fun h ↦ absurd h ht),
        iteratedWeightedSecondDeriv_succ,
        weightedSecondDerivFun_of_notMem_Ioo _ (fun h ↦ ht (Ioo_subset_Icc_self h))]
  have hD2f_W2 : InWeightedSobolevW2 D2f := by
    rw [inWeightedSobolevW2_def, heval_D2f]
    exact hf₂
  have hD_Dg : weightedSecondDeriv Dg = evalUnit D2f := by
    ext t
    rw [weightedSecondDeriv_def, heval_Dg, heval_D2f, iteratedWeightedSecondDeriv_succ,
      iteratedWeightedSecondDeriv_succ, iteratedWeightedSecondDeriv_zero]
    rfl
  have hD_D2f : weightedSecondDeriv D2f = iteratedWeightedSecondDeriv 3 (evalUnit f) := by
    ext t
    rw [weightedSecondDeriv_def, heval_D2f]
    rfl
  let M₃ : ℝ := linftyUnitNorm (iteratedWeightedSecondDeriv 3 (evalUnit f))
  have hM₃_nonneg : 0 ≤ M₃ := linftyUnitNorm_nonneg _
  have hcomm_all : ∀ k : ℕ, 1 ≤ k → ∀ y : unitInterval,
      weightedSecondDeriv (goodmanSharmaOp k f) (y : ℝ) = goodmanSharmaOp k Dg y := by
    intro k hk y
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
      rw [proposition_2_2_a_apply hk2 hf₀ y, ← heval_Dg, goodmanSharmaOpFun_evalUnit]
  have hstep : ∀ k : ℕ, 1 ≤ k →
      modifiedGoodmanSharmaOp k f x - modifiedGoodmanSharmaOp (k + 1) f x =
        -(1 / ((k : ℝ) ^ 2 * ((k : ℝ) + 1))) * goodmanSharmaOp (k + 1) D2f x := by
    intro k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [modifiedGoodmanSharmaOp_apply_eq_sub k f x,
      modifiedGoodmanSharmaOp_apply_eq_sub (k + 1) f x,
      hcomm_all k hk x, hcomm_all (k + 1) (by omega) x]
    have hdiff_f := goodmanSharmaOp_diff_succ hk f x
    rw [hcomm_all (k + 1) (by omega) x] at hdiff_f
    have hdiff_Dg := goodmanSharmaOp_diff_succ hk Dg x
    have h1 : goodmanSharmaOp k f x - goodmanSharmaOp (k + 1) f x =
        (1 / ((k : ℝ) * ((k : ℝ) + 1))) * goodmanSharmaOp (k + 1) Dg x := by
      simpa [Nat.cast_add, Nat.cast_one] using hdiff_f
    have h2 : goodmanSharmaOp k Dg x - goodmanSharmaOp (k + 1) Dg x =
        (1 / ((k : ℝ) * ((k : ℝ) + 1))) *
          weightedSecondDeriv (goodmanSharmaOp (k + 1) Dg) (x : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using hdiff_Dg
    have hcomm_Dg :
        weightedSecondDeriv (goodmanSharmaOp (k + 1) Dg) (x : ℝ) =
          goodmanSharmaOp (k + 1) D2f x := by
      rw [proposition_2_2_a_apply (by omega : 2 ≤ k + 1) hDg_zero x, hD_Dg,
        goodmanSharmaOpFun_evalUnit]
    rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]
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
      _ = -(1 / ((k : ℝ) ^ 2 * ((k : ℝ) + 1))) * goodmanSharmaOp (k + 1) D2f x := by
          rw [hcomm_Dg]
  let c : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) ^ 2 * ((k : ℝ) + 1))
  let lamPart : ℕ → ℝ := fun r ↦ ∑ j ∈ Finset.range r, c (n + j)
  have hfinite : ∀ r : ℕ,
      |modifiedGoodmanSharmaOp n f x - modifiedGoodmanSharmaOp (n + r) f x +
        lamPart r * D2f x| ≤ tailTheta n * M₃ := by
    intro r
    have htele : modifiedGoodmanSharmaOp n f x - modifiedGoodmanSharmaOp (n + r) f x =
        ∑ j ∈ Finset.range r,
          (modifiedGoodmanSharmaOp (n + j) f x -
            modifiedGoodmanSharmaOp (n + j + 1) f x) := by
      induction r with
      | zero => simp
      | succ r ih => rw [Finset.sum_range_succ, ← ih]; ring
    have hrepr :
        modifiedGoodmanSharmaOp n f x - modifiedGoodmanSharmaOp (n + r) f x +
          lamPart r * D2f x =
          ∑ j ∈ Finset.range r,
            c (n + j) * (D2f x - goodmanSharmaOp (n + j + 1) D2f x) := by
      rw [htele, show lamPart r * D2f x = ∑ j ∈ Finset.range r, c (n + j) * D2f x from
        Finset.sum_mul _ _ _, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hstep (n + j) (by omega)]
      dsimp [c]
      ring
    let b : ℕ → ℝ := fun k ↦ if n ≤ k then 1 / ((k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2) else 0
    have hb_nonneg : ∀ k : ℕ, 0 ≤ b k := fun k ↦ by
      dsimp [b]
      split_ifs <;> positivity
    have hsum_theta :
        ∑ j ∈ Finset.range r,
            1 / (((n + j : ℕ) : ℝ) ^ 2 * (((n + j : ℕ) : ℝ) + 1) ^ 2) ≤
          tailTheta n := by
      calc ∑ j ∈ Finset.range r,
            1 / (((n + j : ℕ) : ℝ) ^ 2 * (((n + j : ℕ) : ℝ) + 1) ^ 2)
          = ∑ j ∈ Finset.range r, b (n + j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [b]
        _ = ∑ k ∈ (Finset.range r).image (n + ·), b k :=
            (Finset.sum_image fun _ _ _ _ h ↦ by omega).symm
        _ ≤ ∑ k ∈ Finset.range (n + r), b k :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk ↦ by
                obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
                exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
              fun k _ _ ↦ hb_nonneg k
        _ ≤ tailTheta n := by
            rw [tailTheta_def]
            exact (summable_tailTheta n).sum_le_tsum (Finset.range (n + r))
              fun k _ ↦ hb_nonneg k
    rw [hrepr]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Finset.range r,
          |c (n + j) * (D2f x - goodmanSharmaOp (n + j + 1) D2f x)|
        ≤ ∑ j ∈ Finset.range r,
            (1 / (((n + j : ℕ) : ℝ) ^ 2 * (((n + j : ℕ) : ℝ) + 1) ^ 2)) * M₃ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hc_pos : 0 < c (n + j) := by dsimp [c]; positivity
          rw [abs_mul, abs_of_pos hc_pos, abs_sub_comm]
          have hbound : |goodmanSharmaOp (n + j + 1) D2f x - D2f x| ≤
              (1 / (((n + j : ℕ) : ℝ) + 1)) * M₃ := by
            have hpt : |goodmanSharmaOp (n + j + 1) D2f x - D2f x| ≤
                ‖goodmanSharmaOp (n + j + 1) D2f - D2f‖ := by
              rw [← Real.norm_eq_abs, ← ContinuousMap.sub_apply]
              exact ContinuousMap.norm_coe_le_norm _ x
            have h26 := norm_goodmanSharmaOp_sub_le (by omega : 1 ≤ n + j + 1) hD2f_W2
            rw [hD_D2f, show ((n + j + 1 : ℕ) : ℝ) = ((n + j : ℕ) : ℝ) + 1 by push_cast; ring]
              at h26
            exact hpt.trans h26
          calc c (n + j) * |goodmanSharmaOp (n + j + 1) D2f x - D2f x|
              ≤ c (n + j) * ((1 / (((n + j : ℕ) : ℝ) + 1)) * M₃) :=
                mul_le_mul_of_nonneg_left hbound hc_pos.le
            _ = (1 / (((n + j : ℕ) : ℝ) ^ 2 * (((n + j : ℕ) : ℝ) + 1) ^ 2)) * M₃ := by
                have hnj0 : ((n + j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                have hnj1 : ((n + j : ℕ) : ℝ) + 1 ≠ 0 := by positivity
                dsimp [c]; field_simp
      _ = (∑ j ∈ Finset.range r,
            1 / (((n + j : ℕ) : ℝ) ^ 2 * (((n + j : ℕ) : ℝ) + 1) ^ 2)) * M₃ :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ tailTheta n * M₃ := mul_le_mul_of_nonneg_right hsum_theta hM₃_nonneg
  have ht_op : Tendsto (fun r : ℕ ↦ modifiedGoodmanSharmaOp (n + r) f x) atTop (𝓝 (f x)) := by
    have ht_map : Tendsto (fun r : ℕ ↦ modifiedGoodmanSharmaOp (n + r) f) atTop (𝓝 f) := by
      simpa [Nat.add_comm] using (tendsto_add_atTop_iff_nat n).mpr (proposition_2_2_f hf₀.1)
    exact ((continuous_eval_const x).tendsto f).comp ht_map
  have ht_lam : Tendsto lamPart atTop (𝓝 (tailLambda n)) := by
    let a : ℕ → ℝ := fun k ↦ if n ≤ k then c k else 0
    have hlam_eq : ∀ r : ℕ, lamPart r = ∑ k ∈ Finset.range (n + r), a k := by
      intro r
      have hsplit : ∑ k ∈ Finset.range (n + r), a k =
          ∑ k ∈ Finset.range n, a k + ∑ k ∈ Finset.Ico n (n + r), a k :=
        (Finset.sum_range_add_sum_Ico a (by omega : n ≤ n + r)).symm
      have hzero : ∑ k ∈ Finset.range n, a k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by simp [a, not_le.mpr (Finset.mem_range.mp hk)]
      have hico : ∑ k ∈ Finset.Ico n (n + r), a k = lamPart r := by
        rw [Finset.sum_Ico_eq_sum_range, show n + r - n = r by omega]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [a]
      rw [hsplit, hzero, zero_add, hico]
    have ht_sum : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, a k) atTop (𝓝 (tailLambda n)) := by
      rw [tailLambda_def]
      exact (summable_tailLambda n).hasSum.tendsto_sum_nat
    exact (ht_sum.comp (tendsto_add_atTop_nat n)).congr fun r ↦ by
      simp only [Function.comp_apply, Nat.add_comm r n, ← hlam_eq]
  have ht_abs :
      Tendsto
        (fun r : ℕ ↦ |modifiedGoodmanSharmaOp n f x - modifiedGoodmanSharmaOp (n + r) f x +
          lamPart r * D2f x|)
        atTop (𝓝 |modifiedGoodmanSharmaOp n f x - f x + tailLambda n * D2f x|) :=
    ((tendsto_const_nhds.sub ht_op).add (ht_lam.mul_const (D2f x))).abs
  have hres := le_of_tendsto' ht_abs hfinite
  dsimp [D2f, M₃] at hres
  exact hres

/-- **Lemma 4.1**: Voronovskaya-type remainder estimate
$\|\widetilde{U}_n f - f + \lambda(n) \widetilde{D}^2 f\| \le
\theta(n) \|\widetilde{D}^3 f\|_{L^\infty}$ in $C([0, 1])$ for $n \ge 1$,
$f, \widetilde{D} f \in W^2_0(\varphi)[0, 1]$, and $\widetilde{D}^2 f \in W^2(\varphi)[0, 1]$
(`main.tex` `le:4.1`, `\eqref{eq:4.1}`). -/
theorem lemma_4_1 {n : ℕ} (hn : 1 ≤ n) {f : C(unitInterval, ℝ)}
    (hf₀ : InWeightedSobolevW2Zero f)
    (hf₁ : InWeightedSobolevW2ZeroFun (weightedSecondDeriv f))
    (hf₂ : InWeightedSobolevW2Fun (iteratedWeightedSecondDeriv 2 (evalUnit f))) :
    ‖modifiedGoodmanSharmaOp n f - f +
      tailLambda n •
        ⟨unitInterval.domRestrict (iteratedWeightedSecondDeriv 2 (evalUnit f)),
          hf₂.1.domRestrict⟩‖ ≤
      tailTheta n * linftyUnitNorm (iteratedWeightedSecondDeriv 3 (evalUnit f)) := by
  have htheta_nonneg : 0 ≤ tailTheta n := by
    rw [tailTheta_def]
    exact tsum_nonneg fun k ↦ by split_ifs <;> positivity
  rw [ContinuousMap.norm_le _ (mul_nonneg htheta_nonneg (linftyUnitNorm_nonneg _))]
  intro x
  simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    ContinuousMap.coe_mk, unitInterval.domRestrict_apply, smul_eq_mul, Real.norm_eq_abs]
  exact abs_modifiedGoodmanSharmaOp_sub_add_tailLambda_le hn hf₀ hf₁ hf₂ x

end Papers.arxiv_2410_06908
