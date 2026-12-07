module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haolin Zou, Arnab Auddy, Kamiar Rahnama Rad, Arian Maleki, "Theoretical Analysis of Leave-one-out
Cross Validation for Non-differentiable Penalties under High-dimensional Settings",
arXiv:2402.08543 (v2), https://arxiv.org/abs/2402.08543. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Probability and Gaussian Moment Lemmas for Leave-One-Out Cross-Validation

This module formalizes the technical probability lemmas of Appendix A of
Haolin Zou, Arnab Auddy, Kamiar Rahnama Rad, and Arian Maleki,
*Theoretical Analysis of Leave-one-out Cross Validation for Non-differentiable Penalties under
High-dimensional Settings* (`arXiv:2402.08543v2`), together with Gaussian linear-projection
moment bounds used throughout the paper.

## Main declarations

* `rosenthalNonnegConst`, `rosenthalNonnegConst_def`, `rosenthalNonnegConst_pos` — explicit
  positive constant $A(t) = 2^{t^2}$ for non-negative Rosenthal's inequality.
* `integrable_sum_rpow_of_nonneg` — integrability of $(\sum_{i} X_i)^t$ for non-negative random
  variables in $L^t$ ($t \ge 1$).
* `integral_sum_rpow_le_rosenthal` and `integral_sum_pow_le_rosenthal` — Rosenthal's inequality for
  finite sums of mutually independent non-negative random variables (`\label{lem:rosenthal}`).
* `integral_norm_pow_eight_stdGaussian` — exact eighth norm moment $p(p + 2)(p + 4)(p + 6)$ of a
  standard Gaussian in $\mathbb{R}^p$.
* `integrable_norm_pow_of_hasLaw_multivariateGaussian`,
  `integral_norm_pow_eight_le_of_multivariateGaussian`, and
  `integral_norm_pow_eight_le_of_multivariateGaussian_pos` — finite norm moments of multivariate
  Gaussians and the repaired eighth-moment bound $\mathbb{E}\|X\|^8 \le 24 C_X^4$ for $p \ge 2$ and
  $\le 105 C_X^4$ for $p \ge 1$ (`\label{lem:sum_xi_conc}`).
* `exists_counterexample_sum_xi_conc_linear_CX` — counterexample to the literal linear-$C_X$ bound
  $24 C_X$ in `\label{lem:sum_xi_conc}`.
* `hasLaw_inner_of_hasLaw_multivariateGaussian`,
  `integrable_abs_inner_pow_of_hasLaw_multivariateGaussian`, and
  `integral_inner_pow_two_mul_le_of_multivariateGaussian` — law, integrability, and $(2k)$-th
  absolute moment bounds for linear projections of centered multivariate Gaussians.

## Source correspondence

Corresponds to `Consistency_LO.tex` (`arXiv:2402.08543v2`):
* Appendix A, Lemma `\label{lem:sum_xi_conc}` (lines 920–967):
  `integral_norm_pow_eight_stdGaussian`,
  `integral_norm_pow_eight_le_of_multivariateGaussian`,
  `integral_norm_pow_eight_le_of_multivariateGaussian_pos`,
  `exists_counterexample_sum_xi_conc_linear_CX`.
* Appendix A, Lemma `\label{lem:rosenthal}` (lines 968–978):
  `rosenthalNonnegConst`, `integrable_sum_rpow_of_nonneg`,
  `integral_sum_rpow_le_rosenthal`, `integral_sum_pow_le_rosenthal`.
* Linear projection Gaussian moments (used in Appendix C, lines 1652–1663 and 1791–1793):
  `hasLaw_inner_of_hasLaw_multivariateGaussian`,
  `integrable_abs_inner_pow_of_hasLaw_multivariateGaussian`,
  `integral_inner_pow_two_mul_le_of_multivariateGaussian`.

## Formalization notes

In `Consistency_LO.tex` (`arXiv:2402.08543v2`), the displayed
conclusion of Lemma `\label{lem:sum_xi_conc}` (line 934) omits the exponent $4$ on $C_X$,
stating $\mathbb{E}\|\mathbf{x}_i\|^8 \le 24 C_X$ whereas the proof (line 965) and the
in-text citation (line 798) yield $24 C_X^4$. This statement discrepancy is witnessed by
`exists_counterexample_sum_xi_conc_linear_CX` and repaired in
`integral_norm_pow_eight_le_of_multivariateGaussian`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped Nat NNReal RealInnerProductSpace InnerProductSpace MatrixOrder

namespace Papers.arxiv_2402_08543

/-! ### Non-negative Rosenthal's inequality -/

/-- Explicit positive constant `2 ^ (t ^ 2)` for the non-negative Rosenthal inequality at
exponent `t`. -/
def rosenthalNonnegConst (t : ℝ) : ℝ :=
  (2 : ℝ) ^ (t ^ 2)

/-- Definitional unfolding of `rosenthalNonnegConst`. -/
theorem rosenthalNonnegConst_def (t : ℝ) :
    rosenthalNonnegConst t = (2 : ℝ) ^ (t ^ 2) := rfl

/-- `rosenthalNonnegConst t` is strictly positive for all `t : ℝ`. -/
theorem rosenthalNonnegConst_pos (t : ℝ) : 0 < rosenthalNonnegConst t := by
  rw [rosenthalNonnegConst_def]
  exact Real.rpow_pos_of_pos zero_lt_two _

private lemma integrable_rpow_of_le_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hf_nn : ∀ ω, 0 ≤ f ω) (hf_meas : Measurable f)
    (hf_int : Integrable (fun ω ↦ f ω ^ t) P) :
    Integrable (fun ω ↦ f ω ^ s) P := by
  have hnorm_eq : ∀ u : ℝ, (fun ω ↦ ‖f ω‖ ^ u) = fun ω ↦ f ω ^ u := fun u ↦ by
    ext ω
    rw [Real.norm_of_nonneg (hf_nn ω)]
  rw [← hnorm_eq s]
  rw [← hnorm_eq t] at hf_int
  exact integrable_norm_rpow_of_le hf_meas.aestronglyMeasurable hs (hs.trans hst) hst hf_int

private lemma rpow_add_le_two_rpow_add_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 1 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  exact mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow a b hp

private lemma rpow_eq_self_mul_rpow_sub_one {a t : ℝ} (ha : 0 ≤ a) (ht : 1 ≤ t) :
    a ^ t = a * a ^ (t - 1) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [Real.zero_rpow (by linarith), zero_mul]
  · conv_lhs => rw [show t = 1 + (t - 1) by ring, Real.rpow_add ha_pos, Real.rpow_one]

private lemma indepFun_mul_sum_erase_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} (h_indep : iIndepFun X P) (hmeas : ∀ i, Measurable (X i))
    (i : Fin n) (r : ℝ) :
    IndepFun (X i) (fun ω ↦ (∑ j ∈ Finset.univ.erase i, X j ω) ^ r) P := by
  have hind : IndepFun (X i) (∑ j ∈ Finset.univ.erase i, X j) P :=
    (h_indep.indepFun_finsetSum_of_notMem hmeas (Finset.notMem_erase i Finset.univ)).symm
  have hind_fun : IndepFun (X i) (fun ω ↦ ∑ j ∈ Finset.univ.erase i, X j ω) P := by
    convert hind using 1
    ext ω
    simp [Finset.sum_apply]
  exact hind_fun.comp measurable_id (measurable_id.pow_const r)

/-- If each non-negative measurable variable `X i` lies in `L^t(P)` for `t ≥ 1`, then the
power `(∑ i, X i) ^ t` of the finite sum is integrable. -/
theorem integrable_sum_rpow_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} {t : ℝ} (ht : 1 ≤ t)
    (hnn : ∀ i ω, 0 ≤ X i ω) (hmeas : ∀ i, Measurable (X i))
    (hint : ∀ i, Integrable (fun ω ↦ (X i ω) ^ t) P) :
    Integrable (fun ω ↦ (∑ i : Fin n, X i ω) ^ t) P := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · have hzero : (fun ω ↦ (∑ i : Fin 0, X i ω) ^ t) = fun _ ↦ 0 := by
      ext ω
      simp [Real.zero_rpow (by linarith)]
    rw [hzero]
    exact integrable_zero Ω ℝ P
  · have h_meas_sum : Measurable (fun ω ↦ (∑ i : Fin n, X i ω) ^ t) :=
      (Finset.measurable_sum Finset.univ fun i _ ↦ hmeas i).pow_const t
    have h_int_sum : Integrable (fun ω ↦ (n : ℝ) ^ (t - 1) * ∑ i : Fin n, (X i ω) ^ t) P :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hint i).const_mul _
    refine h_int_sum.mono' h_meas_sum.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hsum_nn : 0 ≤ ∑ i : Fin n, X i ω := Finset.sum_nonneg fun i _ ↦ hnn i ω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hsum_nn t)]
    have hineq := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ ht
      (fun i _ ↦ hnn i ω) (f := fun i ↦ X i ω)
    simpa [Finset.card_univ, Fintype.card_fin] using hineq

private lemma integral_sum_rpow_le_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2)
    (h_indep : iIndepFun X P) (hnn : ∀ i ω, 0 ≤ X i ω) (hmeas : ∀ i, Measurable (X i))
    (hint : ∀ i, Integrable (fun ω ↦ (X i ω) ^ t) P) :
    ∫ ω, (∑ i : Fin n, X i ω) ^ t ∂P ≤
      2 * max (∑ i : Fin n, ∫ ω, (X i ω) ^ t ∂P) ((∑ i : Fin n, ∫ ω, X i ω ∂P) ^ t) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hint1 : ∀ i, Integrable (X i) P := fun i ↦ by
    simpa using integrable_rpow_of_le_of_nonneg zero_le_one ht1 (hnn i) (hmeas i) (hint i)
  have hS_int : Integrable (fun ω ↦ (∑ i : Fin n, X i ω) ^ t) P :=
    integrable_sum_rpow_of_nonneg ht1 hnn hmeas hint
  let U : Fin n → Ω → ℝ := fun i ω ↦ ∑ j ∈ Finset.univ.erase i, X j ω
  have hU_nn : ∀ i ω, 0 ≤ U i ω := fun i ω ↦
    Finset.sum_nonneg fun j _ ↦ hnn j ω
  have hU_meas : ∀ i, Measurable (U i) := fun i ↦
    Finset.measurable_sum _ fun j _ ↦ hmeas j
  have hU_int : ∀ i, Integrable (U i) P := fun i ↦
    integrable_finsetSum _ fun j _ ↦ hint1 j
  have hU_rpow_int : ∀ i, Integrable (fun ω ↦ U i ω ^ (t - 1)) P := fun i ↦
    integrable_rpow_of_le_of_nonneg (by linarith) (by linarith : t - 1 ≤ 1)
      (hU_nn i) (hU_meas i) (by simpa using hU_int i)
  have hterm_indep : ∀ i, IndepFun (X i) (fun ω ↦ U i ω ^ (t - 1)) P := fun i ↦
    indepFun_mul_sum_erase_rpow h_indep hmeas i (t - 1)
  have hterm_int : ∀ i, Integrable (fun ω ↦ X i ω * U i ω ^ (t - 1)) P := fun i ↦
    (hterm_indep i).integrable_mul (hint1 i) (hU_rpow_int i)
  have hpt : ∀ ω, (∑ i : Fin n, X i ω) ^ t ≤
      ∑ i : Fin n, (X i ω ^ t + X i ω * U i ω ^ (t - 1)) := fun ω ↦ by
    have hsum_nn : 0 ≤ ∑ i : Fin n, X i ω := Finset.sum_nonneg fun i _ ↦ hnn i ω
    calc (∑ i : Fin n, X i ω) ^ t
        = (∑ i : Fin n, X i ω) * (∑ i : Fin n, X i ω) ^ (t - 1) :=
          rpow_eq_self_mul_rpow_sub_one hsum_nn ht1
      _ = ∑ i : Fin n, X i ω * (X i ω + U i ω) ^ (t - 1) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsplit : ∑ j : Fin n, X j ω = X i ω + U i ω :=
            (Finset.add_sum_erase Finset.univ (fun j ↦ X j ω) (Finset.mem_univ i)).symm
          rw [hsplit]
      _ ≤ ∑ i : Fin n, (X i ω ^ t + X i ω * U i ω ^ (t - 1)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hrpow : (X i ω + U i ω) ^ (t - 1) ≤ X i ω ^ (t - 1) + U i ω ^ (t - 1) :=
            Real.rpow_add_le_add_rpow (hnn i ω) (hU_nn i ω) (by linarith) (by linarith)
          have hmul : X i ω * (X i ω + U i ω) ^ (t - 1) ≤
              X i ω * X i ω ^ (t - 1) + X i ω * U i ω ^ (t - 1) := by
            calc X i ω * (X i ω + U i ω) ^ (t - 1)
                ≤ X i ω * (X i ω ^ (t - 1) + U i ω ^ (t - 1)) :=
                  mul_le_mul_of_nonneg_left hrpow (hnn i ω)
              _ = X i ω * X i ω ^ (t - 1) + X i ω * U i ω ^ (t - 1) := mul_add _ _ _
          rwa [← rpow_eq_self_mul_rpow_sub_one (hnn i ω) ht1] at hmul
  have hrhs_int : Integrable (fun ω ↦ ∑ i : Fin n, (X i ω ^ t + X i ω * U i ω ^ (t - 1))) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hint i).add (hterm_int i)
  have hjensen : ∀ i, ∫ ω, U i ω ^ (t - 1) ∂P ≤ (∑ j : Fin n, ∫ ω, X j ω ∂P) ^ (t - 1) := by
    intro i
    have hconc : ∫ ω, U i ω ^ (t - 1) ∂P ≤ (∫ ω, U i ω ∂P) ^ (t - 1) :=
      (Real.concaveOn_rpow (by linarith) (by linarith)).le_map_integral
        (Real.continuous_rpow_const (by linarith)).continuousOn isClosed_Ici
        (Filter.Eventually.of_forall (hU_nn i)) (hU_int i) (hU_rpow_int i)
    have hU_le_sum : ∫ ω, U i ω ∂P ≤ ∑ j : Fin n, ∫ ω, X j ω ∂P := by
      rw [show (∫ ω, U i ω ∂P) = ∑ j ∈ Finset.univ.erase i, ∫ ω, X j ω ∂P from
        integral_finsetSum _ fun j _ ↦ hint1 j]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
        fun j _ _ ↦ integral_nonneg (hnn j)
    refine hconc.trans (Real.rpow_le_rpow (integral_nonneg (hU_nn i)) hU_le_sum (by linarith))
  have hcross_le : ∑ i : Fin n, ∫ ω, X i ω * U i ω ^ (t - 1) ∂P ≤
      (∑ i : Fin n, ∫ ω, X i ω ∂P) ^ t := by
    calc ∑ i : Fin n, ∫ ω, X i ω * U i ω ^ (t - 1) ∂P
        = ∑ i : Fin n, (∫ ω, X i ω ∂P) * (∫ ω, U i ω ^ (t - 1) ∂P) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (hterm_indep i).integral_fun_mul_eq_mul_integral
            (hmeas i).aestronglyMeasurable ((hU_meas i).pow_const (t - 1)).aestronglyMeasurable
      _ ≤ ∑ i : Fin n, (∫ ω, X i ω ∂P) * (∑ j : Fin n, ∫ ω, X j ω ∂P) ^ (t - 1) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hjensen i) (integral_nonneg (hnn i))
      _ = (∑ i : Fin n, ∫ ω, X i ω ∂P) * (∑ j : Fin n, ∫ ω, X j ω ∂P) ^ (t - 1) :=
          (Finset.sum_mul Finset.univ _ _).symm
      _ = (∑ i : Fin n, ∫ ω, X i ω ∂P) ^ t :=
          (rpow_eq_self_mul_rpow_sub_one
            (Finset.sum_nonneg fun i _ ↦ integral_nonneg (hnn i)) ht1).symm
  calc ∫ ω, (∑ i : Fin n, X i ω) ^ t ∂P
      ≤ ∫ ω, ∑ i : Fin n, (X i ω ^ t + X i ω * U i ω ^ (t - 1)) ∂P :=
        integral_mono hS_int hrhs_int hpt
    _ = ∑ i : Fin n, (∫ ω, X i ω ^ t ∂P + ∫ ω, X i ω * U i ω ^ (t - 1) ∂P) := by
        rw [integral_finsetSum Finset.univ (f := fun i ω ↦ X i ω ^ t + X i ω * U i ω ^ (t - 1))
          fun i _ ↦ (hint i).add (hterm_int i)]
        exact Finset.sum_congr rfl fun i _ ↦ integral_add (hint i) (hterm_int i)
    _ = (∑ i : Fin n, ∫ ω, X i ω ^ t ∂P) + ∑ i : Fin n, ∫ ω, X i ω * U i ω ^ (t - 1) ∂P :=
        Finset.sum_add_distrib
    _ ≤ (∑ i : Fin n, ∫ ω, X i ω ^ t ∂P) + (∑ i : Fin n, ∫ ω, X i ω ∂P) ^ t :=
        add_le_add_right hcross_le _
    _ ≤ 2 * max (∑ i : Fin n, ∫ ω, X i ω ^ t ∂P) ((∑ i : Fin n, ∫ ω, X i ω ∂P) ^ t) := by
        have h1 : ∑ i : Fin n, ∫ ω, X i ω ^ t ∂P ≤
            max (∑ i : Fin n, ∫ ω, X i ω ^ t ∂P) ((∑ i : Fin n, ∫ ω, X i ω ∂P) ^ t) :=
          le_max_left _ _
        have h2 : (∑ i : Fin n, ∫ ω, X i ω ∂P) ^ t ≤
            max (∑ i : Fin n, ∫ ω, X i ω ^ t ∂P) ((∑ i : Fin n, ∫ ω, X i ω ∂P) ^ t) :=
          le_max_right _ _
        linarith

private lemma rpow_sub_one_le_young_linear {y t : ℝ} (hy : 0 ≤ y) (ht : 2 < t) :
    y ^ (t - 1) ≤ (1 / (t - 1)) * y + ((t - 2) / (t - 1)) * y ^ t := by
  have ht1 : 1 < t - 1 := by linarith
  have hpq : (t - 1).HolderConjugate ((t - 1) / (t - 2)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨ht1, ?_⟩
    field_simp
    ring
  have hprod : y ^ (t - 1) = y ^ (1 / (t - 1)) * (y ^ t) ^ (1 / ((t - 1) / (t - 2))) := by
    rcases hy.eq_or_lt with rfl | hy_pos
    · have h1 : (t - 1) ≠ 0 := by linarith
      have h2 : (1 / (t - 1)) ≠ 0 := one_div_ne_zero h1
      rw [Real.zero_rpow h1, Real.zero_rpow h2, zero_mul]
    · rw [← Real.rpow_mul hy_pos.le, ← Real.rpow_add hy_pos]
      congr 1
      field_simp
      ring
  have hyoung := Real.young_inequality_of_nonneg (Real.rpow_nonneg hy (1 / (t - 1)))
    (Real.rpow_nonneg (Real.rpow_nonneg hy t) (1 / ((t - 1) / (t - 2)))) hpq
  have ha_pow : (y ^ (1 / (t - 1))) ^ (t - 1) = y := by
    rw [← Real.rpow_mul hy, one_div_mul_cancel (by linarith : t - 1 ≠ 0), Real.rpow_one]
  have hb_pow : ((y ^ t) ^ (1 / ((t - 1) / (t - 2)))) ^ ((t - 1) / (t - 2)) = y ^ t := by
    rw [← Real.rpow_mul (Real.rpow_nonneg hy t),
      one_div_mul_cancel (by positivity : (t - 1) / (t - 2) ≠ 0), Real.rpow_one]
  rw [hprod]
  refine hyoung.trans_eq ?_
  rw [ha_pow, hb_pow, div_eq_inv_mul, div_eq_inv_mul, inv_div]
  ring

private lemma sum_integral_rpow_sub_one_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} {t c : ℝ} (ht : 2 < t) (hc_pos : 0 < c)
    (hnn : ∀ i ω, 0 ≤ X i ω) (hint1 : ∀ i, Integrable (X i) P)
    (hint_prev : ∀ i, Integrable (fun ω ↦ (X i ω) ^ (t - 1)) P)
    (hint : ∀ i, Integrable (fun ω ↦ (X i ω) ^ t) P)
    (hE_le : ∑ i : Fin n, ∫ ω, X i ω ∂P ≤ c)
    (hM_le : ∑ i : Fin n, ∫ ω, X i ω ^ t ∂P ≤ c ^ t) :
    ∑ i : Fin n, ∫ ω, X i ω ^ (t - 1) ∂P ≤ c ^ (t - 1) := by
  have hstep1 : ∀ i : Fin n, ∫ ω, (X i ω / c) ^ (t - 1) ∂P ≤
      (1 / (t - 1)) * ((∫ ω, X i ω ∂P) / c) +
        ((t - 2) / (t - 1)) * ((∫ ω, X i ω ^ t ∂P) / c ^ t) := fun i ↦ by
    have hint_y : Integrable (fun ω ↦ (X i ω / c) ^ (t - 1)) P := by
      simpa [Real.div_rpow (hnn i _) hc_pos.le] using (hint_prev i).div_const (c ^ (t - 1))
    have hlin1 : Integrable (fun ω ↦ (1 / (t - 1)) * (X i ω / c)) P :=
      ((hint1 i).div_const c).const_mul _
    have hlin2 : Integrable (fun ω ↦ ((t - 2) / (t - 1)) * (X i ω / c) ^ t) P := by
      have hr : Integrable (fun ω ↦ (X i ω / c) ^ t) P := by
        simpa [Real.div_rpow (hnn i _) hc_pos.le] using (hint i).div_const (c ^ t)
      exact hr.const_mul _
    have hpt_y := integral_mono hint_y (hlin1.add hlin2) fun ω ↦
      rpow_sub_one_le_young_linear (div_nonneg (hnn i ω) hc_pos.le) ht
    refine hpt_y.trans_eq ?_
    change ∫ ω, (1 / (t - 1)) * (X i ω / c) + ((t - 2) / (t - 1)) * (X i ω / c) ^ t ∂P = _
    rw [integral_add hlin1 hlin2, integral_const_mul, integral_const_mul, integral_div]
    have hrpow_eq : (fun ω ↦ (X i ω / c) ^ t) = fun ω ↦ X i ω ^ t / c ^ t := by
      ext ω
      exact Real.div_rpow (hnn i ω) hc_pos.le t
    rw [hrpow_eq, integral_div]
  have hdiv_le : (∑ i : Fin n, ∫ ω, X i ω ^ (t - 1) ∂P) / c ^ (t - 1) ≤ 1 := by
    have hsum_eq : (∑ i : Fin n, ∫ ω, X i ω ^ (t - 1) ∂P) / c ^ (t - 1) =
        ∑ i : Fin n, ∫ ω, (X i ω / c) ^ (t - 1) ∂P := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← integral_div]
      congr 1
      ext ω
      exact (Real.div_rpow (hnn i ω) hc_pos.le (t - 1)).symm
    rw [hsum_eq]
    calc ∑ i : Fin n, ∫ ω, (X i ω / c) ^ (t - 1) ∂P
        ≤ ∑ i : Fin n, ((1 / (t - 1)) * ((∫ ω, X i ω ∂P) / c) +
            ((t - 2) / (t - 1)) * ((∫ ω, X i ω ^ t ∂P) / c ^ t)) :=
          Finset.sum_le_sum fun i _ ↦ hstep1 i
      _ = (1 / (t - 1)) * ((∑ i : Fin n, ∫ ω, X i ω ∂P) / c) +
            ((t - 2) / (t - 1)) * ((∑ i : Fin n, ∫ ω, X i ω ^ t ∂P) / c ^ t) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.sum_div, ← Finset.sum_div]
      _ ≤ (1 / (t - 1)) * 1 + ((t - 2) / (t - 1)) * 1 := by
          have ht_sub_pos : 0 < t - 1 := by linarith
          have ht_two_nn : 0 ≤ t - 2 := by linarith
          have hE_div : (∑ i : Fin n, ∫ ω, X i ω ∂P) / c ≤ 1 := (div_le_one hc_pos).mpr hE_le
          have hM_div : (∑ i : Fin n, ∫ ω, X i ω ^ t ∂P) / c ^ t ≤ 1 :=
            (div_le_one (Real.rpow_pos_of_pos hc_pos t)).mpr hM_le
          gcongr
      _ = 1 := by
          have ht_sub_ne : t - 1 ≠ 0 := by linarith
          field_simp
          ring
  exact (div_le_one (Real.rpow_pos_of_pos hc_pos (t - 1))).mp hdiv_le

private lemma integral_sum_rpow_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} {t : ℝ} (ht : 2 < t)
    (h_indep : iIndepFun X P) (hnn : ∀ i ω, 0 ≤ X i ω) (hmeas : ∀ i, Measurable (X i))
    (hint : ∀ i, Integrable (fun ω ↦ (X i ω) ^ t) P)
    (ih : ∫ ω, (∑ i : Fin n, X i ω) ^ (t - 1) ∂P ≤
      rosenthalNonnegConst (t - 1) *
        max (∑ i : Fin n, ∫ ω, (X i ω) ^ (t - 1) ∂P)
            ((∑ i : Fin n, ∫ ω, X i ω ∂P) ^ (t - 1))) :
    ∫ ω, (∑ i : Fin n, X i ω) ^ t ∂P ≤
      rosenthalNonnegConst t *
        max (∑ i : Fin n, ∫ ω, (X i ω) ^ t ∂P) ((∑ i : Fin n, ∫ ω, X i ω ∂P) ^ t) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have ht1 : 1 ≤ t := by linarith
  have ht_prev : 1 ≤ t - 1 := by linarith
  have hint1 : ∀ i, Integrable (X i) P := fun i ↦ by
    simpa using integrable_rpow_of_le_of_nonneg zero_le_one ht1 (hnn i) (hmeas i) (hint i)
  have hint_prev : ∀ i, Integrable (fun ω ↦ (X i ω) ^ (t - 1)) P := fun i ↦
    integrable_rpow_of_le_of_nonneg (by linarith) (by linarith) (hnn i) (hmeas i) (hint i)
  have hS_int : Integrable (fun ω ↦ (∑ i : Fin n, X i ω) ^ t) P :=
    integrable_sum_rpow_of_nonneg ht1 hnn hmeas hint
  have hS_prev_int : Integrable (fun ω ↦ (∑ i : Fin n, X i ω) ^ (t - 1)) P :=
    integrable_sum_rpow_of_nonneg ht_prev hnn hmeas hint_prev
  let S : Ω → ℝ := fun ω ↦ ∑ i : Fin n, X i ω
  let U : Fin n → Ω → ℝ := fun i ω ↦ ∑ j ∈ Finset.univ.erase i, X j ω
  have hS_nn : ∀ ω, 0 ≤ S ω := fun ω ↦ Finset.sum_nonneg fun i _ ↦ hnn i ω
  have hU_nn : ∀ i ω, 0 ≤ U i ω := fun i ω ↦ Finset.sum_nonneg fun j _ ↦ hnn j ω
  have hU_meas : ∀ i, Measurable (U i) := fun i ↦ Finset.measurable_sum _ fun j _ ↦ hmeas j
  have hU_rpow_int : ∀ i, Integrable (fun ω ↦ U i ω ^ (t - 1)) P := fun i ↦ by
    refine hS_prev_int.mono' ((hU_meas i).pow_const (t - 1)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hU_nn i ω) (t - 1))]
    exact Real.rpow_le_rpow (hU_nn i ω)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
        fun j _ _ ↦ hnn j ω) (by linarith)
  have hterm_indep : ∀ i, IndepFun (X i) (fun ω ↦ U i ω ^ (t - 1)) P := fun i ↦
    indepFun_mul_sum_erase_rpow h_indep hmeas i (t - 1)
  have hterm_int : ∀ i, Integrable (fun ω ↦ X i ω * U i ω ^ (t - 1)) P := fun i ↦
    (hterm_indep i).integrable_mul (hint1 i) (hU_rpow_int i)
  have hpt : ∀ ω, S ω ^ t ≤
      (2 : ℝ) ^ (t - 2) * ∑ i : Fin n, (X i ω ^ t + X i ω * U i ω ^ (t - 1)) := fun ω ↦ by
    calc S ω ^ t
        = S ω * S ω ^ (t - 1) := rpow_eq_self_mul_rpow_sub_one (hS_nn ω) ht1
      _ = ∑ i : Fin n, X i ω * (X i ω + U i ω) ^ (t - 1) := by
          dsimp only [S]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsplit : ∑ j : Fin n, X j ω = X i ω + U i ω :=
            (Finset.add_sum_erase Finset.univ (fun j ↦ X j ω) (Finset.mem_univ i)).symm
          rw [hsplit]
      _ ≤ ∑ i : Fin n, X i ω * ((2 : ℝ) ^ (t - 2) * (X i ω ^ (t - 1) + U i ω ^ (t - 1))) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hrpow := rpow_add_le_two_rpow_add_rpow (hnn i ω) (hU_nn i ω) ht_prev
          rw [show (t - 1) - 1 = t - 2 by ring] at hrpow
          exact mul_le_mul_of_nonneg_left hrpow (hnn i ω)
      _ = (2 : ℝ) ^ (t - 2) * ∑ i : Fin n, (X i ω ^ t + X i ω * U i ω ^ (t - 1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_add, rpow_eq_self_mul_rpow_sub_one (hnn i ω) ht1]
          ring
  have hrhs_int : Integrable
      (fun ω ↦ (2 : ℝ) ^ (t - 2) * ∑ i : Fin n, (X i ω ^ t + X i ω * U i ω ^ (t - 1))) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦ (hint i).add (hterm_int i)).const_mul _
  have hU_int_le : ∀ i, ∫ ω, U i ω ^ (t - 1) ∂P ≤ ∫ ω, S ω ^ (t - 1) ∂P := fun i ↦
    integral_mono (hU_rpow_int i) hS_prev_int fun ω ↦
      Real.rpow_le_rpow (hU_nn i ω)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
          fun j _ _ ↦ hnn j ω) (by linarith)
  have hcross_le : ∑ i : Fin n, ∫ ω, X i ω * U i ω ^ (t - 1) ∂P ≤
      (∑ i : Fin n, ∫ ω, X i ω ∂P) * ∫ ω, S ω ^ (t - 1) ∂P := by
    calc ∑ i : Fin n, ∫ ω, X i ω * U i ω ^ (t - 1) ∂P
        = ∑ i : Fin n, (∫ ω, X i ω ∂P) * ∫ ω, U i ω ^ (t - 1) ∂P := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (hterm_indep i).integral_fun_mul_eq_mul_integral
            (hmeas i).aestronglyMeasurable ((hU_meas i).pow_const (t - 1)).aestronglyMeasurable
      _ ≤ ∑ i : Fin n, (∫ ω, X i ω ∂P) * ∫ ω, S ω ^ (t - 1) ∂P :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hU_int_le i) (integral_nonneg (hnn i))
      _ = (∑ i : Fin n, ∫ ω, X i ω ∂P) * ∫ ω, S ω ^ (t - 1) ∂P :=
          (Finset.sum_mul Finset.univ _ _).symm
  set Mt : ℝ := ∑ i : Fin n, ∫ ω, X i ω ^ t ∂P
  set E1 : ℝ := ∑ i : Fin n, ∫ ω, X i ω ∂P
  set K : ℝ := max Mt (E1 ^ t)
  have hMt_nn : 0 ≤ Mt :=
    Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ Real.rpow_nonneg (hnn i ω) t
  have hE1_nn : 0 ≤ E1 := Finset.sum_nonneg fun i _ ↦ integral_nonneg (hnn i)
  have hK_nn : 0 ≤ K := le_trans hMt_nn (le_max_left _ _)
  have hE_S_bound : ∫ ω, S ω ^ t ∂P ≤
      (2 : ℝ) ^ (t - 2) * (Mt + E1 * ∫ ω, S ω ^ (t - 1) ∂P) := by
    calc ∫ ω, S ω ^ t ∂P
        ≤ ∫ ω, (2 : ℝ) ^ (t - 2) * ∑ i : Fin n, (X i ω ^ t + X i ω * U i ω ^ (t - 1)) ∂P :=
          integral_mono hS_int hrhs_int hpt
      _ = (2 : ℝ) ^ (t - 2) *
            ∑ i : Fin n, (∫ ω, X i ω ^ t ∂P + ∫ ω, X i ω * U i ω ^ (t - 1) ∂P) := by
          rw [integral_const_mul,
            integral_finsetSum Finset.univ (f := fun i ω ↦ X i ω ^ t + X i ω * U i ω ^ (t - 1))
              fun i _ ↦ (hint i).add (hterm_int i)]
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ integral_add (hint i) (hterm_int i)
      _ = (2 : ℝ) ^ (t - 2) * (Mt + ∑ i : Fin n, ∫ ω, X i ω * U i ω ^ (t - 1) ∂P) := by
          rw [Finset.sum_add_distrib]
      _ ≤ (2 : ℝ) ^ (t - 2) * (Mt + E1 * ∫ ω, S ω ^ (t - 1) ∂P) :=
          mul_le_mul_of_nonneg_left (add_le_add_right hcross_le Mt) (by positivity)
  rcases hK_nn.eq_or_lt with hK0 | hK_pos
  · have hMt0 : Mt = 0 := le_antisymm ((le_max_left _ _).trans hK0.symm.le) hMt_nn
    have hE1t0 : E1 ^ t = 0 := le_antisymm ((le_max_right _ _).trans hK0.symm.le)
      (Real.rpow_nonneg hE1_nn t)
    have hE10 : E1 = 0 := (Real.rpow_eq_zero hE1_nn (by linarith)).mp hE1t0
    rw [hMt0, hE10, zero_mul, add_zero, mul_zero] at hE_S_bound
    simpa [← hK0] using hE_S_bound
  · set c : ℝ := K ^ (1 / t)
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hK_pos (1 / t)
    have hct : c ^ t = K := by
      dsimp only [c]
      rw [← Real.rpow_mul hK_nn, one_div_mul_cancel (by linarith), Real.rpow_one]
    have hE1_le_c : E1 ≤ c := by
      rw [← Real.rpow_le_rpow_iff hE1_nn hc_pos.le (by linarith : 0 < t), hct]
      exact le_max_right _ _
    have hE1_prev_le : E1 ^ (t - 1) ≤ c ^ (t - 1) :=
      Real.rpow_le_rpow hE1_nn hE1_le_c (by linarith)
    have hM_prev_le : ∑ i : Fin n, ∫ ω, X i ω ^ (t - 1) ∂P ≤ c ^ (t - 1) :=
      sum_integral_rpow_sub_one_le ht hc_pos hnn hint1 hint_prev hint hE1_le_c
        (by rw [hct]; exact le_max_left _ _)
    have hmax_prev : max (∑ i : Fin n, ∫ ω, X i ω ^ (t - 1) ∂P) (E1 ^ (t - 1)) ≤ c ^ (t - 1) :=
      max_le hM_prev_le hE1_prev_le
    have hE_prev_le : ∫ ω, S ω ^ (t - 1) ∂P ≤ rosenthalNonnegConst (t - 1) * c ^ (t - 1) :=
      ih.trans (mul_le_mul_of_nonneg_left hmax_prev (rosenthalNonnegConst_pos _).le)
    have hcross_K : E1 * ∫ ω, S ω ^ (t - 1) ∂P ≤ rosenthalNonnegConst (t - 1) * K := by
      calc E1 * ∫ ω, S ω ^ (t - 1) ∂P
          ≤ c * (rosenthalNonnegConst (t - 1) * c ^ (t - 1)) :=
            mul_le_mul hE1_le_c hE_prev_le
              (integral_nonneg fun ω ↦ Real.rpow_nonneg (hS_nn ω) (t - 1)) hc_pos.le
        _ = rosenthalNonnegConst (t - 1) * (c * c ^ (t - 1)) := by ring
        _ = rosenthalNonnegConst (t - 1) * K := by
            rw [← rpow_eq_self_mul_rpow_sub_one hc_pos.le ht1, hct]
    have hconst_le : (2 : ℝ) ^ (t - 2) * (1 + rosenthalNonnegConst (t - 1)) ≤
        rosenthalNonnegConst t := by
      rw [rosenthalNonnegConst_def, rosenthalNonnegConst_def]
      have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ ((t - 1) ^ 2) := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by nlinarith : (1 : ℝ) ≤ (t - 1) ^ 2)
      calc (2 : ℝ) ^ (t - 2) * (1 + (2 : ℝ) ^ ((t - 1) ^ 2))
          ≤ (2 : ℝ) ^ (t - 2) * (2 * (2 : ℝ) ^ ((t - 1) ^ 2)) := by
            gcongr; linarith
        _ = (2 : ℝ) ^ (t - 2 + 1 + (t - 1) ^ 2) := by
            rw [Real.rpow_add zero_lt_two, Real.rpow_add zero_lt_two, Real.rpow_one]
            ring
        _ ≤ (2 : ℝ) ^ (t ^ 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by nlinarith)
    calc ∫ ω, S ω ^ t ∂P
        ≤ (2 : ℝ) ^ (t - 2) * (Mt + E1 * ∫ ω, S ω ^ (t - 1) ∂P) := hE_S_bound
      _ ≤ (2 : ℝ) ^ (t - 2) * (K + rosenthalNonnegConst (t - 1) * K) := by
          gcongr
          exact le_max_left _ _
      _ = (2 : ℝ) ^ (t - 2) * (1 + rosenthalNonnegConst (t - 1)) * K := by ring
      _ ≤ rosenthalNonnegConst t * K :=
          mul_le_mul_of_nonneg_right hconst_le hK_nn

/-- **Non-negative Rosenthal's inequality** (`\label{lem:rosenthal}`): for a probability space
`(Ω, P)`, mutually independent non-negative random variables `X : Fin n → Ω → ℝ` in `L^t(P)`,
and real exponent `t ≥ 1`,
`∫ ω, (∑ i, X i ω) ^ t ∂P ≤ rosenthalNonnegConst t * max (∑ i, ∫ ω, (X i ω) ^ t ∂P)
  ((∑ i, ∫ ω, X i ω ∂P) ^ t)`. -/
theorem integral_sum_rpow_le_rosenthal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} {t : ℝ} (ht : 1 ≤ t)
    (h_indep : iIndepFun X P) (hnn : ∀ i ω, 0 ≤ X i ω) (hmeas : ∀ i, Measurable (X i))
    (hint : ∀ i, Integrable (fun ω ↦ (X i ω) ^ t) P) :
    ∫ ω, (∑ i : Fin n, X i ω) ^ t ∂P ≤
      rosenthalNonnegConst t *
        max (∑ i : Fin n, ∫ ω, (X i ω) ^ t ∂P) ((∑ i : Fin n, ∫ ω, X i ω ∂P) ^ t) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have h_ind : ∀ m : ℕ, ∀ r : ℝ, 1 ≤ r → r ≤ (m : ℝ) + 2 →
      (∀ i, Integrable (fun ω ↦ (X i ω) ^ r) P) →
      ∫ ω, (∑ i : Fin n, X i ω) ^ r ∂P ≤
        rosenthalNonnegConst r *
          max (∑ i : Fin n, ∫ ω, (X i ω) ^ r ∂P) ((∑ i : Fin n, ∫ ω, X i ω ∂P) ^ r) := by
    intro m
    induction m with
    | zero =>
      intro r hr1 hr2 hr_int
      have hr2' : r ≤ 2 := by simpa using hr2
      have h2 := integral_sum_rpow_le_two hr1 hr2' h_indep hnn hmeas hr_int
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ ?_)
      · rw [rosenthalNonnegConst_def]
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by nlinarith : (1 : ℝ) ≤ r ^ 2)
      · exact le_trans (Finset.sum_nonneg fun i _ ↦
          integral_nonneg fun ω ↦ Real.rpow_nonneg (hnn i ω) r) (le_max_left _ _)
    | succ m ih =>
      intro r hr1 hr_le hr_int
      rcases le_or_gt r 2 with hr2 | hr2
      · have h2 := integral_sum_rpow_le_two hr1 hr2 h_indep hnn hmeas hr_int
        refine h2.trans (mul_le_mul_of_nonneg_right ?_ ?_)
        · rw [rosenthalNonnegConst_def]
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by nlinarith : (1 : ℝ) ≤ r ^ 2)
        · exact le_trans (Finset.sum_nonneg fun i _ ↦
            integral_nonneg fun ω ↦ Real.rpow_nonneg (hnn i ω) r) (le_max_left _ _)
      · have hr_prev_int : ∀ i, Integrable (fun ω ↦ (X i ω) ^ (r - 1)) P := fun i ↦
          integrable_rpow_of_le_of_nonneg (by linarith) (by linarith) (hnn i) (hmeas i)
            (hr_int i)
        have h_ih := ih (r - 1) (by linarith) (by push_cast at hr_le ⊢; linarith) hr_prev_int
        exact integral_sum_rpow_step hr2 h_indep hnn hmeas hr_int h_ih
  obtain ⟨m, hm⟩ := exists_nat_ge (t - 2)
  exact h_ind m t ht (by linarith) hint

/-- Natural-power specialization of `integral_sum_rpow_le_rosenthal` for `k : ℕ` with `1 ≤ k`. -/
theorem integral_sum_pow_le_rosenthal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k : ℕ} {X : Fin n → Ω → ℝ} (hk : 1 ≤ k) (h_indep : iIndepFun X P)
    (hnn : ∀ i ω, 0 ≤ X i ω) (hmeas : ∀ i, Measurable (X i))
    (hint : ∀ i, Integrable (fun ω ↦ X i ω ^ k) P) :
    ∫ ω, (∑ i : Fin n, X i ω) ^ k ∂P ≤
      rosenthalNonnegConst k *
        max (∑ i : Fin n, ∫ ω, X i ω ^ k ∂P) ((∑ i : Fin n, ∫ ω, X i ω ∂P) ^ k) := by
  have hk_real : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hint_rpow : ∀ i, Integrable (fun ω ↦ (X i ω) ^ (k : ℝ)) P := fun i ↦ by
    simpa only [Real.rpow_natCast] using hint i
  have h := integral_sum_rpow_le_rosenthal hk_real h_indep hnn hmeas hint_rpow
  simpa only [Real.rpow_natCast] using h

/-! ### Gaussian eighth-norm moment bound -/

/-- Exact eighth norm moment of the `p`-dimensional standard Gaussian:
`∫ z, ‖z‖ ^ 8 ∂stdGaussian (EuclideanSpace ℝ (Fin p)) = p * (p + 2) * (p + 4) * (p + 6)`. -/
theorem integral_norm_pow_eight_stdGaussian (p : ℕ) :
    ∫ z : EuclideanSpace ℝ (Fin p), ‖z‖ ^ 8 ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) =
      (p : ℝ) * (p + 2) * (p + 4) * (p + 6) := by
  have hmap : ∫ z : EuclideanSpace ℝ (Fin p), ‖z‖ ^ 8
      ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) =
      ∫ x : ℝ, x ^ 4 ∂(TauCeti.Probability.chiSquaredMeasure (p : ℝ)) := by
    have hlaw : (stdGaussian (EuclideanSpace ℝ (Fin p))).map (fun z ↦ ‖z‖ ^ 2) =
        TauCeti.Probability.chiSquaredMeasure (p : ℝ) := by
      simpa only [finrank_euclideanSpace_fin] using
        TauCeti.Probability.stdGaussian_map_norm_sq (EuclideanSpace ℝ (Fin p))
    rw [← hlaw, integral_map (by fun_prop) (by fun_prop)]
    congr 1
    ext z
    ring
  rw [hmap]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have ha_pos : (0 : ℝ) < (p : ℝ) / 2 := half_pos hp_pos
    rw [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hp_pos,
      TauCeti.Probability.integral_pow_gammaMeasure ha_pos one_half_pos 4]
    have hG : Real.Gamma ((p : ℝ) / 2 + 4) =
        ((p : ℝ) / 2 + 3) * ((p : ℝ) / 2 + 2) * ((p : ℝ) / 2 + 1) * ((p : ℝ) / 2) *
          Real.Gamma ((p : ℝ) / 2) := by
      have h1 : (p : ℝ) / 2 + 4 = ((p : ℝ) / 2 + 3) + 1 := by ring
      have h2 : (p : ℝ) / 2 + 3 = ((p : ℝ) / 2 + 2) + 1 := by ring
      have h3 : (p : ℝ) / 2 + 2 = ((p : ℝ) / 2 + 1) + 1 := by ring
      have h4 : (p : ℝ) / 2 + 1 = ((p : ℝ) / 2) + 1 := by ring
      rw [h1, Real.Gamma_add_one (by positivity)]
      rw [h2, Real.Gamma_add_one (by positivity)]
      rw [h3, Real.Gamma_add_one (by positivity)]
      rw [h4, Real.Gamma_add_one ha_pos.ne']
      ring
    norm_num only [Nat.cast_ofNat]
    rw [hG]
    have hGa_ne : Real.Gamma ((p : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos ha_pos).ne'
    field_simp
    ring

/-- Every natural power `‖X ω‖ ^ m` of a multivariate Gaussian random vector is integrable. -/
theorem integrable_norm_pow_of_hasLaw_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℕ} {X : Ω → EuclideanSpace ℝ (Fin p)}
    {μ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    (hX : HasLaw X (multivariateGaussian μ S) P) (m : ℕ) :
    Integrable (fun ω ↦ ‖X ω‖ ^ m) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hmem : MemLp X m P :=
    hX.memLp (IsGaussian.memLp_id (multivariateGaussian μ S) m (by simp))
  exact hmem.integrable_norm_pow'

private lemma norm_sq_toEuclideanCLM_sqrt {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (z : EuclideanSpace ℝ (Fin p)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z‖ ^ 2 = ⟪z, S.toEuclideanLin z⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq]
  nth_rw 2 [show Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z =
      (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z) by simp]
  rw [Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin S 1 z,
    Matrix.mul_one, CFC.sqrt_mul_sqrt_self S hS.nonneg]

private lemma integral_norm_pow_eight_le_of_multivariateGaussian_aux {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ} (hp : 1 ≤ p) {X : Ω → EuclideanSpace ℝ (Fin p)}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) {C_X : ℝ}
    (hS_le : ∀ v : EuclideanSpace ℝ (Fin p), ⟪v, S.toEuclideanLin v⟫_ℝ ≤ (C_X / p) * ‖v‖ ^ 2)
    (hX : HasLaw X (multivariateGaussian 0 S) P) :
    ∫ ω, ‖X ω‖ ^ 8 ∂P ≤
      C_X ^ 4 * ((1 + 2 / (p : ℝ)) * (1 + 4 / (p : ℝ)) * (1 + 6 / (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hlaw_int : ∫ ω, ‖X ω‖ ^ 8 ∂P =
      ∫ z : EuclideanSpace ℝ (Fin p),
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z‖ ^ 8
          ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) := by
    have hx : ∫ ω, ‖X ω‖ ^ 8 ∂P =
        ∫ x : EuclideanSpace ℝ (Fin p), ‖x‖ ^ 8 ∂(multivariateGaussian 0 S) := by
      simpa [Function.comp_def] using
        hX.integral_comp (f := fun x : EuclideanSpace ℝ (Fin p) ↦ ‖x‖ ^ 8) (by fun_prop)
    rw [hx, TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S,
      integral_map (by fun_prop) (by fun_prop)]
  have hpt : ∀ z : EuclideanSpace ℝ (Fin p),
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z‖ ^ 8 ≤ (C_X / p) ^ 4 * ‖z‖ ^ 8 := fun z ↦ by
    have hsq_le : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z‖ ^ 2 ≤ (C_X / p) * ‖z‖ ^ 2 := by
      rw [norm_sq_toEuclideanCLM_sqrt hS z]
      exact hS_le z
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z‖ ^ 8
        = (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z‖ ^ 2) ^ 4 := by ring
      _ ≤ ((C_X / p) * ‖z‖ ^ 2) ^ 4 := pow_le_pow_left₀ (sq_nonneg _) hsq_le 4
      _ = (C_X / p) ^ 4 * ‖z‖ ^ 8 := by ring
  have hint_lhs : Integrable (fun z : EuclideanSpace ℝ (Fin p) ↦
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z‖ ^ 8)
      (stdGaussian (EuclideanSpace ℝ (Fin p))) := by
    have hlaw_z : HasLaw (fun z : EuclideanSpace ℝ (Fin p) ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z) (multivariateGaussian 0 S)
        (stdGaussian (EuclideanSpace ℝ (Fin p))) :=
      ⟨by fun_prop, (TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S).symm⟩
    exact integrable_norm_pow_of_hasLaw_multivariateGaussian hlaw_z 8
  have hint_rhs : Integrable (fun z : EuclideanSpace ℝ (Fin p) ↦ (C_X / p) ^ 4 * ‖z‖ ^ 8)
      (stdGaussian (EuclideanSpace ℝ (Fin p))) := by
    have hlaw_id : HasLaw (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
        (multivariateGaussian 0 (1 : Matrix (Fin p) (Fin p) ℝ))
        (stdGaussian (EuclideanSpace ℝ (Fin p))) := by
      rw [multivariateGaussian_zero_one]
      exact HasLaw.id
    exact (integrable_norm_pow_of_hasLaw_multivariateGaussian hlaw_id 8).const_mul _
  rw [hlaw_int]
  calc ∫ z : EuclideanSpace ℝ (Fin p),
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z‖ ^ 8
          ∂(stdGaussian (EuclideanSpace ℝ (Fin p)))
      ≤ ∫ z : EuclideanSpace ℝ (Fin p), (C_X / p) ^ 4 * ‖z‖ ^ 8
          ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) :=
        integral_mono hint_lhs hint_rhs hpt
    _ = (C_X / p) ^ 4 * ((p : ℝ) * (p + 2) * (p + 4) * (p + 6)) := by
        rw [integral_const_mul, integral_norm_pow_eight_stdGaussian]
    _ = C_X ^ 4 * ((1 + 2 / (p : ℝ)) * (1 + 4 / (p : ℝ)) * (1 + 6 / (p : ℝ))) := by
        field_simp

/-- **Repaired Gaussian eighth-norm moment bound** (`\label{lem:sum_xi_conc}`): for `p ≥ 2` and a
centered multivariate Gaussian `X ~ N(0, S)` with `vᵀ S v ≤ (C_X / p) ‖v‖²`,
`∫ ω, ‖X ω‖ ^ 8 ∂P ≤ 24 * C_X ^ 4`. -/
theorem integral_norm_pow_eight_le_of_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℕ} (hp : 2 ≤ p) {X : Ω → EuclideanSpace ℝ (Fin p)}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) {C_X : ℝ} (hC : 0 ≤ C_X)
    (hS_le : ∀ v : EuclideanSpace ℝ (Fin p), ⟪v, S.toEuclideanLin v⟫_ℝ ≤ (C_X / p) * ‖v‖ ^ 2)
    (hX : HasLaw X (multivariateGaussian 0 S) P) :
    ∫ ω, ‖X ω‖ ^ 8 ∂P ≤ 24 * C_X ^ 4 := by
  have hp_ge2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp
  have hp1 : 1 ≤ p := le_trans (by norm_num) hp
  have h1 : 1 + 2 / (p : ℝ) ≤ 2 := by
    have : 2 / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hp_ge2
    linarith
  have h2 : 1 + 4 / (p : ℝ) ≤ 3 := by
    have : 4 / (p : ℝ) ≤ 2 := (div_le_iff₀ (by linarith : (0 : ℝ) < p)).mpr (by linarith)
    linarith
  have h3 : 1 + 6 / (p : ℝ) ≤ 4 := by
    have : 6 / (p : ℝ) ≤ 3 := (div_le_iff₀ (by linarith : (0 : ℝ) < p)).mpr (by linarith)
    linarith
  have hprod : (1 + 2 / (p : ℝ)) * (1 + 4 / (p : ℝ)) * (1 + 6 / (p : ℝ)) ≤ 24 := by
    have hnn1 : 0 ≤ 1 + 2 / (p : ℝ) := by positivity
    have hnn2 : 0 ≤ 1 + 4 / (p : ℝ) := by positivity
    have hnn3 : 0 ≤ 1 + 6 / (p : ℝ) := by positivity
    calc (1 + 2 / (p : ℝ)) * (1 + 4 / (p : ℝ)) * (1 + 6 / (p : ℝ))
        ≤ 2 * 3 * 4 := mul_le_mul (mul_le_mul h1 h2 hnn2 (by norm_num)) h3 hnn3 (by norm_num)
      _ = 24 := by norm_num
  have haux := integral_norm_pow_eight_le_of_multivariateGaussian_aux hp1 hS hS_le hX
  exact haux.trans ((mul_le_mul_of_nonneg_left hprod (pow_nonneg hC 4)).trans_eq (by ring))

/-- Variant of `integral_norm_pow_eight_le_of_multivariateGaussian` valid for all `p ≥ 1`, with
constant `105 * C_X ^ 4`. -/
theorem integral_norm_pow_eight_le_of_multivariateGaussian_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℕ} (hp : 1 ≤ p) {X : Ω → EuclideanSpace ℝ (Fin p)}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) {C_X : ℝ} (hC : 0 ≤ C_X)
    (hS_le : ∀ v : EuclideanSpace ℝ (Fin p), ⟪v, S.toEuclideanLin v⟫_ℝ ≤ (C_X / p) * ‖v‖ ^ 2)
    (hX : HasLaw X (multivariateGaussian 0 S) P) :
    ∫ ω, ‖X ω‖ ^ 8 ∂P ≤ 105 * C_X ^ 4 := by
  have hp_ge1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp
  have h1 : 1 + 2 / (p : ℝ) ≤ 3 := by
    have : 2 / (p : ℝ) ≤ 2 := (div_le_iff₀ (by linarith : (0 : ℝ) < p)).mpr (by linarith)
    linarith
  have h2 : 1 + 4 / (p : ℝ) ≤ 5 := by
    have : 4 / (p : ℝ) ≤ 4 := (div_le_iff₀ (by linarith : (0 : ℝ) < p)).mpr (by linarith)
    linarith
  have h3 : 1 + 6 / (p : ℝ) ≤ 7 := by
    have : 6 / (p : ℝ) ≤ 6 := (div_le_iff₀ (by linarith : (0 : ℝ) < p)).mpr (by linarith)
    linarith
  have hprod : (1 + 2 / (p : ℝ)) * (1 + 4 / (p : ℝ)) * (1 + 6 / (p : ℝ)) ≤ 105 := by
    have hnn1 : 0 ≤ 1 + 2 / (p : ℝ) := by positivity
    have hnn2 : 0 ≤ 1 + 4 / (p : ℝ) := by positivity
    have hnn3 : 0 ≤ 1 + 6 / (p : ℝ) := by positivity
    calc (1 + 2 / (p : ℝ)) * (1 + 4 / (p : ℝ)) * (1 + 6 / (p : ℝ))
        ≤ 3 * 5 * 7 := mul_le_mul (mul_le_mul h1 h2 hnn2 (by norm_num)) h3 hnn3 (by norm_num)
      _ = 105 := by norm_num
  have haux := integral_norm_pow_eight_le_of_multivariateGaussian_aux hp hS hS_le hX
  exact haux.trans ((mul_le_mul_of_nonneg_left hprod (pow_nonneg hC 4)).trans_eq (by ring))

/-- **Counterexample for `\label{lem:sum_xi_conc}`**: taking `p = 2`, `c_X = C_X = 10`,
and `S = (10 / 2 : ℝ) • 1` satisfies `S.PosDef` and all standing spectral hypotheses, yet
`24 * C_X < ∫ x, ‖x‖ ^ 8 ∂(multivariateGaussian 0 S)` (in fact `240 < 240000`). -/
theorem exists_counterexample_sum_xi_conc_linear_CX :
    ∃ (p : ℕ) (S : Matrix (Fin p) (Fin p) ℝ) (c_X C_X : ℝ),
      2 ≤ p ∧ 0 < c_X ∧ c_X ≤ C_X ∧ S.PosDef ∧
      (∀ v : EuclideanSpace ℝ (Fin p),
        (c_X / p) * ‖v‖ ^ 2 ≤ ⟪v, S.toEuclideanLin v⟫_ℝ ∧
        ⟪v, S.toEuclideanLin v⟫_ℝ ≤ (C_X / p) * ‖v‖ ^ 2) ∧
      24 * C_X < ∫ x : EuclideanSpace ℝ (Fin p), ‖x‖ ^ 8 ∂(multivariateGaussian 0 S) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := (10 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hS_def : S.PosDef := (Matrix.PosDef.one).smul (by norm_num : (0 : ℝ) < 10 / 2)
  have hS_quad : ∀ v : EuclideanSpace ℝ (Fin 2),
      ⟪v, S.toEuclideanLin v⟫_ℝ = (10 / 2 : ℝ) * ‖v‖ ^ 2 := fun v ↦ by
    have hlin : S.toEuclideanLin v = (10 / 2 : ℝ) • v := by
      simp [S, map_smul]
    rw [hlin, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hint : ∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 8 ∂(multivariateGaussian 0 S) = 240000 := by
    rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S,
      integral_map (by fun_prop) (by fun_prop)]
    have hpt : (fun z : EuclideanSpace ℝ (Fin 2) ↦
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z‖ ^ 8) =
        fun z : EuclideanSpace ℝ (Fin 2) ↦ (5 : ℝ) ^ 4 * ‖z‖ ^ 8 := by
      ext z
      have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z‖ ^ 2 = 5 * ‖z‖ ^ 2 := by
        rw [norm_sq_toEuclideanCLM_sqrt hS_def.posSemidef z, hS_quad z]
        norm_num
      calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z‖ ^ 8
          = (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z‖ ^ 2) ^ 4 := by ring
        _ = (5 * ‖z‖ ^ 2) ^ 4 := by rw [hsq]
        _ = (5 : ℝ) ^ 4 * ‖z‖ ^ 8 := by ring
    change ∫ z : EuclideanSpace ℝ (Fin 2),
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z‖ ^ 8
          ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))) = 240000
    rw [hpt, integral_const_mul, integral_norm_pow_eight_stdGaussian 2]
    norm_num
  refine ⟨2, S, 10, 10, le_rfl, by norm_num, le_rfl, hS_def, ?_, ?_⟩
  · intro v
    rw [hS_quad v]
    norm_num
  · rw [hint]
    norm_num

/-! ### Gaussian linear-projection moment helpers -/

/-- A linear projection `ω ↦ ⟪X ω, β⟫_ℝ` of a centered multivariate Gaussian `X ~ N(0, S)`
with `S.PosSemidef` has centered univariate Gaussian law with variance `⟪β, S β⟫_ℝ`. -/
theorem hasLaw_inner_of_hasLaw_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℕ} {X : Ω → EuclideanSpace ℝ (Fin p)}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 S) P) (β : EuclideanSpace ℝ (Fin p)) :
    HasLaw (fun ω ↦ ⟪X ω, β⟫_ℝ)
      (gaussianReal 0
        ⟨⟪β, S.toEuclideanLin β⟫_ℝ,
          (Matrix.isPositive_toEuclideanLin_iff.mpr hS).inner_nonneg_right β⟩) P := by
  have hnonneg : 0 ≤ ⟪β, S.toEuclideanLin β⟫_ℝ :=
    (Matrix.isPositive_toEuclideanLin_iff.mpr hS).inner_nonneg_right β
  have hcomm : (fun ω ↦ ⟪X ω, β⟫_ℝ) = (fun x : EuclideanSpace ℝ (Fin p) ↦ ⟪β, x⟫_ℝ) ∘ X := by
    ext ω
    exact real_inner_comm β (X ω)
  have hmap : (multivariateGaussian 0 S).map (fun x : EuclideanSpace ℝ (Fin p) ↦ ⟪β, x⟫_ℝ) =
      gaussianReal 0 ⟨⟪β, S.toEuclideanLin β⟫_ℝ, hnonneg⟩ := by
    rw [TauCeti.Probability.map_inner_multivariateGaussian 0 β hS, inner_zero_right]
    congr 1
    ext
    exact Real.coe_toNNReal _ hnonneg
  rw [hcomm]
  exact (HasLaw.mk (by fun_prop) hmap).comp hX

/-- Every natural power `|⟪X ω, β⟫_ℝ| ^ m` of a linear projection of a multivariate Gaussian
vector is integrable. -/
theorem integrable_abs_inner_pow_of_hasLaw_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℕ} {X : Ω → EuclideanSpace ℝ (Fin p)}
    {μ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    (hX : HasLaw X (multivariateGaussian μ S) P) (β : EuclideanSpace ℝ (Fin p)) (m : ℕ) :
    Integrable (fun ω ↦ |⟪X ω, β⟫_ℝ| ^ m) P := by
  have hdom : Integrable (fun ω ↦ ‖β‖ ^ m * ‖X ω‖ ^ m) P :=
    (integrable_norm_pow_of_hasLaw_multivariateGaussian hX m).const_mul _
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
  · exact ((continuous_abs.comp (continuous_inner.comp (continuous_id.prodMk continuous_const))).pow
      m).comp_aestronglyMeasurable hX.aemeasurable.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) m), ← mul_pow, mul_comm ‖β‖ ‖X ω‖]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (X ω) β) m

/-- For `p ≥ 1` and a centered multivariate Gaussian `X ~ N(0, S)` with
`vᵀ S v ≤ (C_X / p) ‖v‖²`, the `(2k)`-th absolute moment of the projection `⟪X, β⟫`
satisfies `∫ ω, |⟪X ω, β⟫_ℝ| ^ (2 * k) ∂P ≤ ((2 * k - 1 : ℕ)‼ : ℝ) * (C_X / p * ‖β‖ ^ 2) ^ k`.
-/
theorem integral_inner_pow_two_mul_le_of_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℕ} (hp : 1 ≤ p) {X : Ω → EuclideanSpace ℝ (Fin p)}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) {C_X : ℝ} (hC : 0 ≤ C_X)
    (hS_le : ∀ v : EuclideanSpace ℝ (Fin p), ⟪v, S.toEuclideanLin v⟫_ℝ ≤ (C_X / p) * ‖v‖ ^ 2)
    (hX : HasLaw X (multivariateGaussian 0 S) P) (β : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    ∫ ω, |⟪X ω, β⟫_ℝ| ^ (2 * k) ∂P ≤
      ((2 * k - 1 : ℕ)‼ : ℝ) * (C_X / p * ‖β‖ ^ 2) ^ k := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hnonneg : 0 ≤ ⟪β, S.toEuclideanLin β⟫_ℝ :=
    (Matrix.isPositive_toEuclideanLin_iff.mpr hS).inner_nonneg_right β
  let v : ℝ≥0 := ⟨⟪β, S.toEuclideanLin β⟫_ℝ, hnonneg⟩
  have hlaw := hasLaw_inner_of_hasLaw_multivariateGaussian hS hX β
  have heq : ∫ ω, |⟪X ω, β⟫_ℝ| ^ (2 * k) ∂P = ∫ x : ℝ, (x - 0) ^ (2 * k) ∂(gaussianReal 0 v) := by
    have hpow : (fun ω ↦ |⟪X ω, β⟫_ℝ| ^ (2 * k)) =
        (fun x : ℝ ↦ (x - 0) ^ (2 * k)) ∘ fun ω ↦ ⟪X ω, β⟫_ℝ := by
      ext ω
      simp [pow_mul, sq_abs]
    rw [hpow]
    exact hlaw.integral_comp (by fun_prop)
  rw [heq, TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v k]
  have hv_le : (v : ℝ) ≤ (C_X / p) * ‖β‖ ^ 2 := hS_le β
  have hbound_nn : 0 ≤ (C_X / p * ‖β‖ ^ 2) ^ k :=
    pow_nonneg (mul_nonneg (div_nonneg hC hp_pos.le) (sq_nonneg _)) k
  rw [mul_comm ((2 * k - 1 : ℕ)‼ : ℝ)]
  exact mul_le_mul (pow_le_pow_left₀ hnonneg hv_le k) le_rfl (Nat.cast_nonneg _) hbound_nn

end Papers.arxiv_2402_08543
