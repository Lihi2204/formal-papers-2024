module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Hindov, Shahaf Nitzan, Jan-Fredrik
   Olsen, Eskil Rydhe, "A sharp higher order Sobolev embedding", arXiv:2411.10201v1,
   https://arxiv.org/abs/2411.10201v1, DOI: https://doi.org/10.1112/mtk.70012. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10201.LandauNorms
public import Papers.arxiv_2411_10201.ReproducingInequality

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Extremal Characterization, Best Constants, and the Sharp Higher-Order Sobolev Embedding

This module completes the characterization of all equality cases in the sharp higher-order Sobolev
embedding $W^{k,2}_0(-1, 1) \hookrightarrow L^1(-1, 1)$ for every integer $k \ge 1$, evaluates the
exact supremum of the Sobolev norm ratio and the exact minimum of the associated $2k$-th order
boundary-value Rayleigh quotient, and packages the main theorem of Raul Hindov, Shahaf Nitzan,
Jan-Fredrik Olsen, and Eskil Rydhe, *A sharp higher order Sobolev embedding*
(`arXiv:2411.10201v1`), together with non-vacuity and strict-inequality witnesses. All
declarations are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_10201.exists_smul_landauKernelWkp0_of_eq`:
  rigidity of equality in the sharp embedding for $k \ge 1$, showing that every extremizer in
  $W^{k,2}_0(-1, 1)$ is a scalar multiple of `landauKernelWkp0 k`.
* `Papers.arxiv_2411_10201.sharp_sobolev_eq_iff_wkp0_succ`,
  `Papers.arxiv_2411_10201.sharp_sobolev_eq_iff`,
  `Papers.arxiv_2411_10201.sharp_sobolev_eq_iff_eqOn_Icc`:
  necessary and sufficient characterization of equality on `TauCeti.Wkp0` and on the classical
  function space `MemWkp0UnitInterval k 2`.
* `Papers.arxiv_2411_10201.sSup_sobolev_ratio_wkp0_succ`,
  `Papers.arxiv_2411_10201.sSup_sobolev_ratio`,
  `Papers.arxiv_2411_10201.sInf_rayleigh_quotient`:
  exact evaluation of the best embedding constant as a supremum over nonzero elements and of the
  minimal Rayleigh quotient $(1 / c_{k,2,1})^2$.
* `Papers.arxiv_2411_10201.sharp_higher_order_sobolev_embedding_wkp0`,
  `Papers.arxiv_2411_10201.sharp_higher_order_sobolev_embedding`,
  `Papers.arxiv_2411_10201.strict_sobolev_ineq_landauKernelExt_succ`:
  the full sharp higher-order Sobolev embedding theorem and explicit strict-inequality witness
  $L_{k+1} \in W^{k,2}_0(-1, 1)$.

## Source correspondence

* Section 1 (`main.tex` lines 91–97): Theorem 1 (`\label{theorem}`) and (`\label{sob_ineq}`).
* Section 1 (`main.tex` lines 120–124): Rayleigh quotient minimization identity.
* Section 2.3 (`main.tex` lines 397–402): full `iff` extremal characterization lemma for $k \ge 1$
  (see `Papers/arxiv-2411.10201/LandauNorms.lean` and `README.md#formalization-notes` for the
  $k = 0$ sign-step counterexample).
-/

public section

namespace Papers.arxiv_2411_10201

open Filter MeasureTheory Polynomial Set
open scoped ContDiff ENNReal Nat Topology

/-! ### 1. Equality Rigidity for $k \ge 1$ -/

private lemma abs_mul_abs_eq_of_mul_abs_eq {a b ε : ℝ} (hε : ε ^ 2 = 1)
    (h : a * |b| = ε * |a| * b) :
    |a| * |b| = ε * a * b := by
  rcases le_or_gt 0 b with hb | hb
  · rw [abs_of_nonneg hb] at h ⊢
    calc
      |a| * b = ε ^ 2 * |a| * b := by rw [hε, one_mul]
      _ = ε * (ε * |a| * b) := by ring
      _ = ε * (a * b) := by rw [← h]
      _ = ε * a * b := by ring
  · rw [abs_of_neg hb] at h ⊢
    calc
      |a| * -b = -(ε ^ 2 * |a| * b) := by rw [hε]; ring
      _ = -(ε * (ε * |a| * b)) := by ring
      _ = -(ε * (a * -b)) := by rw [← h]
      _ = ε * a * b := by ring

private lemma ae_abs_weakDerivFun_eq_mul_abs_monicLegendre {k : ℕ}
    {u : Wkp0UnitInterval 2 k}
    (hcs : (∫ y in (-1 : ℝ)..1, |weakDerivFun k u y| * |(monicLegendre k).eval y|) =
      Real.sqrt (∫ y in (-1 : ℝ)..1, (weakDerivFun k u y) ^ 2) *
        Real.sqrt (∫ y in (-1 : ℝ)..1, ((monicLegendre k).eval y) ^ 2)) :
    ∀ᵐ y ∂MeasureTheory.volume.restrict (Set.Ioo (-1 : ℝ) 1),
      |weakDerivFun k u y| =
        (Real.sqrt (∫ t in (-1 : ℝ)..1, (weakDerivFun k u t) ^ 2) /
          Real.sqrt (∫ t in (-1 : ℝ)..1, ((monicLegendre k).eval t) ^ 2)) *
          |(monicLegendre k).eval y| := by
  let W2 : ℝ := ∫ t in (-1 : ℝ)..1, (weakDerivFun k u t) ^ 2
  let P2 : ℝ := ∫ t in (-1 : ℝ)..1, ((monicLegendre k).eval t) ^ 2
  let α : ℝ := Real.sqrt W2 / Real.sqrt P2
  have hP2_pos : 0 < P2 := integral_monicLegendre_sq_pos k
  have hsqrtP2_ne : Real.sqrt P2 ≠ 0 := (Real.sqrt_pos.mpr hP2_pos).ne'
  have hW2_nn : 0 ≤ W2 :=
    intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) fun _ _ ↦ sq_nonneg _
  have hcontP : Continuous (fun y : ℝ ↦ (monicLegendre k).eval y) :=
    continuous_iff_continuousAt.mpr fun y ↦ ((monicLegendre k).hasDerivAt y).continuousAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-1 : ℝ) 1) hcontP.abs.continuousOn
  have hint_wp_vol :
      Integrable (fun y : ℝ ↦ |weakDerivFun k u y| * |(monicLegendre k).eval y|) volume := by
    refine ((integrable_weakDerivFun u).norm.const_mul (max M 0)).mono'
      ((integrable_weakDerivFun u).norm.aestronglyMeasurable.mul
        hcontP.abs.aestronglyMeasurable)
      (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Set.Ioo (-1 : ℝ) 1
    · rw [norm_mul, Real.norm_eq_abs |weakDerivFun k u y|, abs_abs,
        ← Real.norm_eq_abs (weakDerivFun k u y), mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((hM y (Set.Ioo_subset_Icc_self hy)).trans (le_max_left M 0)) (norm_nonneg _)
    · simp [weakDerivFun_eq_zero_of_notMem_Ioo (u := u) hy]
  have hint_w2 : IntervalIntegrable (fun y ↦ (weakDerivFun k u y) ^ 2) volume (-1) 1 :=
    (memLp_weakDerivFun u).integrable_sq.intervalIntegrable
  have hint_wp :
      IntervalIntegrable
        (fun y ↦ |weakDerivFun k u y| * |(monicLegendre k).eval y|) volume (-1) 1 :=
    hint_wp_vol.intervalIntegrable
  have hint_p2 : IntervalIntegrable (fun y ↦ ((monicLegendre k).eval y) ^ 2) volume (-1) 1 :=
    (hcontP.pow 2).intervalIntegrable (-1) 1
  let q : ℝ → ℝ := fun y ↦ (|weakDerivFun k u y| - α * |(monicLegendre k).eval y|) ^ 2
  have hq_exp : q = fun y ↦
      ((weakDerivFun k u y) ^ 2 -
        (2 * α) * (|weakDerivFun k u y| * |(monicLegendre k).eval y|)) +
        α ^ 2 * ((monicLegendre k).eval y) ^ 2 := by
    ext y
    dsimp [q]
    have hw : |weakDerivFun k u y| ^ 2 = (weakDerivFun k u y) ^ 2 := sq_abs _
    have hp : |(monicLegendre k).eval y| ^ 2 = ((monicLegendre k).eval y) ^ 2 := sq_abs _
    linear_combination hw + α ^ 2 * hp
  have hint_q_ii : IntervalIntegrable q volume (-1) 1 := by
    rw [hq_exp]
    exact (hint_w2.sub (hint_wp.const_mul (2 * α))).add (hint_p2.const_mul (α ^ 2))
  have hint_q : IntegrableOn q (Set.Ioo (-1 : ℝ) 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
      hint_q_ii).mono_set Set.Ioo_subset_Ioc_self
  have hq_int_zero : (∫ y in Set.Ioo (-1 : ℝ) 1, q y) = 0 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), hq_exp,
      intervalIntegral.integral_add (hint_w2.sub (hint_wp.const_mul (2 * α)))
        (hint_p2.const_mul (α ^ 2)),
      intervalIntegral.integral_sub hint_w2 (hint_wp.const_mul (2 * α)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcs]
    change (W2 - 2 * α * (Real.sqrt W2 * Real.sqrt P2)) + α ^ 2 * P2 = 0
    have h1 : α * (Real.sqrt W2 * Real.sqrt P2) = W2 := by
      dsimp [α]
      calc
        (Real.sqrt W2 / Real.sqrt P2) * (Real.sqrt W2 * Real.sqrt P2)
          = ((Real.sqrt W2 / Real.sqrt P2) * Real.sqrt P2) * Real.sqrt W2 := by ring
        _ = Real.sqrt W2 * Real.sqrt W2 := by rw [div_mul_cancel₀ _ hsqrtP2_ne]
        _ = W2 := Real.mul_self_sqrt hW2_nn
    have h2 : α ^ 2 * P2 = W2 := by
      dsimp [α]
      rw [div_pow, Real.sq_sqrt hW2_nn, Real.sq_sqrt hP2_pos.le,
        div_mul_cancel₀ _ hP2_pos.ne']
    linarith
  have hq_ae : q =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      hint_q).mp hq_int_zero
  filter_upwards [hq_ae] with y hy
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hy)

/-- Equality rigidity for all $k \ge 1$: if $u \in W^{k,2}_0(-1, 1)$ attains equality in the sharp
Sobolev inequality, then $u$ is a scalar multiple of `landauKernelWkp0 k`. -/
theorem exists_smul_landauKernelWkp0_of_eq {k : ℕ} (hk : 1 ≤ k)
    {u : Wkp0UnitInterval 2 k}
    (hEq : (∫ x in (-1 : ℝ)..1, |sobolevRep k u x|) =
      sharpSobolevConst k * Real.sqrt (∫ y in (-1 : ℝ)..1, (weakDerivFun k u y) ^ 2)) :
    ∃ c : ℝ, u = c • landauKernelWkp0 k := by
  let yNodes : Fin k → ℝ := legendreRoots k
  have hy : StrictMono yNodes := strictMono_legendreRoots k
  have hNodes : ∀ n, yNodes n ∈ Set.Icc (-1 : ℝ) 1 :=
    fun n ↦ Set.Ioo_subset_Icc_self (legendreRoots_mem_Ioo k n)
  let W2 : ℝ := ∫ y in (-1 : ℝ)..1, (weakDerivFun k u y) ^ 2
  let P2 : ℝ := ∫ y in (-1 : ℝ)..1, ((monicLegendre k).eval y) ^ 2
  have hprod_eval : ∀ y : ℝ, ∏ n : Fin k, (y - yNodes n) = (monicLegendre k).eval y :=
    fun y ↦ (eval_monicLegendre_eq_prod k y).symm
  have htri_le :
      (∫ x in (-1 : ℝ)..1, |sobolevRep k u x|) ≤
        ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, |BKernel yNodes x y| * |weakDerivFun k u y| :=
    integral_abs_sobolevRep_le_integral_integral_abs hk hy u
  have hfub :
      (∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, |BKernel yNodes x y| * |weakDerivFun k u y|) =
        (1 / (k.factorial : ℝ)) *
          ∫ y in (-1 : ℝ)..1, |weakDerivFun k u y| * |(monicLegendre k).eval y| := by
    rw [integral_integral_abs_BKernel_mul_weakDerivFun hk hy hNodes u]
    simp_rw [hprod_eval]
  have hcs_le :
      (∫ y in (-1 : ℝ)..1, |weakDerivFun k u y| * |(monicLegendre k).eval y|) ≤
        Real.sqrt W2 * Real.sqrt P2 := by
    have h := integral_abs_weakDerivFun_mul_abs_nodal_le hk yNodes u
    simp_rw [hprod_eval] at h
    exact h
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
  have hrhs_eq :
      (1 / (k.factorial : ℝ)) * (Real.sqrt W2 * Real.sqrt P2) =
        sharpSobolevConst k * Real.sqrt W2 := by
    change (1 / (k.factorial : ℝ)) *
        (Real.sqrt W2 * Real.sqrt (∫ y in (-1 : ℝ)..1, ((monicLegendre k).eval y) ^ 2)) =
      sharpSobolevConst k * Real.sqrt W2
    rw [sqrt_integral_monicLegendre_sq]
    field_simp [hfac_pos.ne']
  have hmul_le :
      (1 / (k.factorial : ℝ)) *
          (∫ y in (-1 : ℝ)..1, |weakDerivFun k u y| * |(monicLegendre k).eval y|) ≤
        (1 / (k.factorial : ℝ)) * (Real.sqrt W2 * Real.sqrt P2) :=
    mul_le_mul_of_nonneg_left hcs_le (by positivity)
  have hEq_tri :
      (∫ x in (-1 : ℝ)..1, |sobolevRep k u x|) =
        ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, |BKernel yNodes x y| * |weakDerivFun k u y| :=
    le_antisymm htri_le (by linarith)
  have hEq_cs :
      (∫ y in (-1 : ℝ)..1, |weakDerivFun k u y| * |(monicLegendre k).eval y|) =
        Real.sqrt W2 * Real.sqrt P2 := by
    have hmul_eq :
        (1 / (k.factorial : ℝ)) *
            (∫ y in (-1 : ℝ)..1, |weakDerivFun k u y| * |(monicLegendre k).eval y|) =
          (1 / (k.factorial : ℝ)) * (Real.sqrt W2 * Real.sqrt P2) :=
      le_antisymm hmul_le (by linarith)
    exact mul_left_cancel₀ (one_div_ne_zero hfac_pos.ne') hmul_eq
  have hP2_pos : 0 < P2 := integral_monicLegendre_sq_pos k
  have hW2_nn : 0 ≤ W2 :=
    intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) fun _ _ ↦ sq_nonneg _
  let α : ℝ := Real.sqrt W2 / Real.sqrt P2
  have hα_nn : 0 ≤ α := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hae_abs :
      ∀ᵐ y ∂volume, y ∈ Set.Ioo (-1 : ℝ) 1 →
        |weakDerivFun k u y| = α * |(monicLegendre k).eval y| :=
    (ae_restrict_iff' measurableSet_Ioo).mp (ae_abs_weakDerivFun_eq_mul_abs_monicLegendre hEq_cs)
  let cL : ℝ := ((2 * k).factorial : ℝ) / (k.factorial : ℝ)
  have hcL_pos : 0 < cL :=
    div_pos (Nat.cast_pos.mpr (2 * k).factorial_pos) hfac_pos
  let β : ℝ := α / cL
  have hβ_nn : 0 ≤ β := div_nonneg hα_nn hcL_pos.le
  have hae_lk :
      ∀ᵐ y ∂volume, y ∈ Set.Ioo (-1 : ℝ) 1 →
        weakDerivFun k (landauKernelWkp0 k) y =
          (-1 : ℝ) ^ k * cL * (monicLegendre k).eval y :=
    (ae_restrict_iff' measurableSet_Ioo).mp (weakDerivFun_landauKernelWkp0_ae_eq_monicLegendre k)
  have hne1 : ∀ᵐ y : ℝ ∂volume, y ≠ 1 :=
    compl_mem_ae_iff.mpr (Set.Countable.measure_zero (Set.countable_singleton 1) volume)
  have hsign_sq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hg2_eq : ∀ x : ℝ,
      (∫ y in (-1 : ℝ)..1, |BKernel yNodes x y| * |weakDerivFun k u y|) =
        β * sobolevRep k (landauKernelWkp0 k) x := fun x ↦ by
    have hae_int : ∀ᵐ y : ℝ ∂volume, y ∈ Set.uIoc (-1 : ℝ) 1 →
        |BKernel yNodes x y| * |weakDerivFun k u y| =
          β * (BKernel yNodes x y * weakDerivFun k (landauKernelWkp0 k) y) := by
      filter_upwards [hae_abs, hae_lk, hne1] with y hy_abs hy_lk hy_ne1 hy_uIoc
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy_uIoc
      have hy_Ioo : y ∈ Set.Ioo (-1 : ℝ) 1 :=
        ⟨hy_uIoc.1, lt_of_le_of_ne hy_uIoc.2 hy_ne1⟩
      have hy_Icc : y ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self hy_Ioo
      have halign : BKernel yNodes x y * |(monicLegendre k).eval y| =
          (-1 : ℝ) ^ k * |BKernel yNodes x y| * (monicLegendre k).eval y := by
        simpa only [hprod_eval] using BKernel_mul_abs_nodal hk hy hNodes hy_Icc
      have habs_prod : |BKernel yNodes x y| * |(monicLegendre k).eval y| =
          (-1 : ℝ) ^ k * BKernel yNodes x y * (monicLegendre k).eval y :=
        abs_mul_abs_eq_of_mul_abs_eq hsign_sq halign
      have hβcL : β * cL = α := div_mul_cancel₀ α hcL_pos.ne'
      rw [hy_abs hy_Ioo, hy_lk hy_Ioo]
      calc
        |BKernel yNodes x y| * (α * |(monicLegendre k).eval y|)
          = α * (|BKernel yNodes x y| * |(monicLegendre k).eval y|) := by ring
        _ = (β * cL) * ((-1 : ℝ) ^ k * BKernel yNodes x y * (monicLegendre k).eval y) := by
              rw [← hβcL, habs_prod]
        _ = β * (BKernel yNodes x y * ((-1 : ℝ) ^ k * cL * (monicLegendre k).eval y)) := by ring
    rw [intervalIntegral.integral_congr_ae hae_int, intervalIntegral.integral_const_mul,
      intervalIntegral_BKernel_mul_weakDerivFun hk hy (landauKernelWkp0 k) x]
  let f : ℝ → ℝ := sobolevRep k u
  let L : ℝ → ℝ := sobolevRep k (landauKernelWkp0 k)
  have hf_le : ∀ x : ℝ, |f x| ≤ β * L x := fun x ↦ by
    dsimp [f, L]
    rw [← hg2_eq x, ← intervalIntegral_BKernel_mul_weakDerivFun hk hy u x, ← Real.norm_eq_abs]
    simpa only [Real.norm_eq_abs, abs_mul] using
      intervalIntegral.norm_integral_le_integral_norm
        (f := fun y ↦ BKernel yNodes x y * weakDerivFun k u y) (by norm_num : (-1 : ℝ) ≤ 1)
  have hcont_f : Continuous f := continuous_sobolevRep hk u
  have hcont_L : Continuous L := continuous_sobolevRep hk (landauKernelWkp0 k)
  have hcont_diff : Continuous (fun x : ℝ ↦ β * L x - |f x|) :=
    (continuous_const.mul hcont_L).sub hcont_f.abs
  have hint_diff : IntegrableOn (fun x : ℝ ↦ β * L x - |f x|) (Set.Ioo (-1 : ℝ) 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
      (hcont_diff.intervalIntegrable (-1) 1)).mono_set Set.Ioo_subset_Ioc_self
  have hdiff_int_zero : (∫ x in Set.Ioo (-1 : ℝ) 1, (β * L x - |f x|)) = 0 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_sub ((hcont_L.const_mul β).intervalIntegrable (-1) 1)
        (hcont_f.abs.intervalIntegrable (-1) 1)]
    have hrhs_int :
        (∫ x in (-1 : ℝ)..1, β * L x) =
          ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, |BKernel yNodes x y| * |weakDerivFun k u y| :=
      intervalIntegral.integral_congr fun x _ ↦ (hg2_eq x).symm
    change (∫ x in (-1 : ℝ)..1, β * L x) - (∫ x in (-1 : ℝ)..1, |sobolevRep k u x|) = 0
    rw [hrhs_int, hEq_tri, sub_self]
  have hae_diff :
      (fun x : ℝ ↦ β * L x - |f x|) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      (.of_forall fun x ↦ sub_nonneg.mpr (hf_le x)) hint_diff).mp hdiff_int_zero
  have heqOn_abs : Set.EqOn (fun x : ℝ ↦ β * L x - |f x|) 0 (Set.Ioo (-1 : ℝ) 1) :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq hae_diff isOpen_Ioo
      hcont_diff.continuousOn continuousOn_const
  have habs_eq : ∀ x : ℝ, |f x| = β * L x := fun x ↦ by
    by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
    · exact (sub_eq_zero.mp (heqOn_abs hx)).symm
    · dsimp [f, L]
      rw [sobolevRep_eq_zero_of_notMem_Ioo hk hx, sobolevRep_eq_zero_of_notMem_Ioo hk hx,
        abs_zero, mul_zero]
  rcases eq_or_lt_of_le hβ_nn with hβ0 | hβ_pos
  · refine ⟨0, sobolevRep_injective hk ?_⟩
    ext x
    change f x = sobolevRep k ((0 : ℝ) • landauKernelWkp0 k) x
    rw [zero_smul, sobolevRep_zero hk, Pi.zero_apply]
    exact abs_eq_zero.mp (by rw [habs_eq x, ← hβ0, zero_mul])
  · have hL_pos : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < L x := fun x hx ↦ by
      dsimp [L]
      rw [sobolevRep_landauKernelWkp0 hk, landauKernelExt_apply,
        Set.indicator_of_mem (Set.Ioo_subset_Icc_self hx), landauKernel_apply]
      have h1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      exact pow_pos h1 k
    have hf_ne_zero : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, f x ≠ 0 := fun x hx h0 ↦ by
      have hpos : 0 < |f x| := by
        rw [habs_eq x]
        exact mul_pos hβ_pos (hL_pos x hx)
      rw [h0, abs_zero] at hpos
      exact lt_irrefl 0 hpos
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    by_cases hf0 : 0 ≤ f 0
    · refine ⟨β, sobolevRep_injective hk ?_⟩
      ext x
      change f x = sobolevRep k (β • landauKernelWkp0 k) x
      rw [sobolevRep_smul hk β (landauKernelWkp0 k), Pi.smul_apply, smul_eq_mul]
      by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
      · have hfx_nn : 0 ≤ f x := by
          by_contra hneg
          push Not at hneg
          have hf0_pos : 0 < f 0 := lt_of_le_of_ne hf0 (hf_ne_zero 0 h0_mem).symm
          have h0_uIcc : (0 : ℝ) ∈ Set.uIcc (f x) (f 0) :=
            ⟨min_le_of_left_le hneg.le, le_max_of_le_right hf0_pos.le⟩
          obtain ⟨z, hz_mem, hfz⟩ := intermediate_value_uIcc hcont_f.continuousOn h0_uIcc
          have hz_Ioo : z ∈ Set.Ioo (-1 : ℝ) 1 := by
            rcases Set.mem_uIcc.mp hz_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨lt_of_lt_of_le hx.1 h1, lt_of_le_of_lt h2 h0_mem.2⟩
            · exact ⟨lt_of_lt_of_le h0_mem.1 h1, lt_of_le_of_lt h2 hx.2⟩
          exact hf_ne_zero z hz_Ioo hfz
        rw [← abs_of_nonneg hfx_nn, habs_eq x]
      · dsimp [f]
        rw [sobolevRep_eq_zero_of_notMem_Ioo hk hx, sobolevRep_eq_zero_of_notMem_Ioo hk hx,
          mul_zero]
    · push Not at hf0
      refine ⟨-β, sobolevRep_injective hk ?_⟩
      ext x
      change f x = sobolevRep k ((-β) • landauKernelWkp0 k) x
      rw [sobolevRep_smul hk (-β) (landauKernelWkp0 k), Pi.smul_apply, smul_eq_mul]
      by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
      · have hfx_np : f x ≤ 0 := by
          by_contra hpos
          push Not at hpos
          have h0_uIcc : (0 : ℝ) ∈ Set.uIcc (f 0) (f x) :=
            ⟨min_le_of_left_le hf0.le, le_max_of_le_right hpos.le⟩
          obtain ⟨z, hz_mem, hfz⟩ := intermediate_value_uIcc hcont_f.continuousOn h0_uIcc
          have hz_Ioo : z ∈ Set.Ioo (-1 : ℝ) 1 := by
            rcases Set.mem_uIcc.mp hz_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨lt_of_lt_of_le h0_mem.1 h1, lt_of_le_of_lt h2 hx.2⟩
            · exact ⟨lt_of_lt_of_le hx.1 h1, lt_of_le_of_lt h2 h0_mem.2⟩
          exact hf_ne_zero z hz_Ioo hfz
        have habs : |f x| = -f x := abs_of_nonpos hfx_np
        have heq := habs_eq x
        rw [habs] at heq
        change f x = (-β) * L x
        linarith
      · dsimp [f]
        rw [sobolevRep_eq_zero_of_notMem_Ioo hk hx, sobolevRep_eq_zero_of_notMem_Ioo hk hx,
          mul_zero]

/-! ### 2. Full `iff` Extremal Characterizations -/

/-- Necessary and sufficient characterization of equality in the sharp Sobolev embedding on the
canonical zero-boundary Sobolev space $W^{m+1,2}_0(-1, 1)$. -/
theorem sharp_sobolev_eq_iff_wkp0_succ (m : ℕ) (u : Wkp0UnitInterval 2 (m + 1)) :
    (∫ x in Set.Ioo (-1 : ℝ) 1,
        |TauCeti.Wkp.value (m + 1)
          (u : TauCeti.Wkp MeasureTheory.volume unitIntervalIoo 2 (m + 1)) x|) =
      sharpSobolevConst (m + 1) *
        ‖TauCeti.Wkp.iteratedGradient m
          (u : TauCeti.Wkp MeasureTheory.volume unitIntervalIoo 2 (m + 1))‖ ↔
      ∃ c : ℝ, u = c • landauKernelWkp0 (m + 1) := by
  constructor
  · intro hEq
    have hae : (fun x : ℝ ↦
        |TauCeti.Wkp.value (m + 1)
          (u : TauCeti.Wkp MeasureTheory.volume unitIntervalIoo 2 (m + 1)) x|) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo (-1 : ℝ) 1)]
        fun x ↦ |sobolevRep (m + 1) u x| :=
      (value_ae_eq_sobolevRep (by omega : 1 ≤ m + 1) u).mono fun _ hx ↦ congrArg abs hx
    rw [MeasureTheory.integral_congr_ae hae, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← sqrt_integral_weakDerivFun_succ_sq m u] at hEq
    exact exists_smul_landauKernelWkp0_of_eq (by omega : 1 ≤ m + 1) hEq
  · rintro ⟨c, rfl⟩
    exact integral_abs_smul_landauKernelWkp0_succ_eq m c

/-- Necessary and sufficient characterization of equality in the sharp Sobolev embedding for
functions $f : \mathbb{R} \to \mathbb{R}$ satisfying `MemWkp0UnitInterval k 2 f` ($k \ge 1$). -/
theorem sharp_sobolev_eq_iff {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ}
    (hf : MemWkp0UnitInterval k 2 f) :
    (∫ x in (-1 : ℝ)..1, |f x|) =
      (1 / (((2 * k - 1)‼ : ℝ) * Real.sqrt ((k : ℝ) + 1 / 2))) *
        (∫ x in (-1 : ℝ)..1, |iteratedDeriv k f x| ^ 2) ^ (1 / 2 : ℝ) ↔
      ∃ c : ℝ, f = fun x ↦ c * landauKernelExt k x := by
  constructor
  · intro hEq
    obtain ⟨u, rfl⟩ :=
      (memWkp0UnitInterval_iff_exists_wkp0 hk (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) f).mp hf
    have hae : ∀ᵐ y : ℝ ∂volume, y ∈ Set.uIoc (-1 : ℝ) 1 →
        |iteratedDeriv k (sobolevRep k u) y| ^ 2 = (weakDerivFun k u y) ^ 2 := by
      filter_upwards [iteratedDeriv_top_sobolevRep_ae_eq hk u] with y hy _
      rw [sq_abs, hy]
    rw [intervalIntegral.integral_congr_ae hae, ← Real.sqrt_eq_rpow,
      ← sharpSobolevConst_apply] at hEq
    obtain ⟨c, rfl⟩ := exists_smul_landauKernelWkp0_of_eq hk hEq
    refine ⟨c, ?_⟩
    ext x
    rw [sobolevRep_smul hk c (landauKernelWkp0 k), sobolevRep_landauKernelWkp0 hk,
      Pi.smul_apply, smul_eq_mul]
  · rintro ⟨c, rfl⟩
    rw [← sharpSobolevConst_apply]
    exact integral_abs_smul_landauKernelExt_eq k c

/-- Necessary and sufficient characterization of equality in the sharp Sobolev embedding on
`[-1, 1]` in terms of the Landau kernel polynomial $L_k(x) = (1 - x^2)^k$ ($k \ge 1$). -/
theorem sharp_sobolev_eq_iff_eqOn_Icc {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ}
    (hf : MemWkp0UnitInterval k 2 f) :
    (∫ x in (-1 : ℝ)..1, |f x|) =
      (1 / (((2 * k - 1)‼ : ℝ) * Real.sqrt ((k : ℝ) + 1 / 2))) *
        (∫ x in (-1 : ℝ)..1, |iteratedDeriv k f x| ^ 2) ^ (1 / 2 : ℝ) ↔
      ∃ c : ℝ, ∀ x ∈ Set.Icc (-1 : ℝ) 1, f x = c * landauKernel k x := by
  rw [sharp_sobolev_eq_iff hk hf]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c, fun x hx ↦ ?_⟩
    dsimp only
    rw [landauKernelExt_apply, Set.indicator_of_mem hx]
  · rintro ⟨c, hc⟩
    have hts : tsupport f ⊆ Set.Icc (-1 : ℝ) 1 := (memWkp0UnitInterval_iff k 2 f).mp hf |>.1
    refine ⟨c, ?_⟩
    ext x
    by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
    · rw [hc x hx, landauKernelExt_apply, Set.indicator_of_mem hx]
    · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hts hm),
        landauKernelExt_apply, Set.indicator_of_notMem hx, mul_zero]

/-! ### 3. Best Constant Supremum and Rayleigh Quotient Minimum -/

/-- The supremum of the Sobolev embedding ratio $\|u\|_{L^1(-1, 1)} / \|u^{(m+1)}\|_{L^2(-1, 1)}$
over all nonzero $u \in W^{m+1,2}_0(-1, 1)$ equals `sharpSobolevConst (m + 1)`. -/
theorem sSup_sobolev_ratio_wkp0_succ (m : ℕ) :
    sSup ((fun u : Wkp0UnitInterval 2 (m + 1) ↦
      (∫ x in Set.Ioo (-1 : ℝ) 1,
          |TauCeti.Wkp.value (m + 1)
            (u : TauCeti.Wkp MeasureTheory.volume unitIntervalIoo 2 (m + 1)) x|) /
        ‖TauCeti.Wkp.iteratedGradient m
          (u : TauCeti.Wkp MeasureTheory.volume unitIntervalIoo 2 (m + 1))‖) '' {u | u ≠ 0}) =
      sharpSobolevConst (m + 1) := by
  refine IsGreatest.csSup_eq ⟨⟨landauKernelWkp0 (m + 1), landauKernelWkp0_ne_zero (m + 1),
    landauKernelWkp0_succ_norm_ratio m⟩, ?_⟩
  rintro _ ⟨u, -, rfl⟩
  dsimp only
  rcases eq_or_lt_of_le (norm_nonneg (TauCeti.Wkp.iteratedGradient m
      (u : TauCeti.Wkp MeasureTheory.volume unitIntervalIoo 2 (m + 1)))) with h0 | hpos
  · rw [← h0, div_zero]
    exact (sharpSobolevConst_pos (m + 1)).le
  · exact (div_le_iff₀ hpos).mpr (sharp_sobolev_ineq_wkp0_succ m u)

/-- The supremum of $\|f\|_{L^1(-1, 1)} / \|f^{(k)}\|_{L^2(-1, 1)}$ over all nonzero functions in
`MemWkp0UnitInterval k 2` ($k \ge 1$) equals $\frac{1}{(2k - 1)!! \sqrt{k + 1/2}}$. -/
theorem sSup_sobolev_ratio {k : ℕ} (hk : 1 ≤ k) :
    sSup ((fun f : ℝ → ℝ ↦
      (∫ x in (-1 : ℝ)..1, |f x|) /
        ((∫ x in (-1 : ℝ)..1, |iteratedDeriv k f x| ^ 2) ^ (1 / 2 : ℝ))) ''
        {f | MemWkp0UnitInterval k 2 f ∧ f ≠ 0}) =
      1 / (((2 * k - 1)‼ : ℝ) * Real.sqrt ((k : ℝ) + 1 / 2)) := by
  rw [← sharpSobolevConst_apply]
  refine IsGreatest.csSup_eq ⟨⟨landauKernelExt k,
    ⟨memWkp0UnitInterval_landauKernelExt k 2, landauKernelExt_ne_zero k⟩,
    landauKernelExt_norm_ratio k⟩, ?_⟩
  rintro _ ⟨f, ⟨hf, -⟩, rfl⟩
  let D : ℝ := (∫ x in (-1 : ℝ)..1, |iteratedDeriv k f x| ^ 2) ^ (1 / 2 : ℝ)
  have hD_nn : 0 ≤ D := Real.rpow_nonneg
    (intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) fun _ _ ↦ sq_nonneg _) _
  rcases eq_or_lt_of_le hD_nn with h0 | hpos
  · change _ / D ≤ _
    rw [← h0, div_zero]
    exact (sharpSobolevConst_pos k).le
  · rw [sharpSobolevConst_apply]
    exact (div_le_iff₀ hpos).mpr (sharp_sobolev_ineq hk hf)

private lemma integral_abs_pos_of_memWkp0UnitInterval_ne_zero {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ}
    (hf : MemWkp0UnitInterval k 2 f) (hne : f ≠ 0) :
    0 < ∫ x in (-1 : ℝ)..1, |f x| := by
  have hnn : 0 ≤ ∫ x in (-1 : ℝ)..1, |f x| :=
    intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) fun _ _ ↦ abs_nonneg _
  refine lt_of_le_of_ne hnn fun h0 ↦ hne ?_
  obtain ⟨htsupp, hreg, -⟩ := (memWkp0UnitInterval_iff k 2 f).mp hf
  have hcont : Continuous f := (hreg hk).1.continuous
  have hint : IntegrableOn (fun x ↦ |f x|) (Set.Ioo (-1 : ℝ) 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
      (hcont.abs.intervalIntegrable (-1) 1)).mono_set Set.Ioo_subset_Ioc_self
  have hint0 : (∫ x in Set.Ioo (-1 : ℝ) 1, |f x|) = 0 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact h0.symm
  have hae0 : (fun x ↦ |f x|) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ abs_nonneg _)
      hint).mp hint0
  have heq_Icc : Set.EqOn (fun x ↦ |f x|) 0 (Set.Icc (-1 : ℝ) 1) := by
    rw [← closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    exact (MeasureTheory.Measure.eqOn_open_of_ae_eq hae0 isOpen_Ioo
      hcont.abs.continuousOn continuousOn_const).closure hcont.abs continuous_const
  ext x
  by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
  · exact abs_eq_zero.mp (heq_Icc hx)
  · exact image_eq_zero_of_notMem_tsupport fun hm ↦ hx (htsupp hm)

/-- The infimum of the Rayleigh quotient $\|f^{(k)}\|_{L^2(-1, 1)}^2 / \|f\|_{L^1(-1, 1)}^2$ over
all nonzero functions in `MemWkp0UnitInterval k 2` ($k \ge 1$) equals $(1 / c_{k,2,1})^2$. -/
theorem sInf_rayleigh_quotient {k : ℕ} (hk : 1 ≤ k) :
    sInf ((fun f : ℝ → ℝ ↦
      (∫ x in (-1 : ℝ)..1, |iteratedDeriv k f x| ^ 2) /
        (∫ x in (-1 : ℝ)..1, |f x|) ^ 2) ''
        {f | MemWkp0UnitInterval k 2 f ∧ f ≠ 0}) =
      (1 / sharpSobolevConst k) ^ 2 := by
  have hc_pos : 0 < sharpSobolevConst k := sharpSobolevConst_pos k
  have hat_lk :
      (∫ x in (-1 : ℝ)..1, |iteratedDeriv k (landauKernelExt k) x| ^ 2) /
        (∫ x in (-1 : ℝ)..1, |landauKernelExt k x|) ^ 2 =
        (1 / sharpSobolevConst k) ^ 2 := by
    let A := ∫ x in (-1 : ℝ)..1, |landauKernelExt k x|
    let B := ∫ x in (-1 : ℝ)..1, |iteratedDeriv k (landauKernelExt k) x| ^ 2
    have hA_pos : 0 < A := integral_abs_pos_of_memWkp0UnitInterval_ne_zero hk
      (memWkp0UnitInterval_landauKernelExt k 2) (landauKernelExt_ne_zero k)
    have hB_pos : 0 < B := by
      dsimp [B]
      rw [integral_iteratedDeriv_landauKernelExt_sq]
      have hfac : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
      positivity
    have hrat := landauKernelExt_norm_ratio k
    change A / B ^ (1 / 2 : ℝ) = sharpSobolevConst k at hrat
    rw [← Real.sqrt_eq_rpow] at hrat
    have hA_eq : A = sharpSobolevConst k * Real.sqrt B :=
      (div_eq_iff (Real.sqrt_pos.mpr hB_pos).ne').mp hrat
    have hAsq : A ^ 2 = (sharpSobolevConst k) ^ 2 * B := by
      rw [hA_eq, mul_pow, Real.sq_sqrt hB_pos.le]
    change B / A ^ 2 = (1 / sharpSobolevConst k) ^ 2
    rw [hAsq, div_pow, one_pow]
    field_simp [hc_pos.ne']
  refine IsLeast.csInf_eq ⟨⟨landauKernelExt k,
    ⟨memWkp0UnitInterval_landauKernelExt k 2, landauKernelExt_ne_zero k⟩, hat_lk⟩, ?_⟩
  rintro _ ⟨f, ⟨hf, hne⟩, rfl⟩
  let A : ℝ := ∫ x in (-1 : ℝ)..1, |f x|
  let B : ℝ := ∫ x in (-1 : ℝ)..1, |iteratedDeriv k f x| ^ 2
  have hA_pos : 0 < A := integral_abs_pos_of_memWkp0UnitInterval_ne_zero hk hf hne
  have hB_nn : 0 ≤ B :=
    intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) fun _ _ ↦ sq_nonneg _
  have hineq : A ≤ sharpSobolevConst k * Real.sqrt B := by
    have h := sharp_sobolev_ineq hk hf
    rwa [← sharpSobolevConst_apply, ← Real.sqrt_eq_rpow] at h
  have hsq : A ^ 2 ≤ (sharpSobolevConst k) ^ 2 * B := by
    calc
      A ^ 2 ≤ (sharpSobolevConst k * Real.sqrt B) ^ 2 :=
        pow_le_pow_left₀ hA_pos.le hineq 2
      _ = (sharpSobolevConst k) ^ 2 * B := by rw [mul_pow, Real.sq_sqrt hB_nn]
  change (1 / sharpSobolevConst k) ^ 2 ≤ B / A ^ 2
  rw [div_pow, one_pow, div_le_div_iff₀ (sq_pos_of_pos hc_pos) (sq_pos_of_pos hA_pos)]
  linarith

/-! ### 4. Headline Sharp Higher-Order Sobolev Embedding and Strictness Witness -/

/-- Canonical `TauCeti.Wkp0` formulation of the sharp higher-order Sobolev embedding theorem on
$W^{m+1,2}_0(-1, 1)$, combining the sharp $L^1(-1, 1)$ bound with the complete characterization of
extremal functions as scalar multiples of `landauKernelWkp0 (m + 1)`. -/
theorem sharp_higher_order_sobolev_embedding_wkp0 (m : ℕ) :
    (∀ u : Wkp0UnitInterval 2 (m + 1),
      (∫ x in Set.Ioo (-1 : ℝ) 1,
          |TauCeti.Wkp.value (m + 1)
            (u : TauCeti.Wkp MeasureTheory.volume unitIntervalIoo 2 (m + 1)) x|) ≤
        (1 / (((2 * (m + 1) - 1)‼ : ℝ) * Real.sqrt (((m + 1 : ℕ) : ℝ) + 1 / 2))) *
          ‖TauCeti.Wkp.iteratedGradient m
            (u : TauCeti.Wkp MeasureTheory.volume unitIntervalIoo 2 (m + 1))‖) ∧
    (∀ u : Wkp0UnitInterval 2 (m + 1),
      (∫ x in Set.Ioo (-1 : ℝ) 1,
          |TauCeti.Wkp.value (m + 1)
            (u : TauCeti.Wkp MeasureTheory.volume unitIntervalIoo 2 (m + 1)) x|) =
        (1 / (((2 * (m + 1) - 1)‼ : ℝ) * Real.sqrt (((m + 1 : ℕ) : ℝ) + 1 / 2))) *
          ‖TauCeti.Wkp.iteratedGradient m
            (u : TauCeti.Wkp MeasureTheory.volume unitIntervalIoo 2 (m + 1))‖ ↔
        ∃ c : ℝ, u = c • landauKernelWkp0 (m + 1)) :=
  ⟨fun u ↦ sharpSobolevConst_apply (m + 1) ▸ sharp_sobolev_ineq_wkp0_succ m u,
    fun u ↦ sharpSobolevConst_apply (m + 1) ▸ sharp_sobolev_eq_iff_wkp0_succ m u⟩

/-- Function-space formulation of the sharp higher-order Sobolev embedding theorem for all
integers $k \ge 1$ and $f \in W^{k,2}_0(-1, 1)$, combining the sharp inequality with the
characterization of extremal functions as constant multiples of the Landau kernel
$(1 - x^2)^k$. -/
theorem sharp_higher_order_sobolev_embedding {k : ℕ} (hk : 1 ≤ k) :
    (∀ f : ℝ → ℝ, MemWkp0UnitInterval k 2 f →
      (∫ x in (-1 : ℝ)..1, |f x|) ≤
        (1 / (((2 * k - 1)‼ : ℝ) * Real.sqrt ((k : ℝ) + 1 / 2))) *
          (∫ x in (-1 : ℝ)..1, |iteratedDeriv k f x| ^ 2) ^ (1 / 2 : ℝ)) ∧
    (∀ f : ℝ → ℝ, MemWkp0UnitInterval k 2 f →
      ((∫ x in (-1 : ℝ)..1, |f x|) =
        (1 / (((2 * k - 1)‼ : ℝ) * Real.sqrt ((k : ℝ) + 1 / 2))) *
          (∫ x in (-1 : ℝ)..1, |iteratedDeriv k f x| ^ 2) ^ (1 / 2 : ℝ) ↔
        ∃ c : ℝ, f = fun x ↦ c * landauKernelExt k x)) :=
  ⟨fun _ hf ↦ sharp_sobolev_ineq hk hf, fun _ hf ↦ sharp_sobolev_eq_iff hk hf⟩

private lemma tsupport_iteratedDeriv_subset_local :
    ∀ (m : ℕ) (g : ℝ → ℝ), tsupport (iteratedDeriv m g) ⊆ tsupport g
  | 0, _ => by simp
  | m + 1, g => by
      rw [iteratedDeriv_succ]
      exact tsupport_deriv_subset.trans (tsupport_iteratedDeriv_subset_local m g)

/-- Non-vacuity and strict-inequality witness: for every $k \ge 1$, the next-order Landau kernel
`landauKernelExt (k + 1)` belongs to `MemWkp0UnitInterval k 2`, has strictly positive $L^1(-1, 1)$
norm, and satisfies the order-$k$ Sobolev embedding inequality strictly. -/
theorem strict_sobolev_ineq_landauKernelExt_succ {k : ℕ} (hk : 1 ≤ k) :
    MemWkp0UnitInterval k 2 (landauKernelExt (k + 1)) ∧
    (0 : ℝ) < (∫ x in (-1 : ℝ)..1, |landauKernelExt (k + 1) x|) ∧
    (∫ x in (-1 : ℝ)..1, |landauKernelExt (k + 1) x|) <
      (1 / (((2 * k - 1)‼ : ℝ) * Real.sqrt ((k : ℝ) + 1 / 2))) *
        (∫ x in (-1 : ℝ)..1,
          |iteratedDeriv k (landauKernelExt (k + 1)) x| ^ 2) ^ (1 / 2 : ℝ) := by
  have hk1 : 1 ≤ k + 1 := by omega
  let v : Wkp0UnitInterval 2 (k + 1) := landauKernelWkp0 (k + 1)
  have hrep : sobolevRep (k + 1) v = landauKernelExt (k + 1) :=
    sobolevRep_landauKernelWkp0 hk1
  have hmem : MemWkp0UnitInterval k 2 (landauKernelExt (k + 1)) := by
    rw [← hrep, memWkp0UnitInterval_iff]
    have hts : tsupport (sobolevRep (k + 1) v) ⊆ Set.Icc (-1 : ℝ) 1 :=
      tsupport_sobolevRep_subset hk1 v
    have hcd : ContDiff ℝ (k : ℕ∞) (sobolevRep (k + 1) v) := by
      simpa using contDiff_sobolevRep hk1 v
    have hcont_k : Continuous (iteratedDeriv k (sobolevRep (k + 1) v)) :=
      hcd.continuous_iteratedDeriv k le_rfl
    have hts_k : tsupport (iteratedDeriv k (sobolevRep (k + 1) v)) ⊆ Set.Icc (-1 : ℝ) 1 :=
      (tsupport_iteratedDeriv_subset_local k _).trans hts
    refine ⟨hts, fun _ ↦ ⟨hcd.of_le (by exact_mod_cast Nat.sub_le k 1),
      absolutelyContinuousOnInterval_iteratedDeriv_sobolevRep (by omega : k - 1 < k + 1) v⟩,
      hcont_k.memLp_of_hasCompactSupport
        (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hts_k)⟩
  have hpos : (0 : ℝ) < ∫ x in (-1 : ℝ)..1, |landauKernelExt (k + 1) x| :=
    integral_abs_pos_of_memWkp0UnitInterval_ne_zero hk hmem (landauKernelExt_ne_zero (k + 1))
  refine ⟨hmem, hpos, lt_of_le_of_ne (sharp_sobolev_ineq hk hmem) fun hEq ↦ ?_⟩
  obtain ⟨c, hc⟩ := (sharp_sobolev_eq_iff hk hmem).mp hEq
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hc0 := congrFun hc 0
  rw [landauKernelExt_apply, landauKernelExt_apply, Set.indicator_of_mem h0_mem,
    Set.indicator_of_mem h0_mem, landauKernel_apply, landauKernel_apply] at hc0
  have hc_eq : c = 1 := by norm_num at hc0; linarith
  have hch := congrFun hc (1 / 2 : ℝ)
  rw [hc_eq, one_mul, landauKernelExt_apply, landauKernelExt_apply,
    Set.indicator_of_mem hhalf_mem, Set.indicator_of_mem hhalf_mem,
    landauKernel_apply, landauKernel_apply] at hch
  have h34 : (1 : ℝ) - (1 / 2) ^ 2 = 3 / 4 := by norm_num
  rw [h34, pow_succ] at hch
  have hpow_pos : (0 : ℝ) < (3 / 4) ^ k := by positivity
  nlinarith

end Papers.arxiv_2411_10201
