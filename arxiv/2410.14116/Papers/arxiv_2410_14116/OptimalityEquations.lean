module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Zhou, Yanglei Song, Serdar Yüksel,
   "Robustness to Model Approximation, Model Learning From Data, and Sample Complexity in
   Wasserstein Regular MDPs", arXiv:2410.14116 (v6), https://arxiv.org/abs/2410.14116v6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.Polish
public import Papers.arxiv_2410_14116.Defs

import PaperLib.MeasureTheory.Constructions.BergeMaximum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Optimality Equations for Discounted and Average-Cost MDPs

Verification and comparison theorems, measurable argmin selection, discounted-cost and
average-cost Bellman operators, DCOE, minorized ACOE, stationary Bellman consistency, and
structural properties of the minorized relative value function (`arXiv:2410.14116v6`, Section 2.1
and Appendix A.1).

## Main declarations

- Discounted policy Bellman operator & verification: `policyBellmanOp`,
  `supNorm_policyBellmanOp_sub_le`, `le_discountedValue_of_bellman_le`,
  `le_discountedValue_stationary_of_bellman_le`, `discountedValue_stationary_le_of_bellman_ge`,
  `discountedValue_stationary_unique`, `optDiscountedValue_eq_of_bellman_eq`.
- Average-cost comparison & verification: `averageValue_le_of_bellman_ineq`,
  `le_averageValue_stationary_of_bellman_le`, `averageValue_stationary_eq_of_bellman_eq`,
  `le_averageValue_of_bellman_le`, `optAverageValue_eq_of_acoe`.
- Measurable argmin selection: `continuous_iInf_of_compactSpace`,
  `exists_measurable_argmin_of_compactSpace`, `measurable_iInf_of_fintype`,
  `exists_measurable_argmin_of_fintype`.
- Discounted Bellman operator & DCOE: `bellmanOp`, `bellmanOpBdd`, `contractingWith_bellmanOpBdd`,
  `optDiscountedValueBdd`, `dcoe_basicRegularity`, `dcoe_boundedMeasurable_fintype`.
- Minorized Bellman operators, ACOE & stationary consistency: `minorBellmanOp`,
  `policyMinorBellmanOp`, `minorRelValue`, `policyMinorRelValue`, `minorBellmanOpBdd`,
  `contractingWith_minorBellmanOpBdd`, `minorRelValueBdd`, `minoracoe_basicRegularity`,
  `minoracoe_boundedMeasurable_fintype`, `averageValue_bellman_consistency`.
- Structural properties of `h*_{c, T, ε}`: `acoe_sub_const_of_minorization`,
  `minorRelValue_sub_const`, `minorRelValue_sub_const_fintype`,
  `lipschitzWith_minorRelValue_iff`, `lipschitzWith_minorRelValue_iff_fintype`,
  `supNorm_minorRelValue_le`, `supNorm_minorRelValue_le_fintype`.

## Source correspondence

Corresponds to `ZSYModelApproximation.tex` (`arXiv:2410.14116v6`):
Section 2.1 (`\label{subsec:OE}`, Remark 2.1) and Appendix A.1.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2410_14116

section Helpers
private lemma integrable_of_bdd_meas {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (hbdd : ∃ M : ℝ, ∀ ω, |f ω| ≤ M) :
    Integrable f μ :=
  let ⟨M, hM⟩ := hbdd
  .of_bound hf.aestronglyMeasurable M (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hM ω)
private lemma abs_integral_prob_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ ω, |f ω| ≤ M) : |∫ ω, f ω ∂μ|
    ≤ M := by
  by_cases hi : Integrable f μ
  · exact abs_integral_le_integral_abs.trans
      ((integral_mono hi.abs (integrable_const M) hf).trans (by simp))
  · rw [integral_undef hi, abs_zero]; exact hM
private lemma abs_integral_prob_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {M : ℝ} (hf : ∀ ω, |f ω| ≤ M) (ω₀ : Ω) : |∫ ω, f ω ∂μ| ≤ M
    :=
  abs_integral_prob_le (le_trans (abs_nonneg (f ω₀)) (hf ω₀)) hf
private lemma abs_ciInf_le {ι : Type*} [Nonempty ι] {f : ι → ℝ} {M : ℝ} (hf : ∀ i, |f i| ≤ M) : |⨅
    i, f i| ≤ M := by
  have hbdd : BddBelow (Set.range f) := ⟨-M, forall_mem_range.2 fun i ↦ (abs_le.1 (hf i)).1⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›; exact abs_le.2
    ⟨le_ciInf fun i ↦ (abs_le.1 (hf i)).1, (ciInf_le hbdd i₀).trans (abs_le.1 (hf i₀)).2⟩
private lemma abs_ciInf_sub_ciInf_le {ι : Type*} [Nonempty ι] {f g : ι → ℝ} {D : ℝ} (hf : BddBelow
    (Set.range f)) (hg : BddBelow (Set.range g)) (hfg : ∀ i, |f i - g i| ≤ D) : |(⨅ i, f i) - (⨅ i,
    g i)| ≤ D := by
  have h1 : (⨅ i, g i) - D ≤ ⨅ i, f i :=
    le_ciInf fun i ↦ by linarith [ciInf_le hg i, (abs_le.1 (hfg i)).1]
  have h2 : (⨅ i, f i) - D ≤ ⨅ i, g i :=
    le_ciInf fun i ↦ by linarith [ciInf_le hf i, (abs_le.1 (hfg i)).2]
  exact abs_le.2 ⟨by linarith, by linarith⟩
private lemma bddBelow_range_of_bdd {ι : Type*} {f : ι → ℝ} (h : ∃ M : ℝ, ∀ i, |f i| ≤ M) :
    BddBelow (Set.range f) := let ⟨M, hM⟩ := h; ⟨-M, forall_mem_range.2 fun i ↦ (abs_le.1 (hM i)).1⟩
private lemma bddAbove_range_of_bdd {ι : Type*} {f : ι → ℝ} (h : ∃ M : ℝ, ∀ i, |f i| ≤ M) :
    BddAbove (Set.range f) := let ⟨M, hM⟩ := h; ⟨M, forall_mem_range.2 fun i ↦ (abs_le.1 (hM i)).2⟩
private lemma bdd_sub_of_bdd {α : Type*} {v w : α → ℝ} (hv : ∃ M : ℝ, ∀ a, |v a| ≤ M) (hw : ∃ M :
    ℝ, ∀ a, |w a| ≤ M) : ∃ M : ℝ, ∀ a, |v a - w a| ≤ M :=
  let ⟨Mv, hMv⟩ := hv; let ⟨Mw, hMw⟩ := hw
  ⟨Mv + Mw, fun a ↦ (abs_sub (v a) (w a)).trans (add_le_add (hMv a) (hMw a))⟩
private lemma bdd_of_bcf {X : Type*} [TopologicalSpace X] (v : X →ᵇ ℝ) : ∃ M : ℝ, ∀ x, |v x| ≤ M :=
  ⟨‖v‖, fun x ↦ by simpa [Real.norm_eq_abs] using v.norm_coe_le_norm x⟩
private lemma eq_of_supNorm_sub_le_mul {α : Type*} {v w : α → ℝ} {r : ℝ} (hr : r < 1) (hbdd : ∃ M :
    ℝ, ∀ a, |v a - w a| ≤ M) (hcontr : supNorm (fun a ↦ v a - w a) ≤ r * supNorm (fun a ↦ v a - w
    a)) : ∀ a, v a = w a := by
  have h0 : 0 ≤ supNorm (fun a ↦ v a - w a) := supNorm_nonneg _
  have hzero : supNorm (fun a ↦ v a - w a) = 0 := by nlinarith
  exact fun a ↦ sub_eq_zero.1 (abs_nonpos_iff.1 (hzero ▸ abs_le_supNorm_of_bdd hbdd a))
private lemma contractingWith_of_supNorm_le {X : Type*} [TopologicalSpace X] {F : (X →ᵇ ℝ) → (X →ᵇ
    ℝ)} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hcontr : ∀ v w : X →ᵇ ℝ, supNorm (fun x ↦ F v x - F w
    x) ≤ r * supNorm (fun x ↦ v x - w x)) : ContractingWith (⟨r, hr0⟩ : ℝ≥0) F := by
  refine ⟨hr1, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  change dist (F v) (F w) ≤ r * dist v w
  rw [dist_eq_norm, dist_eq_norm, ← supNorm_coe_eq_norm (v - w), ← supNorm_coe_eq_norm (F v - F w)]
  exact hcontr v w
private lemma measurable_kernel_integral_const {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    (T : Kernel (X × U) X) {v : X → ℝ} (hv : Measurable v) (u : U) :
    Measurable fun x : X ↦ ∫ y, v y ∂(T (x, u)) :=
  (hv.stronglyMeasurable.integral_kernel (κ := T)).measurable.comp
    (measurable_id.prodMk measurable_const)
private lemma banach_iterate_fixedPoint {X : Type*} [MeasurableSpace X] {Φ : (X → ℝ) → (X → ℝ)}
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hpres : ∀ v : X → ℝ, Measurable v → (∃ M : ℝ, ∀ x, |v x| ≤ M) →
      Measurable (Φ v) ∧ ∃ M' : ℝ, ∀ x, |Φ v x| ≤ M')
    (hlip : ∀ v w : X → ℝ, Measurable v → (∃ M : ℝ, ∀ x, |v x| ≤ M) →
      Measurable w → (∃ M : ℝ, ∀ x, |w x| ≤ M) →
      ∀ x, |Φ v x - Φ w x| ≤ α * supNorm (fun y ↦ v y - w y)) :
    let vStar : X → ℝ := fun x ↦ limUnder atTop (fun n : ℕ ↦ Φ^[n] 0 x)
    Measurable vStar ∧ (∃ M : ℝ, ∀ x, |vStar x| ≤ M) ∧ (∀ x, Φ vStar x = vStar x) ∧
      (∀ w : X → ℝ, Measurable w → (∃ M : ℝ, ∀ x, |w x| ≤ M) →
        (∀ x, Φ w x = w x) → ∀ x, w x = vStar x) := by
  intro vStar
  have hiter : ∀ n : ℕ, Measurable (Φ^[n] 0) ∧ ∃ M : ℝ, ∀ x, |Φ^[n] 0 x| ≤ M := fun n ↦ by
    induction n with
    | zero => exact ⟨measurable_const, ⟨0, fun _ ↦ by simp⟩⟩
    | succ k ih => rw [Function.iterate_succ_apply']; exact hpres _ ih.1 ih.2
  obtain ⟨M0', hM0'⟩ := (hpres 0 measurable_const ⟨0, fun _ ↦ by simp⟩).2
  set M0 : ℝ := max M0' 0; have hM0 : 0 ≤ M0 := le_max_right _ _
  have hstep : ∀ n : ℕ, ∀ x : X, |Φ^[n + 1] 0 x - Φ^[n] 0 x| ≤ α ^ n * M0 := fun n ↦ by
    induction n with
    | zero =>
      intro x; change |Φ 0 x - 0| ≤ α ^ 0 * M0
      rw [sub_zero, pow_zero, one_mul]; exact (hM0' x).trans (le_max_left M0' 0)
    | succ k ih =>
      intro x
      have hsup := supNorm_le (mul_nonneg (pow_nonneg hα0 k) hM0) ih
      have hlipk := hlip (Φ^[k + 1] 0) (Φ^[k] 0) (hiter (k + 1)).1 (hiter (k + 1)).2
        (hiter k).1 (hiter k).2 x
      rw [show Φ^[k + 1 + 1] 0 x - Φ^[k + 1] 0 x = Φ (Φ^[k + 1] 0) x - Φ (Φ^[k] 0) x by
        rw [Function.iterate_succ_apply' Φ (k + 1), Function.iterate_succ_apply' Φ k]]
      exact hlipk.trans
        ((mul_le_mul_of_nonneg_left hsup hα0).trans_eq (by rw [pow_succ', mul_assoc]))
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  have htail : ∀ {m n : ℕ}, m ≤ n → ∀ x : X, |Φ^[n] 0 x - Φ^[m] 0 x| ≤ α ^ m * (M0 / (1 - α)) := by
    intro m n hmn x
    have htele : Φ^[n] 0 x - Φ^[m] 0 x = ∑ k ∈ Finset.Ico m n, (Φ^[k + 1] 0 x - Φ^[k] 0 x) := by
      rw [Finset.sum_Ico_eq_sub _ hmn, Finset.sum_range_sub (fun k ↦ Φ^[k] 0 x) n,
        Finset.sum_range_sub (fun k ↦ Φ^[k] 0 x) m]; ring
    have hsum_le : ∑ k ∈ Finset.Ico m n, α ^ k ≤ α ^ m / (1 - α) := by
      rw [show ∑ k ∈ Finset.Ico m n, α ^ k = α ^ m * ∑ j ∈ Finset.range (n - m), α ^ j by
        rw [Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
        exact Finset.sum_congr rfl fun j _ ↦ pow_add α m j, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hα0 m)
      have hp := (summable_geometric_of_lt_one hα0 hα1).sum_le_tsum (Finset.range (n - m))
        fun j _ ↦ pow_nonneg hα0 j
      rwa [tsum_geometric_of_lt_one hα0 hα1] at hp
    calc |Φ^[n] 0 x - Φ^[m] 0 x| ≤ ∑ k ∈ Finset.Ico m n, |Φ^[k + 1] 0 x - Φ^[k] 0 x| :=
          htele ▸ Finset.abs_sum_le_sum_abs _ _
      _ ≤ (∑ k ∈ Finset.Ico m n, α ^ k) * M0 :=
          (Finset.sum_le_sum fun k _ ↦ hstep k x).trans_eq (Finset.sum_mul _ _ _).symm
      _ ≤ α ^ m * (M0 / (1 - α)) := (mul_le_mul_of_nonneg_right hsum_le hM0).trans_eq (by ring)
  have hlim0 : Tendsto (fun m : ℕ ↦ α ^ m * (M0 / (1 - α))) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).mul_const (M0 / (1 - α))
  have hcauchy : ∀ x : X, CauchySeq (fun n : ℕ ↦ Φ^[n] 0 x) := fun x ↦ by
    rw [Metric.cauchySeq_iff]; intro ε hε; obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hlim0) ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hbd : ∀ k, N ≤ k → α ^ k * (M0 / (1 - α)) < ε := fun k hk ↦ by
      have h := hN k hk; rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (pow_nonneg hα0 k) (div_nonneg hM0 h1α.le))] at h
    rw [Real.dist_eq]; rcases le_total m n with hmn | hnm
    · rw [abs_sub_comm]; exact (htail hmn x).trans_lt (hbd m hm)
    · exact (htail hnm x).trans_lt (hbd n hn)
  have htend : ∀ x : X, Tendsto (fun n : ℕ ↦ Φ^[n] 0 x) atTop (𝓝 (vStar x)) := fun x ↦ by
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (hcauchy x)
    have hlim : vStar x = l := hl.limUnder_eq; rwa [hlim]
  have hunif : ∀ m : ℕ, ∀ x : X, |vStar x - Φ^[m] 0 x| ≤ α ^ m * (M0 / (1 - α)) := fun m x ↦
    le_of_tendsto (((htend x).sub tendsto_const_nhds).abs)
      (eventually_atTop.2 ⟨m, fun n hmn ↦ htail hmn x⟩)
  have hmeas : Measurable vStar :=
    measurable_of_tendsto_metrizable (fun n ↦ (hiter n).1) (tendsto_pi_nhds.2 htend)
  have hbdd : ∃ M : ℝ, ∀ x, |vStar x| ≤ M := ⟨M0 / (1 - α), fun x ↦ by
    simpa only [Function.iterate_zero_apply, Pi.zero_apply, sub_zero, pow_zero, one_mul] using
      hunif 0 x⟩
  have hfix : ∀ x : X, Φ vStar x = vStar x := fun x ↦ by
    have hle : ∀ n : ℕ, |Φ vStar x - vStar x| ≤ 2 * (α ^ n * (M0 / (1 - α))) := fun n ↦ by
      have hsup := supNorm_le (mul_nonneg (pow_nonneg hα0 n) (div_nonneg hM0 h1α.le)) (hunif n)
      have h1 : |Φ vStar x - Φ^[n + 1] 0 x| ≤ α ^ (n + 1) * (M0 / (1 - α)) := by
        rw [Function.iterate_succ_apply']
        exact (hlip vStar (Φ^[n] 0) hmeas hbdd (hiter n).1 (hiter n).2 x).trans
          ((mul_le_mul_of_nonneg_left hsup hα0).trans_eq (by rw [pow_succ', mul_assoc]))
      have hpow : α ^ (n + 1) * (M0 / (1 - α)) ≤ α ^ n * (M0 / (1 - α)) :=
        mul_le_mul_of_nonneg_right
          (by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hα0 n) hα1.le)
          (div_nonneg hM0 h1α.le)
      have h2 : |Φ^[n + 1] 0 x - vStar x| ≤ α ^ (n + 1) * (M0 / (1 - α)) := by
        rw [abs_sub_comm]; exact hunif (n + 1) x
      linarith [abs_sub_le (Φ vStar x) (Φ^[n + 1] 0 x) (vStar x)]
    have h2lim : Tendsto (fun n : ℕ ↦ 2 * (α ^ n * (M0 / (1 - α)))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hlim0.const_mul 2
    exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto h2lim (Eventually.of_forall hle)))
  refine ⟨hmeas, hbdd, hfix, fun w hw hwb hwfix ↦ eq_of_supNorm_sub_le_mul hα1
    (bdd_sub_of_bdd hwb hbdd) (supNorm_le (mul_nonneg hα0 (supNorm_nonneg _)) fun x ↦ ?_)⟩
  rw [← hwfix x, ← hfix x]; exact hlip w vStar hw hwb hmeas hbdd x
end Helpers
/-! ### 1. Verification & Comparison Lemmas -/
section VerificationAndComparison
variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
/-- Discounted policy Bellman operator `T_β^g` for a stationary policy `g : X → U`. -/
noncomputable def policyBellmanOp (c : X × U → ℝ) (T : Kernel (X × U) X) (β : ℝ) (g : X → U) (v : X
    → ℝ) (x : X) : ℝ := c (x, g x) + β * ∫ y, v y ∂(T (x, g x))
/-- Definitional unfolding of `policyBellmanOp`. -/
theorem policyBellmanOp_def (c : X × U → ℝ) (T : Kernel (X × U) X) (β : ℝ) (g : X → U) (v : X → ℝ)
    : policyBellmanOp c T β g v = fun x ↦ c (x, g x) + β * ∫ y, v y ∂(T (x, g x)) := by
  funext x; rw [policyBellmanOp]
/-- Pointwise evaluation of `policyBellmanOp`. -/
@[simp]
theorem policyBellmanOp_apply (c : X × U → ℝ) (T : Kernel (X × U) X) (β : ℝ) (g : X → U) (v : X →
    ℝ) (x : X) : policyBellmanOp c T β g v x = c (x, g x) + β * ∫ y, v y ∂(T (x, g x)) := by
  rw [policyBellmanOp_def]
/-- Supremum-norm `β`-contraction bound for `policyBellmanOp`. -/
theorem supNorm_policyBellmanOp_sub_le (c : X × U → ℝ) (T : Kernel (X × U) X) [IsMarkovKernel T] {β
    : ℝ} (hβ0 : 0 ≤ β) (g : X → U) {v w : X → ℝ} (hv : Measurable v) (hv_bdd : ∃ M : ℝ, ∀ y, |v y|
    ≤ M) (hw : Measurable w) (hw_bdd : ∃ M : ℝ, ∀ y, |w y| ≤ M) : supNorm (fun x ↦ policyBellmanOp
    c T β g v x - policyBellmanOp c T β g w x) ≤ β * supNorm (fun y ↦ v y - w y) := by
  refine supNorm_le (mul_nonneg hβ0 (supNorm_nonneg _)) fun x ↦ ?_
  have hdiff : policyBellmanOp c T β g v x - policyBellmanOp c T β g w x =
      β * ∫ y, (v y - w y) ∂(T (x, g x)) := by
    simp only [policyBellmanOp_apply]
    rw [integral_sub (integrable_of_bdd_meas hv hv_bdd) (integrable_of_bdd_meas hw hw_bdd)]; ring
  rw [hdiff, abs_mul, abs_of_nonneg hβ0]
  exact mul_le_mul_of_nonneg_left (abs_integral_prob_le (supNorm_nonneg _)
      (fun y ↦ abs_le_supNorm_of_bdd (bdd_sub_of_bdd hv_bdd hw_bdd) y)) hβ0
private lemma integral_trajMeasure_zero_state (T : Kernel (X × U) X) [IsMarkovKernel T] (γ :
    AdmissiblePolicy X U) (x : X) {v : X → ℝ} (hv : Measurable v) (hv_bdd : ∃ M : ℝ, ∀ y, |v y| ≤
    M) : ∫ ω, v (ω 0).1 ∂(trajMeasure T γ x) = v x := by
  simpa [integral_const] using integral_trajMeasure_zero T γ x (f := fun z : X × U ↦ v z.1)
    (hv.comp measurable_fst) (let ⟨M, hM⟩ := hv_bdd; ⟨M, fun z ↦ hM z.1⟩)
private lemma integrable_trajMeasure_state (T : Kernel (X × U) X) [IsMarkovKernel T]
    (γ : AdmissiblePolicy X U) (x : X) (t : ℕ) {v : X → ℝ} (hv : Measurable v)
    (hv_bdd : ∃ M : ℝ, ∀ y, |v y| ≤ M) :
    Integrable (fun ω : ℕ → X × U ↦ v (ω t).1) (trajMeasure T γ x) :=
  integrable_of_bdd_meas ((hv.comp measurable_fst).comp (measurable_pi_apply t))
    (let ⟨M, hM⟩ := hv_bdd; ⟨M, fun ω ↦ hM (ω t).1⟩)
private lemma integral_trajMeasure_const_add (T : Kernel (X × U) X) [IsMarkovKernel T]
    (γ : AdmissiblePolicy X U) (x : X) (t : ℕ) (a : ℝ) {v : X → ℝ} (hv : Measurable v)
    (hv_bdd : ∃ M : ℝ, ∀ y, |v y| ≤ M) :
    ∫ ω, (a + v (ω t).1) ∂(trajMeasure T γ x) = a + ∫ ω, v (ω t).1 ∂(trajMeasure T γ x) := by
  rw [integral_add (integrable_const a) (integrable_trajMeasure_state T γ x t hv hv_bdd),
    integral_const, probReal_univ, one_smul]
private lemma integral_trajMeasure_step_le (T : Kernel (X × U) X) [IsMarkovKernel T]
    (γ : AdmissiblePolicy X U) (x : X) (t : ℕ) {c : X × U → ℝ} {v : X → ℝ} {β a : ℝ}
    (hc : Measurable c) (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M) (hv : Measurable v)
    (hv_bdd : ∃ M : ℝ, ∀ y, |v y| ≤ M)
    (hineq : ∀ x' u', a + v x' ≤ c (x', u') + β * ∫ y, v y ∂(T (x', u'))) :
    a + ∫ ω, v (ω t).1 ∂(trajMeasure T γ x) ≤
      ∫ ω, c (ω t) ∂(trajMeasure T γ x) + β * ∫ ω, v (ω (t + 1)).1 ∂(trajMeasure T γ x) := by
  set μ := trajMeasure T γ x; obtain ⟨Mv, hMv⟩ := hv_bdd
  have hTv_meas : Measurable fun z : X × U ↦ ∫ y, v y ∂(T z) :=
    (hv.stronglyMeasurable.integral_kernel (κ := T)).measurable
  have h_c : Integrable (fun ω : ℕ → X × U ↦ c (ω t)) μ :=
    integrable_of_bdd_meas (hc.comp (measurable_pi_apply t))
      (let ⟨Mc, hMc⟩ := hc_bdd; ⟨Mc, fun ω ↦ hMc (ω t)⟩)
  have h_Tv : Integrable (fun ω : ℕ → X × U ↦ ∫ y, v y ∂(T (ω t))) μ :=
    integrable_of_bdd_meas (hTv_meas.comp (measurable_pi_apply t))
      ⟨Mv, fun ω ↦ abs_integral_prob_bdd hMv x⟩
  have hmono := integral_mono ((integrable_const a).add (integrable_trajMeasure_state T γ x t hv
    ⟨Mv, hMv⟩)) (h_c.add (h_Tv.const_mul β)) fun ω ↦ hineq (ω t).1 (ω t).2
  dsimp only [Pi.add_apply] at hmono
  rw [integral_trajMeasure_const_add T γ x t a hv ⟨Mv, hMv⟩, integral_add h_c (h_Tv.const_mul β),
    integral_const_mul, ← integral_trajMeasure_succ_state T γ x t hv ⟨Mv, hMv⟩] at hmono
  exact hmono
private lemma integral_trajMeasure_stationary_step_le (T : Kernel (X × U) X) [IsMarkovKernel T]
    {g : X → U} (hg : Measurable g) (x : X) (t : ℕ) {c : X × U → ℝ} {v : X → ℝ} {β a : ℝ}
    (hc : Measurable c) (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M) (hv : Measurable v)
    (hv_bdd : ∃ M : ℝ, ∀ y, |v y| ≤ M)
    (hineq : ∀ x', a + v x' ≤ c (x', g x') + β * ∫ y, v y ∂(T (x', g x'))) :
    a + ∫ ω, v (ω t).1 ∂(trajMeasure T (stationaryPolicy g hg) x) ≤
      ∫ ω, c (ω t) ∂(trajMeasure T (stationaryPolicy g hg) x) +
        β * ∫ ω, v (ω (t + 1)).1 ∂(trajMeasure T (stationaryPolicy g hg) x) := by
  set γ := stationaryPolicy g hg; set μ := trajMeasure T γ x; obtain ⟨Mv, hMv⟩ := hv_bdd
  have hTv_meas : Measurable fun z : X × U ↦ ∫ y, v y ∂(T z) :=
    (hv.stronglyMeasurable.integral_kernel (κ := T)).measurable
  have hTv_bdd : ∃ M : ℝ, ∀ z : X × U, |∫ y, v y ∂(T z)| ≤ M :=
    ⟨Mv, fun _ ↦ abs_integral_prob_bdd hMv x⟩
  have h_cg : Integrable (fun ω : ℕ → X × U ↦ c ((ω t).1, g (ω t).1)) μ := integrable_of_bdd_meas
      ((hc.comp (measurable_id.prodMk hg)).comp (measurable_fst.comp (measurable_pi_apply t)))
      (let ⟨Mc, hMc⟩ := hc_bdd; ⟨Mc, fun ω ↦ hMc ((ω t).1, g (ω t).1)⟩)
  have h_Tvg : Integrable (fun ω : ℕ → X × U ↦ ∫ y, v y ∂(T ((ω t).1, g (ω t).1))) μ :=
    integrable_of_bdd_meas
      ((hTv_meas.comp (measurable_id.prodMk hg)).comp (measurable_fst.comp (measurable_pi_apply t)))
      ⟨Mv, fun ω ↦ abs_integral_prob_bdd hMv x⟩
  have hmono := integral_mono ((integrable_const a).add (integrable_trajMeasure_state T γ x t hv
    ⟨Mv, hMv⟩)) (h_cg.add (h_Tvg.const_mul β)) fun ω ↦ hineq (ω t).1
  dsimp only [Pi.add_apply] at hmono
  rw [integral_trajMeasure_const_add T γ x t a hv ⟨Mv, hMv⟩, integral_add h_cg (h_Tvg.const_mul β),
    integral_const_mul, ← integral_trajMeasure_stationary_action_eq T hg x t hc hc_bdd,
    ← integral_trajMeasure_stationary_action_eq T hg x t hTv_meas hTv_bdd,
    ← integral_trajMeasure_succ_state T γ x t hv ⟨Mv, hMv⟩] at hmono
  exact hmono
private lemma integral_trajMeasure_stationary_step_ge (T : Kernel (X × U) X) [IsMarkovKernel T] {g
    : X → U} (hg : Measurable g) (x : X) (t : ℕ) {c : X × U → ℝ} {v : X → ℝ} {β a : ℝ} (hc :
    Measurable c) (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M) (hv : Measurable v) (hv_bdd : ∃ M : ℝ, ∀ y, |v
    y| ≤ M) (hineq : ∀ x', c (x', g x') + β * ∫ y, v y ∂(T (x', g x')) ≤ a + v x') : ∫ ω, c (ω t)
    ∂(trajMeasure T (stationaryPolicy g hg) x) + β * ∫ ω, v (ω (t + 1)).1 ∂(trajMeasure T
    (stationaryPolicy g hg) x) ≤ a + ∫ ω, v (ω t).1 ∂(trajMeasure T (stationaryPolicy g hg) x) :=
    by
  have hneg := integral_trajMeasure_stationary_step_le T hg x t (c := fun p ↦ -c p)
    (v := fun y ↦ -v y) (β := β) (a := -a) hc.neg
    (let ⟨Mc, hMc⟩ := hc_bdd; ⟨Mc, fun p ↦ by simpa using hMc p⟩)
    hv.neg (let ⟨Mv, hMv⟩ := hv_bdd; ⟨Mv, fun y ↦ by simpa using hMv y⟩)
    fun x' ↦ by simp only [integral_neg]; linarith [hineq x']
  simp only [integral_neg] at hneg; linarith
private lemma discounted_telescope_le {C V : ℕ → ℝ} {β Mv : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hV_bdd
    : ∀ t, |V t| ≤ Mv) (hsum : Summable fun t : ℕ ↦ β ^ t * C t) (hstep : ∀ t, V t ≤ C t + β * V (t
    + 1)) : V 0 ≤ ∑' t : ℕ, β ^ t * C t := by
  have hpart : ∀ N : ℕ, V 0 - β ^ N * V N ≤ ∑ t ∈ Finset.range N, β ^ t * C t := fun N ↦ by
    rw [show V 0 - β ^ N * V N = ∑ t ∈ Finset.range N, (β ^ t * V t - β ^ (t + 1) * V (t + 1)) by
      simpa only [pow_zero, one_mul] using (Finset.sum_range_sub' (fun t ↦ β ^ t * V t) N).symm]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have ht := mul_le_mul_of_nonneg_left (hstep t) (pow_nonneg hβ0 t); rw [pow_succ']; linarith
  have hrem : Tendsto (fun N : ℕ ↦ β ^ N * V N) atTop (𝓝 0) :=
    squeeze_zero_norm (a := fun N ↦ β ^ N * Mv) (fun N ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 N)]
        exact mul_le_mul_of_nonneg_left (hV_bdd N) (pow_nonneg hβ0 N))
      (by simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const Mv)
  have hlhs : Tendsto (fun N : ℕ ↦ V 0 - β ^ N * V N) atTop (𝓝 (V 0)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hrem
  exact le_of_tendsto_of_tendsto hlhs hsum.hasSum.tendsto_sum_nat (Eventually.of_forall hpart)
/-- **Discounted verification lower bound**: if `v(x) ≤ c(x, u) + β ∫ v(y) T(dy | x, u)` for
bounded measurable `v` and all `(x, u)`, then `v(x) ≤ J_β(c, T, γ)(x)` for every policy `γ`. -/
theorem le_discountedValue_of_bellman_le {c : X × U → ℝ} (T : Kernel (X × U) X) [IsMarkovKernel T]
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : Measurable c) (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M) {v :
    X → ℝ} (hv : Measurable v) (hv_bdd : ∃ M : ℝ, ∀ y, |v y| ≤ M) (hineq : ∀ x u, v x ≤ c (x, u) +
    β * ∫ y, v y ∂(T (x, u))) (γ : AdmissiblePolicy X U) (x : X) : v x ≤ discountedValue c T β γ x
    := by
  obtain ⟨Mc, hMc⟩ := hc_bdd; obtain ⟨Mv, hMv⟩ := hv_bdd
  obtain ⟨u₀⟩ := Measure.nonempty_of_neZero (γ.policy0 x); rw [discountedValue_def]
  have hle := discounted_telescope_le hβ0 hβ1
    (fun t ↦ abs_integral_prob_bdd (fun ω ↦ hMv (ω t).1) (fun _ ↦ (x, u₀)))
    (summable_discounted_step c T hβ0 hβ1 γ x hMc)
    (fun t ↦ by
      simpa only [zero_add] using integral_trajMeasure_step_le T γ x t (a := 0) hc ⟨Mc, hMc⟩
        hv ⟨Mv, hMv⟩ fun x' u' ↦ by simpa only [zero_add] using hineq x' u')
  rwa [integral_trajMeasure_zero_state T γ x hv ⟨Mv, hMv⟩] at hle
/-- **Discounted stationary verification lower bound**: if `v(x) ≤ c(x, g(x)) + β ∫ v dT` for a
bounded measurable `v` and measurable stationary policy `g`, then `v(x) ≤ J_β(c, T, g)(x)`. -/
theorem le_discountedValue_stationary_of_bellman_le {c : X × U → ℝ} (T : Kernel (X × U) X)
    [IsMarkovKernel T] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : Measurable c) (hc_bdd : ∃ M : ℝ, ∀
    p, |c p| ≤ M) {g : X → U} (hg : Measurable g) {v : X → ℝ} (hv : Measurable v) (hv_bdd : ∃ M :
    ℝ, ∀ y, |v y| ≤ M) (hineq : ∀ x, v x ≤ c (x, g x) + β * ∫ y, v y ∂(T (x, g x))) (x : X) : v x ≤
    discountedValue c T β (stationaryPolicy g hg) x := by
  obtain ⟨Mc, hMc⟩ := hc_bdd; obtain ⟨Mv, hMv⟩ := hv_bdd; rw [discountedValue_def]
  have hle := discounted_telescope_le hβ0 hβ1
    (fun t ↦ abs_integral_prob_bdd (fun ω ↦ hMv (ω t).1) (fun _ ↦ (x, g x)))
    (summable_discounted_step c T hβ0 hβ1 (stationaryPolicy g hg) x hMc)
    (fun t ↦ by
      simpa only [zero_add] using integral_trajMeasure_stationary_step_le T hg x t (a := 0) hc
        ⟨Mc, hMc⟩ hv ⟨Mv, hMv⟩ fun x' ↦ by simpa only [zero_add] using hineq x')
  rwa [integral_trajMeasure_zero_state T (stationaryPolicy g hg) x hv ⟨Mv, hMv⟩] at hle
/-- **Discounted stationary verification upper bound**: if `c(x, g(x)) + β ∫ v dT ≤ v(x)` for a
bounded measurable `v` and measurable stationary policy `g`, then `J_β(c, T, g)(x) ≤ v(x)`. -/
theorem discountedValue_stationary_le_of_bellman_ge {c : X × U → ℝ} (T : Kernel (X × U) X)
    [IsMarkovKernel T] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : Measurable c) (hc_bdd : ∃ M : ℝ, ∀
    p, |c p| ≤ M) {g : X → U} (hg : Measurable g) {v : X → ℝ} (hv : Measurable v) (hv_bdd : ∃ M :
    ℝ, ∀ y, |v y| ≤ M) (hineq : ∀ x, c (x, g x) + β * ∫ y, v y ∂(T (x, g x)) ≤ v x) (x : X) :
    discountedValue c T β (stationaryPolicy g hg) x ≤ v x := by
  have hneg := le_discountedValue_stationary_of_bellman_le T hβ0 hβ1 (c := fun p ↦ -c p) hc.neg
    (let ⟨Mc, hMc⟩ := hc_bdd; ⟨Mc, fun p ↦ by simpa using hMc p⟩) hg (v := fun y ↦ -v y) hv.neg
    (let ⟨Mv, hMv⟩ := hv_bdd; ⟨Mv, fun y ↦ by simpa using hMv y⟩)
    (fun x' ↦ by simp only [integral_neg]; linarith [hineq x']) x
  rw [discountedValue_def] at hneg ⊢
  have htsum : (∑' t : ℕ, β ^ t * ∫ ω, -c (ω t) ∂(trajMeasure T (stationaryPolicy g hg) x)) =
      -(∑' t : ℕ, β ^ t * ∫ ω, c (ω t) ∂(trajMeasure T (stationaryPolicy g hg) x)) := by
    simp_rw [integral_neg, mul_neg]; exact tsum_neg
  linarith
/-- **Uniqueness for the discounted-cost Bellman consistency equation**: any bounded measurable
solution `v` to `v(x) = c(x, g(x)) + β ∫ v(y) T(dy | x, g(x))` equals `J_β(c, T, g)(x)`. -/
theorem discountedValue_stationary_unique {c : X × U → ℝ} (T : Kernel (X × U) X) [IsMarkovKernel T]
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : Measurable c) (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M) {g :
    X → U} (hg : Measurable g) {v : X → ℝ} (hv : Measurable v) (hv_bdd : ∃ M : ℝ, ∀ y, |v y| ≤ M)
    (heq : ∀ x, v x = c (x, g x) + β * ∫ y, v y ∂(T (x, g x))) (x : X) : v x = discountedValue c T
    β (stationaryPolicy g hg) x :=
  le_antisymm (le_discountedValue_stationary_of_bellman_le T hβ0 hβ1 hc hc_bdd hg hv hv_bdd
      (fun y ↦ (heq y).le) x)
    (discountedValue_stationary_le_of_bellman_ge T hβ0 hβ1 hc hc_bdd hg hv hv_bdd
      (fun y ↦ (heq y).ge) x)
/-- **Discounted verification theorem**: if a bounded measurable `v` satisfies the one-step
discounted Bellman sub-inequality for all actions and attains equality along a measurable
stationary policy `g`, then `g` is optimal and `v = J_β(c, T, g) = J_β^*(c, T)`. -/
theorem optDiscountedValue_eq_of_bellman_eq {c : X × U → ℝ} (T : Kernel (X × U) X) [IsMarkovKernel
    T] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : Measurable c) (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M)
    {v : X → ℝ} (hv : Measurable v) (hv_bdd : ∃ M : ℝ, ∀ y, |v y| ≤ M) {g : X → U} (hg : Measurable
    g) (hle : ∀ x u, v x ≤ c (x, u) + β * ∫ y, v y ∂(T (x, u))) (heq : ∀ x, v x = c (x, g x) + β *
    ∫ y, v y ∂(T (x, g x))) : (∀ x, discountedValue c T β (stationaryPolicy g hg) x = v x) ∧ (∀ x,
    optDiscountedValue c T β x = v x) := by
  have hstat : ∀ x, discountedValue c T β (stationaryPolicy g hg) x = v x := fun x ↦
    (discountedValue_stationary_unique T hβ0 hβ1 hc hc_bdd hg hv hv_bdd heq x).symm
  refine ⟨hstat, fun x ↦ ?_⟩
  have hlow : ∀ γ : AdmissiblePolicy X U, v x ≤ discountedValue c T β γ x := fun γ ↦
    le_discountedValue_of_bellman_le T hβ0 hβ1 hc hc_bdd hv hv_bdd hle γ x
  have : Nonempty (AdmissiblePolicy X U) := ⟨stationaryPolicy g hg⟩; rw [optDiscountedValue_def]
  exact le_antisymm ((ciInf_le ⟨v x, forall_mem_range.2 hlow⟩ (stationaryPolicy g hg)).trans_eq
    (hstat x)) (le_ciInf hlow)
private lemma avg_seq_bounds {C : ℕ → ℝ} {M : ℝ} (hM0 : 0 ≤ M) (hC : ∀ t, |C t| ≤ M) (N : ℕ) :
    -M ≤ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, C t ∧ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, C t ≤ M := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp only [Nat.cast_zero, inv_zero, zero_mul]; exact ⟨neg_nonpos.2 hM0, hM0⟩
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
    refine abs_le.1 ?_; rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hNpos.le)]
    calc (N : ℝ)⁻¹ * |∑ t ∈ Finset.range N, C t| ≤ (N : ℝ)⁻¹ * ∑ _t ∈ Finset.range N, M :=
          mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ hC t))
            (inv_nonneg.2 hNpos.le)
      _ = M := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hNpos.ne']
private lemma eventually_inv_mul_le {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop, (N :
    ℝ)⁻¹ * K ≤ ε := by
  have hlim : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * K) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [zero_mul] using Tendsto.mul_const K h0
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 hlim) ε hε
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have h := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) hK)] at h
  exact h.le
private lemma sum_range_telescope_le {C H : ℕ → ℝ} {g Mh : ℝ} (hH : ∀ t, |H t| ≤ Mh)
    (hstep : ∀ t, C t + H (t + 1) ≤ g + H t) (N : ℕ) :
    ∑ t ∈ Finset.range N, C t ≤ (N : ℝ) * g + 2 * Mh := by
  have hsum : ∑ t ∈ Finset.range N, C t ≤ (N : ℝ) * g + (H 0 - H N) := by
    rw [show H 0 - H N = ∑ t ∈ Finset.range N, (H t - H (t + 1)) from
      (Finset.sum_range_sub' H N).symm, show (N : ℝ) * g = ∑ _t ∈ Finset.range N, g by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul], ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t _ ↦ by linarith [hstep t]
  linarith [(abs_le.1 (hH 0)).2, (abs_le.1 (hH N)).1]
private lemma limsup_avg_le_of_telescope {C H : ℕ → ℝ} {g Mc Mh : ℝ} (hMc0 : 0 ≤ Mc) (hC : ∀ t, |C
    t| ≤ Mc) (hH : ∀ t, |H t| ≤ Mh) (hstep : ∀ t, C t + H (t + 1) ≤ g + H t) : limsup (fun N : ℕ ↦
    (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, C t) atTop ≤ g := by
  have hMh0 : 0 ≤ Mh := le_trans (abs_nonneg (H 0)) (hH 0); have hbound : ∀ N : ℕ, 1 ≤ N →
      (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, C t ≤ g + (N : ℝ)⁻¹ * (2 * Mh) := fun N hN ↦ by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    calc (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, C t ≤ (N : ℝ)⁻¹ * ((N : ℝ) * g + 2 * Mh) :=
          mul_le_mul_of_nonneg_left (sum_range_telescope_le hH hstep N) (inv_nonneg.2 hNpos.le)
      _ = g + (N : ℝ)⁻¹ * (2 * Mh) := by rw [mul_add, inv_mul_cancel_left₀ hNpos.ne']
  refine le_of_forall_pos_le_add fun ε hε ↦ limsup_le_of_le
    (isCoboundedUnder_le_of_le atTop fun N ↦ (avg_seq_bounds hMc0 hC N).1) ?_
  filter_upwards [eventually_ge_atTop 1, eventually_inv_mul_le (by linarith : 0 ≤ 2 * Mh) hε]
    with N hN1 hNerr
  exact (hbound N hN1).trans (by linarith)
private lemma le_limsup_avg_of_telescope {C H : ℕ → ℝ} {g Mc Mh : ℝ} (hMc0 : 0 ≤ Mc)
    (hC : ∀ t, |C t| ≤ Mc) (hH : ∀ t, |H t| ≤ Mh) (hstep : ∀ t, g + H t ≤ C t + H (t + 1)) :
    g ≤ limsup (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, C t) atTop := by
  have hMh0 : 0 ≤ Mh := le_trans (abs_nonneg (H 0)) (hH 0); have hbound : ∀ N : ℕ, 1 ≤ N →
      g - (N : ℝ)⁻¹ * (2 * Mh) ≤ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, C t := fun N hN ↦ by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    have hneg := sum_range_telescope_le (C := fun t ↦ -C t) (H := fun t ↦ -H t) (g := -g)
      (fun t ↦ by simpa using hH t) (fun t ↦ by linarith [hstep t]) N
    simp only [Finset.sum_neg_distrib, mul_neg] at hneg
    calc g - (N : ℝ)⁻¹ * (2 * Mh) = (N : ℝ)⁻¹ * ((N : ℝ) * g - 2 * Mh) := by
          rw [mul_sub, inv_mul_cancel_left₀ hNpos.ne']
      _ ≤ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, C t :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hNpos.le)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  suffices g - ε ≤ limsup (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, C t) atTop by linarith
  refine le_limsup_of_le
    ⟨Mc, eventually_map.2 (Eventually.of_forall fun N ↦ (avg_seq_bounds hMc0 hC N).2)⟩ fun b hb ↦ ?_
  obtain ⟨N, hN1, hNerr, hNb⟩ := (eventually_ge_atTop 1 |>.and
    ((eventually_inv_mul_le (by linarith : 0 ≤ 2 * Mh) hε).and hb)).exists
  exact (by linarith : g - ε ≤ g - (N : ℝ)⁻¹ * (2 * Mh)).trans ((hbound N hN1).trans hNb)
/-- **Average-cost comparison lemma**: if `c` and `h` are bounded measurable, `γ : X → U` is
measurable, and `c(x, γ(x)) + ∫ h(y) T(dy | x, γ(x)) ≤ g + h(x)` for all `x`, then `J_∞(c, T,
γ)(x) ≤ g` for every `x`. -/
theorem averageValue_le_of_bellman_ineq {c : X × U → ℝ} (T : Kernel (X × U) X) [IsMarkovKernel T]
    (hc : Measurable c) (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M) {g : ℝ} {h : X → ℝ} (hh : Measurable h)
    (hh_bdd : ∃ M : ℝ, ∀ y, |h y| ≤ M) {γ : X → U} (hγ : Measurable γ) (hineq : ∀ x, c (x, γ x) + ∫
    y, h y ∂(T (x, γ x)) ≤ g + h x) (x : X) : averageValue c T (stationaryPolicy γ hγ) x ≤ g := by
  obtain ⟨Mc, hMc⟩ := hc_bdd; obtain ⟨Mh, hMh⟩ := hh_bdd
  have hMc0 : 0 ≤ Mc := le_trans (abs_nonneg (c (x, γ x))) (hMc (x, γ x)); rw [averageValue_def]
  exact limsup_avg_le_of_telescope hMc0 (fun t ↦ abs_integral_prob_le hMc0 fun ω ↦ hMc (ω t))
    (fun t ↦ abs_integral_prob_bdd (fun ω ↦ hMh (ω t).1) (fun _ ↦ (x, γ x)))
    (fun t ↦ by
      simpa only [one_mul] using integral_trajMeasure_stationary_step_ge T hγ x t (β := 1) (a := g)
        hc ⟨Mc, hMc⟩ hh ⟨Mh, hMh⟩ fun x' ↦ by simpa only [one_mul] using hineq x')
/-- **Average-cost stationary verification lower bound**: if `g + h(x) ≤ c(x, γ(x)) + ∫ h dT` for
bounded measurable `h` and measurable `γ`, then `g ≤ J_∞(c, T, γ)(x)`. -/
theorem le_averageValue_stationary_of_bellman_le {c : X × U → ℝ} (T : Kernel (X × U) X)
    [IsMarkovKernel T] (hc : Measurable c) (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M) {g : ℝ} {h : X → ℝ}
    (hh : Measurable h) (hh_bdd : ∃ M : ℝ, ∀ y, |h y| ≤ M) {γ : X → U} (hγ : Measurable γ) (hineq :
    ∀ x, g + h x ≤ c (x, γ x) + ∫ y, h y ∂(T (x, γ x))) (x : X) : g ≤ averageValue c T
    (stationaryPolicy γ hγ) x := by
  obtain ⟨Mc, hMc⟩ := hc_bdd; obtain ⟨Mh, hMh⟩ := hh_bdd
  have hMc0 : 0 ≤ Mc := le_trans (abs_nonneg (c (x, γ x))) (hMc (x, γ x)); rw [averageValue_def]
  exact le_limsup_avg_of_telescope hMc0 (fun t ↦ abs_integral_prob_le hMc0 fun ω ↦ hMc (ω t))
    (fun t ↦ abs_integral_prob_bdd (fun ω ↦ hMh (ω t).1) (fun _ ↦ (x, γ x)))
    (fun t ↦ by
      simpa only [one_mul] using integral_trajMeasure_stationary_step_le T hγ x t (β := 1) (a := g)
        hc ⟨Mc, hMc⟩ hh ⟨Mh, hMh⟩ fun x' ↦ by simpa only [one_mul] using hineq x')
/-- **Average-cost Bellman consistency verification**: if `g + h(x) = c(x, γ(x)) + ∫ h dT` for
bounded measurable `h` and measurable stationary policy `γ`, then `J_∞(c, T, γ)(x) = g`. -/
theorem averageValue_stationary_eq_of_bellman_eq {c : X × U → ℝ} (T : Kernel (X × U) X)
    [IsMarkovKernel T] (hc : Measurable c) (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M) {g : ℝ} {h : X → ℝ}
    (hh : Measurable h) (hh_bdd : ∃ M : ℝ, ∀ y, |h y| ≤ M) {γ : X → U} (hγ : Measurable γ) (heq : ∀
    x, g + h x = c (x, γ x) + ∫ y, h y ∂(T (x, γ x))) (x : X) : averageValue c T (stationaryPolicy
    γ hγ) x = g :=
  le_antisymm (averageValue_le_of_bellman_ineq T hc hc_bdd hh hh_bdd hγ (fun y ↦ (heq y).ge) x)
    (le_averageValue_stationary_of_bellman_le T hc hc_bdd hh hh_bdd hγ (fun y ↦ (heq y).le) x)
/-- **Average-cost verification lower bound**: if `g + h(x) ≤ c(x, u) + ∫ h(y) T(dy | x, u)` for
all `(x, u)` with `h` bounded measurable, then `g ≤ J_∞(c, T, γ)(x)` for every admissible policy
`γ` and initial state `x`. -/
theorem le_averageValue_of_bellman_le {c : X × U → ℝ} (T : Kernel (X × U) X) [IsMarkovKernel T] (hc
    : Measurable c) (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M) {g : ℝ} {h : X → ℝ} (hh : Measurable h)
    (hh_bdd : ∃ M : ℝ, ∀ y, |h y| ≤ M) (hineq : ∀ x u, g + h x ≤ c (x, u) + ∫ y, h y ∂(T (x, u)))
    (γ : AdmissiblePolicy X U) (x : X) : g ≤ averageValue c T γ x := by
  obtain ⟨Mc, hMc⟩ := hc_bdd; obtain ⟨Mh, hMh⟩ := hh_bdd
  obtain ⟨u₀⟩ := Measure.nonempty_of_neZero (γ.policy0 x)
  have hMc0 : 0 ≤ Mc := le_trans (abs_nonneg (c (x, u₀))) (hMc (x, u₀)); rw [averageValue_def]
  exact le_limsup_avg_of_telescope hMc0 (fun t ↦ abs_integral_prob_le hMc0 fun ω ↦ hMc (ω t))
    (fun t ↦ abs_integral_prob_bdd (fun ω ↦ hMh (ω t).1) (fun _ ↦ (x, u₀)))
    (fun t ↦ by
      simpa only [one_mul] using integral_trajMeasure_step_le T γ x t (β := 1) (a := g)
        hc ⟨Mc, hMc⟩ hh ⟨Mh, hMh⟩ fun x' u' ↦ by simpa only [one_mul] using hineq x' u')
/-- **Average-cost verification theorem**: if `(g, h)` with bounded measurable `h` satisfies the
ACOE sub-inequality for all `(x, u)` and attains equality along a measurable stationary policy
`γ`, then `γ` is optimal and `J_∞(c, T, γ)(x) = J_∞^*(c, T)(x) = g` for all `x`. -/
theorem optAverageValue_eq_of_acoe {c : X × U → ℝ} (T : Kernel (X × U) X) [IsMarkovKernel T] (hc :
    Measurable c) (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M) {g : ℝ} {h : X → ℝ} (hh : Measurable h)
    (hh_bdd : ∃ M : ℝ, ∀ y, |h y| ≤ M) {γ : X → U} (hγ : Measurable γ) (hle : ∀ x u, g + h x ≤ c
    (x, u) + ∫ y, h y ∂(T (x, u))) (heq : ∀ x, g + h x = c (x, γ x) + ∫ y, h y ∂(T (x, γ x))) : (∀
    x, averageValue c T (stationaryPolicy γ hγ) x = g) ∧ (∀ x, optAverageValue c T x = g) := by
  have hstat := averageValue_stationary_eq_of_bellman_eq T hc hc_bdd hh hh_bdd hγ heq
  refine ⟨hstat, fun x ↦ ?_⟩
  have hlow : ∀ γ' : AdmissiblePolicy X U, g ≤ averageValue c T γ' x := fun γ' ↦
    le_averageValue_of_bellman_le T hc hc_bdd hh hh_bdd hle γ' x
  have : Nonempty (AdmissiblePolicy X U) := ⟨stationaryPolicy γ hγ⟩; rw [optAverageValue_def]
  exact le_antisymm ((ciInf_le ⟨g, forall_mem_range.2 hlow⟩ (stationaryPolicy γ hγ)).trans_eq
    (hstat x)) (le_ciInf hlow)
end VerificationAndComparison
/-! ### 2. Measurable Argmin Selection Helpers -/
section ArgminSelection
private lemma isContinuousCorrespondence_univ {X U : Type*} [TopologicalSpace X] [TopologicalSpace
    U] [CompactSpace U] [Nonempty U] : MeasureTheory.IsContinuousCorrespondence (fun _ : X ↦
    (Set.univ : Set U)) :=
  ⟨fun _ ↦ Set.univ_nonempty, fun _ ↦ isCompact_univ,
    UpperHemicontinuous.of_forall_isOpen fun _ _ _ hsub ↦ Eventually.of_forall fun _ ↦ hsub,
    lowerHemicontinuous_iff.mpr fun _ ↦
      lowerHemicontinuousAt_iff.mpr fun _ _ hne ↦ Eventually.of_forall fun _ ↦ hne⟩
private lemma neg_correspondenceSup_univ_eq_iInf {X U : Type*} [TopologicalSpace U] [CompactSpace
    U] [Nonempty U] {F : X × U → ℝ} (hslice : ∀ x, Continuous fun u : U ↦ F (x, u)) (x : X) :
    -MeasureTheory.correspondenceSup (fun _ : X ↦ (Set.univ : Set U)) (fun y u ↦ -F (y, u)) x = ⨅ u
    : U, F (x, u) := by
  have hbdd_b : BddBelow (Set.range fun u : U ↦ F (x, u)) := by
    simpa [Set.image_univ] using isCompact_univ.bddBelow_image (hslice x).continuousOn
  have hbdd_a : BddAbove ((fun u : U ↦ -F (x, u)) '' (Set.univ : Set U)) :=
    isCompact_univ.bddAbove_image (hslice x).neg.continuousOn
  rw [MeasureTheory.correspondenceSup_apply]
  refine le_antisymm (le_ciInf fun u ↦ by linarith [le_csSup hbdd_a ⟨u, mem_univ u, rfl⟩]) ?_
  have hle : sSup ((fun v : U ↦ -F (x, v)) '' Set.univ) ≤ -(⨅ u : U, F (x, u)) :=
    csSup_le (Set.univ_nonempty.image _)
      (by rintro _ ⟨u, -, rfl⟩; exact neg_le_neg (ciInf_le hbdd_b u))
  linarith
/-- For a jointly continuous objective `F : X × U → ℝ` over a nonempty compact space `U`, the
infimum value function `x ↦ ⨅ u, F (x, u)` is continuous. -/
theorem continuous_iInf_of_compactSpace {X U : Type*} [TopologicalSpace X] [TopologicalSpace U]
    [CompactSpace U] [Nonempty U] {F : X × U → ℝ} (hF : Continuous F) : Continuous fun x : X ↦ ⨅ u
    : U, F (x, u) := by
  have hslice : ∀ x, Continuous fun u : U ↦ F (x, u) := fun x ↦
    hF.comp (continuous_const.prodMk continuous_id)
  have hcont := (MeasureTheory.continuous_correspondenceSup
    (isContinuousCorrespondence_univ (X := X) (U := U)) (F := fun x u ↦ -F (x, u)) hF.neg).neg
  have heq : (fun x : X ↦ ⨅ u : U, F (x, u)) =
      fun x ↦ -MeasureTheory.correspondenceSup (fun _ : X ↦ (Set.univ : Set U))
        (fun y u ↦ -F (y, u)) x :=
    funext fun x ↦ (neg_correspondenceSup_univ_eq_iInf hslice x).symm
  exact heq ▸ hcont
/-- **Measurable argmin selection over a compact Polish action space**: for a jointly continuous
objective `F : X × U → ℝ`, there exists a Borel measurable selector `γ : X → U` attaining `F (x,
γ x) = ⨅ u, F (x, u)` for every `x`. -/
theorem exists_measurable_argmin_of_compactSpace {X U : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace U] [PolishSpace U] [CompactSpace
    U] [Nonempty U] [MeasurableSpace U] [BorelSpace U] {F : X × U → ℝ} (hF : Continuous F) : ∃ γ :
    X → U, Measurable γ ∧ ∀ x, F (x, γ x) = ⨅ u : U, F (x, u) := by
  have hslice : ∀ x, Continuous fun u : U ↦ F (x, u) := fun x ↦
    hF.comp (continuous_const.prodMk continuous_id)
  obtain ⟨γ, hγ_meas, -, -, hγ_val⟩ := MeasureTheory.exists_measurable_mem_argmaxCorrespondence
    (isContinuousCorrespondence_univ (X := X) (U := U)) (F := fun x u ↦ -F (x, u)) hF.neg
  exact ⟨γ, hγ_meas, fun x ↦ by linarith [hγ_val x, neg_correspondenceSup_univ_eq_iInf hslice x]⟩
private lemma ciInf_fin_succ {n : ℕ} (f : Fin (n + 2) → ℝ) : (⨅ i : Fin (n + 2), f i) = min (f 0)
    (⨅ j : Fin (n + 1), f j.succ) :=
  le_antisymm (le_min (ciInf_le (Set.toFinite _).bddBelow 0)
      (le_ciInf fun j ↦ ciInf_le (Set.toFinite _).bddBelow j.succ))
    (le_ciInf (Fin.cases (min_le_left _ _) fun j ↦
      (min_le_right _ _).trans (ciInf_le (Set.toFinite _).bddBelow j)))
private lemma measurable_iInf_fin_succ {X : Type*} [MeasurableSpace X] :
    ∀ {n : ℕ} {g : Fin (n + 1) → X → ℝ}, (∀ i, Measurable (g i)) →
      Measurable fun x : X ↦ ⨅ i : Fin (n + 1), g i x
  | 0, g, hg => by
    have heq : (fun x : X ↦ ⨅ i : Fin 1, g i x) = g 0 := funext fun x ↦ ciInf_unique
    exact heq ▸ hg 0
  | n + 1, g, hg => by
    have heq : (fun x : X ↦ ⨅ i : Fin (n + 2), g i x) =
        fun x ↦ min (g 0 x) (⨅ j : Fin (n + 1), g j.succ x) :=
      funext fun x ↦ ciInf_fin_succ fun i ↦ g i x
    rw [heq]; exact (hg 0).min (measurable_iInf_fin_succ fun j ↦ hg j.succ)
/-- For a finite nonempty action space `U` and an objective `F : X × U → ℝ` measurable in `x` for
each `u`, the infimum value function `x ↦ ⨅ u, F (x, u)` is measurable. -/
theorem measurable_iInf_of_fintype {X U : Type*} [MeasurableSpace X] [Finite U] [Nonempty U] {F : X
    × U → ℝ} (hF : ∀ u : U, Measurable fun x : X ↦ F (x, u)) : Measurable fun x : X ↦ ⨅ u : U, F
    (x, u) := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := U))
  let e : Fin (n + 1) ≃ U := (Fintype.equivFinOfCardEq hn).symm
  have heq : (fun x : X ↦ ⨅ u : U, F (x, u)) = fun x ↦ ⨅ i : Fin (n + 1), F (x, e i) :=
    funext fun x ↦ (e.iInf_congr fun i ↦ rfl).symm
  rw [heq]; exact measurable_iInf_fin_succ fun i ↦ hF (e i)
/-- **Measurable argmin selection over a finite action space**: for a finite nonempty action
space `U` and an objective `F : X × U → ℝ` measurable in `x` for each `u`, there exists a
measurable selector `γ : X → U` attaining `F (x, γ x) = ⨅ u, F (x, u)` for every `x`. -/
theorem exists_measurable_argmin_of_fintype {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    [Finite U] [Nonempty U] {F : X × U → ℝ} (hF : ∀ u : U, Measurable fun x : X ↦ F (x, u)) :
    ∃ γ : X → U, Measurable γ ∧ ∀ x, F (x, γ x) = ⨅ u : U, F (x, u) := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  let m : X → ℝ := fun x ↦ ⨅ u : U, F (x, u)
  have hm : Measurable m := measurable_iInf_of_fintype hF
  let e : Fin (Fintype.card U) ≃ U := (Fintype.equivFin U).symm
  let p : X → Fin (Fintype.card U) → Prop := fun x j ↦ F (x, e j) = m x
  have hex : ∀ x : X, ∃ j, p x j := fun x ↦ by
    obtain ⟨u, hu⟩ := (Set.toFinite (Set.range fun w : U ↦ F (x, w))).isClosed.csInf_mem
      (Set.range_nonempty _) (Set.toFinite _).bddBelow
    exact ⟨e.symm u, by dsimp [p]; rwa [Equiv.apply_symm_apply]⟩
  let idx : X → Fin (Fintype.card U) := fun x ↦ Fin.find (p := p x) (hex x)
  let γ : X → U := fun x ↦ e (idx x)
  have hγ_att : ∀ x : X, F (x, γ x) = m x := fun x ↦ Fin.find_spec (p := p x) (hex x)
  have hfiber : ∀ u : U, MeasurableSet {x : X | γ x = u} := fun u ↦ by
    let j : Fin (Fintype.card U) := e.symm u
    have hset : {x : X | γ x = u} = {x : X | p x j} ∩ ⋂ i < j, {x : X | ¬p x i} := by
      ext x; simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]; constructor
      · intro hγx; have hidx : idx x = j :=
          e.injective (by simpa only [γ, j, Equiv.apply_symm_apply] using hγx)
        refine ⟨?_, fun i hi ↦ Fin.find_min (p := p x) (hex x) (by change i < idx x; rwa [hidx])⟩
        have h1 := hγ_att x; rw [hγx] at h1; dsimp [p]; rwa [show e j = u from e.apply_symm_apply u]
      · rintro ⟨hj_eq, hmin⟩
        have hle : idx x ≤ j := by by_contra! hlt; exact Fin.find_min (p := p x) (hex x) hlt hj_eq
        have hge : j ≤ idx x := not_lt.1 fun hlt ↦
          hmin (idx x) hlt (Fin.find_spec (p := p x) (hex x))
        simpa only [γ, le_antisymm hle hge, j] using e.apply_symm_apply u
    rw [hset]; exact (measurableSet_eq_fun (hF (e j)) hm).inter
      (MeasurableSet.biInter (Set.toFinite _).countable fun i _ ↦
        (measurableSet_eq_fun (hF (e i)) hm).compl)
  refine ⟨γ, fun s _ ↦ ?_, hγ_att⟩
  have hpre : γ ⁻¹' s = ⋃ u ∈ Finset.univ.filter (· ∈ s), {x : X | γ x = u} := by ext x; simp
  rw [hpre]; exact Finset.measurableSet_biUnion _ fun u _ ↦ hfiber u
end ArgminSelection
/-! ### 3. Discounted Cost Optimality Equation (DCOE) -/
section DCOE
variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
/-- Discounted Bellman operator `T_β`. -/
noncomputable def bellmanOp (c : X × U → ℝ) (T : Kernel (X × U) X) (β : ℝ) (v : X → ℝ) (x : X) : ℝ
    := ⨅ u : U, (c (x, u) + β * ∫ y, v y ∂(T (x, u)))
/-- Definitional unfolding of `bellmanOp`. -/
theorem bellmanOp_def (c : X × U → ℝ) (T : Kernel (X × U) X) (β : ℝ) (v : X → ℝ) : bellmanOp c T β
    v = fun x ↦ ⨅ u : U, (c (x, u) + β * ∫ y, v y ∂(T (x, u))) := by
  funext x; rw [bellmanOp]
/-- Pointwise evaluation of `bellmanOp`. -/
@[simp]
theorem bellmanOp_apply (c : X × U → ℝ) (T : Kernel (X × U) X) (β : ℝ) (v : X → ℝ) (x : X) :
    bellmanOp c T β v x = ⨅ u : U, (c (x, u) + β * ∫ y, v y ∂(T (x, u))) := by
  rw [bellmanOp_def]
private lemma abs_bellman_term_le {c : X × U → ℝ} (T : Kernel (X × U) X) [IsMarkovKernel T] {β Mc
    Mv : ℝ} (hβ0 : 0 ≤ β) (hMv0 : 0 ≤ Mv) {v : X → ℝ} (hc : ∀ p, |c p| ≤ Mc) (hv : ∀ y, |v y| ≤ Mv)
    (x : X) (u : U) : |c (x, u) + β * ∫ y, v y ∂(T (x, u))| ≤ Mc + β * Mv :=
  (abs_add_le _ _).trans <| by
    rw [abs_mul, abs_of_nonneg hβ0]
    exact add_le_add (hc (x, u)) (mul_le_mul_of_nonneg_left (abs_integral_prob_le hMv0 hv) hβ0)
/-- Pointwise upper bound on `bellmanOp c T β v x` by any action `u`. -/
theorem bellmanOp_le {c : X × U → ℝ} (T : Kernel (X × U) X) [IsMarkovKernel T] {β : ℝ} (hβ0 : 0 ≤
    β) {v : X → ℝ} (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M) (hv_bdd : ∃ M : ℝ, ∀ y, |v y| ≤ M) (x : X) (u
    : U) : bellmanOp c T β v x ≤ c (x, u) + β * ∫ y, v y ∂(T (x, u)) := by
  obtain ⟨Mc, hMc⟩ := hc_bdd; obtain ⟨Mv, hMv⟩ := hv_bdd; rw [bellmanOp_apply]
  exact ciInf_le (bddBelow_range_of_bdd
    ⟨Mc + β * Mv, abs_bellman_term_le T hβ0 (le_trans (abs_nonneg (v x)) (hMv x)) hMc hMv x⟩) u
/-- Uniform bound preservation for `bellmanOp`. -/
theorem abs_bellmanOp_le [Nonempty U] {c : X × U → ℝ} (T : Kernel (X × U) X) [IsMarkovKernel T] {β
    Mc Mv : ℝ} (hβ0 : 0 ≤ β) (hMv0 : 0 ≤ Mv) {v : X → ℝ} (hc : ∀ p, |c p| ≤ Mc) (hv : ∀ y, |v y| ≤
    Mv) (x : X) : |bellmanOp c T β v x| ≤ Mc + β * Mv := by
  rw [bellmanOp_apply]; exact abs_ciInf_le (abs_bellman_term_le T hβ0 hMv0 hc hv x)
/-- Pointwise `β`-Lipschitz contraction bound for `bellmanOp`. -/
theorem abs_bellmanOp_sub_le [Nonempty U] {c : X × U → ℝ} (T : Kernel (X × U) X) [IsMarkovKernel T]
    {β : ℝ} (hβ0 : 0 ≤ β) (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M) {v w : X → ℝ} (hv : Measurable v)
    (hv_bdd : ∃ M : ℝ, ∀ y, |v y| ≤ M) (hw : Measurable w) (hw_bdd : ∃ M : ℝ, ∀ y, |w y| ≤ M) (x :
    X) : |bellmanOp c T β v x - bellmanOp c T β w x| ≤ β * supNorm (fun y ↦ v y - w y) := by
  obtain ⟨Mc, hMc⟩ := hc_bdd; obtain ⟨Mv, hMv⟩ := hv_bdd; obtain ⟨Mw, hMw⟩ := hw_bdd
  rw [bellmanOp_apply, bellmanOp_apply]
  refine abs_ciInf_sub_ciInf_le (bddBelow_range_of_bdd
      ⟨Mc + β * Mv, abs_bellman_term_le T hβ0 (le_trans (abs_nonneg (v x)) (hMv x)) hMc hMv x⟩)
    (bddBelow_range_of_bdd
      ⟨Mc + β * Mw, abs_bellman_term_le T hβ0 (le_trans (abs_nonneg (w x)) (hMw x)) hMc hMw x⟩)
    fun u ↦ ?_
  have hdiff : (c (x, u) + β * ∫ y, v y ∂(T (x, u))) - (c (x, u) + β * ∫ y, w y ∂(T (x, u))) =
      β * ∫ y, (v y - w y) ∂(T (x, u)) := by
    rw [integral_sub (integrable_of_bdd_meas hv ⟨Mv, hMv⟩) (integrable_of_bdd_meas hw ⟨Mw, hMw⟩)]
    ring
  rw [hdiff, abs_mul, abs_of_nonneg hβ0]
  exact mul_le_mul_of_nonneg_left (abs_integral_prob_le (supNorm_nonneg _)
      (fun y ↦ abs_le_supNorm_of_bdd (bdd_sub_of_bdd ⟨Mv, hMv⟩ ⟨Mw, hMw⟩) y)) hβ0
/-- Supremum-norm `β`-contraction bound for `bellmanOp` on bounded measurable functions. -/
theorem supNorm_bellmanOp_sub_le [Nonempty U] {c : X × U → ℝ} (T : Kernel (X × U) X)
    [IsMarkovKernel T] {β : ℝ} (hβ0 : 0 ≤ β) (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M) {v w : X → ℝ} (hv :
    Measurable v) (hv_bdd : ∃ M : ℝ, ∀ y, |v y| ≤ M) (hw : Measurable w) (hw_bdd : ∃ M : ℝ, ∀ y, |w
    y| ≤ M) : supNorm (fun x ↦ bellmanOp c T β v x - bellmanOp c T β w x) ≤ β * supNorm (fun y ↦ v
    y - w y) :=
  supNorm_le (mul_nonneg hβ0 (supNorm_nonneg _)) fun x ↦
    abs_bellmanOp_sub_le T hβ0 hc_bdd hv hv_bdd hw hw_bdd x
/-- Uniqueness of bounded measurable fixed points of `bellmanOp` for `0 ≤ β < 1`. -/
theorem bellmanOp_fixedPoint_unique [Nonempty U] {c : X × U → ℝ} (T : Kernel (X × U) X)
    [IsMarkovKernel T] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M) {v w
    : X → ℝ} (hv : Measurable v) (hv_bdd : ∃ M : ℝ, ∀ y, |v y| ≤ M) (hw : Measurable w) (hw_bdd : ∃
    M : ℝ, ∀ y, |w y| ≤ M) (hvf : ∀ x, v x = bellmanOp c T β v x) (hwf : ∀ x, w x = bellmanOp c T β
    w x) : ∀ x, v x = w x := by
  refine eq_of_supNorm_sub_le_mul (r := β) hβ1 (bdd_sub_of_bdd hv_bdd hw_bdd) ?_
  calc supNorm (fun x ↦ v x - w x) = supNorm (fun x ↦ bellmanOp c T β v x - bellmanOp c T β w x) :=
        by simp_rw [← hvf, ← hwf]
    _ ≤ β * supNorm (fun y ↦ v y - w y) := supNorm_bellmanOp_sub_le T hβ0 hc_bdd hv hv_bdd hw hw_bdd
private lemma dcoe_of_fixedPoint_argmin [Nonempty U] {c : X × U → ℝ} (T : Kernel (X × U) X)
    [IsMarkovKernel T] (hMDP : BoundedMeasurableMDP c T) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {vStar
    : X → ℝ} (hv_meas : Measurable vStar) (hv_bdd : ∃ M : ℝ, ∀ y, |vStar y| ≤ M) (hfix : ∀ x, vStar
    x = bellmanOp c T β vStar x) {γ : X → U} (hγ : Measurable γ) (hγ_att : ∀ x, c (x, γ x) + β * ∫
    y, vStar y ∂(T (x, γ x)) = ⨅ u : U, (c (x, u) + β * ∫ y, vStar y ∂(T (x, u)))) :
    optDiscountedValue c T β = vStar ∧ (∀ v : X → ℝ, Measurable v → (∃ M : ℝ, ∀ x, |v x| ≤ M) → (∀
    x, v x = bellmanOp c T β v x) → ∀ x, v x = optDiscountedValue c T β x) ∧ (∃ γ' : X → U, ∃ hγ' :
    Measurable γ', (∀ x, optDiscountedValue c T β x = c (x, γ' x) + β * ∫ y, optDiscountedValue c T
    β y ∂(T (x, γ' x))) ∧ (∀ x, discountedValue c T β (stationaryPolicy γ' hγ') x =
    optDiscountedValue c T β x)) := by
  have hva := optDiscountedValue_eq_of_bellman_eq T hβ0 hβ1 hMDP.cost_measurable hMDP.cost_bdd
    hv_meas hv_bdd hγ (fun x u ↦ (hfix x).symm ▸ bellmanOp_le T hβ0 hMDP.cost_bdd hv_bdd x u)
    (fun x ↦ by rw [hfix x, bellmanOp_apply]; exact (hγ_att x).symm)
  have hfun : optDiscountedValue c T β = vStar := funext hva.2
  exact ⟨hfun, fun v hv hvb hvfix ↦ hfun ▸ bellmanOp_fixedPoint_unique T hβ0 hβ1 hMDP.cost_bdd
    hv hvb hv_meas hv_bdd hvfix hfix,
    ⟨γ, hγ, fun x ↦ by rw [hfun, hfix x, bellmanOp_apply]; exact (hγ_att x).symm,
      fun x ↦ by rw [hva.1 x, hva.2 x]⟩⟩
section BasicRegularityDCOE
variable [TopologicalSpace X] [TopologicalSpace U] [CompactSpace U] [Nonempty U]
/-- Under `BasicRegularity`, `bellmanOp c T β` maps bounded continuous functions to continuous
functions. -/
theorem continuous_bellmanOp_of_basicRegularity {c : X × U → ℝ} {T : Kernel (X × U) X} (hreg :
    BasicRegularity c T) (β : ℝ) (v : X →ᵇ ℝ) : Continuous (bellmanOp c T β v) := by
  rw [bellmanOp_def]; exact continuous_iInf_of_compactSpace
    (hreg.cost_continuous.add (continuous_const.mul (hreg.kernel_weaklyContinuous v)))
/-- Discounted Bellman operator lifted to `X →ᵇ ℝ` under `BasicRegularity`. -/
noncomputable def bellmanOpBdd {c : X × U → ℝ} {T : Kernel (X × U) X} [IsMarkovKernel T] (hreg :
    BasicRegularity c T) {β : ℝ} (hβ0 : 0 ≤ β) (v : X →ᵇ ℝ) : X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (bellmanOp c T β v)
    (continuous_bellmanOp_of_basicRegularity hreg β v)
    (max (Classical.choose hreg.cost_bdd) 0 + β * ‖v‖)
    fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_bellmanOp_le T hβ0 (norm_nonneg v)
        (fun p ↦ (Classical.choose_spec hreg.cost_bdd p).trans (le_max_left _ _))
        (fun y ↦ by simpa [Real.norm_eq_abs] using v.norm_coe_le_norm y) x
/-- Pointwise evaluation of `bellmanOpBdd`. -/
@[simp]
theorem bellmanOpBdd_apply {c : X × U → ℝ} {T : Kernel (X × U) X} [IsMarkovKernel T] (hreg :
    BasicRegularity c T) {β : ℝ} (hβ0 : 0 ≤ β) (v : X →ᵇ ℝ) (x : X) : bellmanOpBdd hreg hβ0 v x =
    bellmanOp c T β v x := by
  rw [bellmanOpBdd]; rfl
/-- Under `BasicRegularity`, `bellmanOpBdd` is a `β`-contraction on `X →ᵇ ℝ` for `0 ≤ β < 1`. -/
theorem contractingWith_bellmanOpBdd [OpensMeasurableSpace X] {c : X × U → ℝ} {T : Kernel (X × U)
    X} [IsMarkovKernel T] (hreg : BasicRegularity c T) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ContractingWith (⟨β, hβ0⟩ : ℝ≥0) (bellmanOpBdd hreg hβ0) :=
  contractingWith_of_supNorm_le hβ0 hβ1 fun v w ↦
    supNorm_bellmanOp_sub_le T hβ0 hreg.cost_bdd v.continuous.measurable (bdd_of_bcf v)
      w.continuous.measurable (bdd_of_bcf w)
/-- The bounded continuous Banach fixed point of `bellmanOpBdd` under `BasicRegularity`. -/
noncomputable def optDiscountedValueBdd [OpensMeasurableSpace X] {c : X × U → ℝ} {T : Kernel (X ×
    U) X} [IsMarkovKernel T] (hreg : BasicRegularity c T) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) : X
    →ᵇ ℝ :=
  (contractingWith_bellmanOpBdd hreg hβ0 hβ1).fixedPoint (bellmanOpBdd hreg hβ0)
/-- Definitional unfolding of `optDiscountedValueBdd`. -/
theorem optDiscountedValueBdd_def [OpensMeasurableSpace X] {c : X × U → ℝ} {T : Kernel (X × U) X}
    [IsMarkovKernel T] (hreg : BasicRegularity c T) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    optDiscountedValueBdd hreg hβ0 hβ1 = (contractingWith_bellmanOpBdd hreg hβ0 hβ1).fixedPoint
    (bellmanOpBdd hreg hβ0) := by
  rw [optDiscountedValueBdd]
/-- **Discounted Cost Optimality Equation (DCOE) under basic regularity**: for an MDP satisfying
`BasicRegularity` with compact Polish action space `U` and `0 ≤ β < 1`, `optDiscountedValue c T
β` is bounded and continuous, is the unique bounded measurable fixed point of `bellmanOp c T β`,
and admits an optimal deterministic stationary policy attaining the DCOE pointwise. -/
theorem dcoe_basicRegularity [OpensMeasurableSpace X] [PolishSpace U] [BorelSpace U]
    [OpensMeasurableSpace (X × U)] {c : X × U → ℝ} {T : Kernel (X × U) X} [IsMarkovKernel T] (hreg
    : BasicRegularity c T) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) : Continuous (optDiscountedValue c T
    β) ∧ (∃ M : ℝ, ∀ x, |optDiscountedValue c T β x| ≤ M) ∧ (∀ x, optDiscountedValue c T β x =
    bellmanOp c T β (optDiscountedValue c T β) x) ∧ (∀ v : X → ℝ, Measurable v → (∃ M : ℝ, ∀ x, |v
    x| ≤ M) → (∀ x, v x = bellmanOp c T β v x) → ∀ x, v x = optDiscountedValue c T β x) ∧ (∃ γ : X
    → U, ∃ hγ : Measurable γ, (∀ x, optDiscountedValue c T β x = c (x, γ x) + β * ∫ y,
    optDiscountedValue c T β y ∂(T (x, γ x))) ∧ (∀ x, discountedValue c T β (stationaryPolicy γ hγ)
    x = optDiscountedValue c T β x)) := by
  have hfix_bdd : bellmanOpBdd hreg hβ0 (optDiscountedValueBdd hreg hβ0 hβ1) =
      optDiscountedValueBdd hreg hβ0 hβ1 := by
    rw [optDiscountedValueBdd_def]
    exact (contractingWith_bellmanOpBdd hreg hβ0 hβ1).fixedPoint_isFixedPt
  set vStar : X →ᵇ ℝ := optDiscountedValueBdd hreg hβ0 hβ1
  have hfix : ∀ x, vStar x = bellmanOp c T β vStar x := fun x ↦ by
    simpa only [bellmanOpBdd_apply] using (DFunLike.congr_fun hfix_bdd x).symm
  obtain ⟨γ, hγ, hγ_att⟩ := exists_measurable_argmin_of_compactSpace
    (hreg.cost_continuous.add (continuous_const.mul (hreg.kernel_weaklyContinuous vStar)))
  obtain ⟨hfun, hrest⟩ := dcoe_of_fixedPoint_argmin T hreg.toBoundedMeasurableMDP hβ0 hβ1
    vStar.continuous.measurable (bdd_of_bcf vStar) hfix hγ hγ_att
  exact ⟨hfun ▸ vStar.continuous, hfun ▸ bdd_of_bcf vStar, hfun ▸ hfix, hrest⟩
/-- Pointwise evaluation of `optDiscountedValueBdd` agrees with `optDiscountedValue`. -/
@[simp]
theorem optDiscountedValueBdd_apply [OpensMeasurableSpace X] [PolishSpace U] [BorelSpace U]
    [OpensMeasurableSpace (X × U)] {c : X × U → ℝ} {T : Kernel (X × U) X} [IsMarkovKernel T] (hreg
    : BasicRegularity c T) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (x : X) : optDiscountedValueBdd hreg
    hβ0 hβ1 x = optDiscountedValue c T β x := by
  have hfix_bdd : bellmanOpBdd hreg hβ0 (optDiscountedValueBdd hreg hβ0 hβ1) =
      optDiscountedValueBdd hreg hβ0 hβ1 := by
    rw [optDiscountedValueBdd_def]
    exact (contractingWith_bellmanOpBdd hreg hβ0 hβ1).fixedPoint_isFixedPt
  exact (dcoe_basicRegularity hreg hβ0 hβ1).2.2.2.1 (optDiscountedValueBdd hreg hβ0 hβ1)
    (optDiscountedValueBdd hreg hβ0 hβ1).continuous.measurable
    (bdd_of_bcf (optDiscountedValueBdd hreg hβ0 hβ1))
    (fun y ↦ by simpa only [bellmanOpBdd_apply] using (DFunLike.congr_fun hfix_bdd y).symm) x
end BasicRegularityDCOE
section FintypeDCOE
variable [Finite U] [Nonempty U]
/-- For a finite nonempty action space `U`, `bellmanOp c T β` preserves measurability. -/
theorem measurable_bellmanOp_of_fintype {c : X × U → ℝ} {T : Kernel (X × U) X} (β : ℝ) (hc :
    Measurable c) {v : X → ℝ} (hv : Measurable v) : Measurable (bellmanOp c T β v) := by
  rw [bellmanOp_def]
  exact measurable_iInf_of_fintype (F := fun p : X × U ↦ c p + β * ∫ y, v y ∂(T p)) fun u ↦
    (hc.comp (measurable_id.prodMk measurable_const)).add
      (measurable_const.mul (measurable_kernel_integral_const T hv u))
/-- **Discounted Cost Optimality Equation (DCOE) for finite-action bounded measurable MDPs**: for
a `BoundedMeasurableMDP` with finite nonempty action space `U` and `0 ≤ β < 1`,
`optDiscountedValue c T β` is bounded measurable, is the unique bounded measurable fixed point of
`bellmanOp c T β`, and admits an optimal deterministic stationary policy attaining the DCOE. -/
theorem dcoe_boundedMeasurable_fintype {c : X × U → ℝ} {T : Kernel (X × U) X} [IsMarkovKernel T]
    (hMDP : BoundedMeasurableMDP c T) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) : Measurable
    (optDiscountedValue c T β) ∧ (∃ M : ℝ, ∀ x, |optDiscountedValue c T β x| ≤ M) ∧ (∀ x,
    optDiscountedValue c T β x = bellmanOp c T β (optDiscountedValue c T β) x) ∧ (∀ v : X → ℝ,
    Measurable v → (∃ M : ℝ, ∀ x, |v x| ≤ M) → (∀ x, v x = bellmanOp c T β v x) → ∀ x, v x =
    optDiscountedValue c T β x) ∧ (∃ γ : X → U, ∃ hγ : Measurable γ, (∀ x, optDiscountedValue c T β
    x = c (x, γ x) + β * ∫ y, optDiscountedValue c T β y ∂(T (x, γ x))) ∧ (∀ x, discountedValue c T
    β (stationaryPolicy γ hγ) x = optDiscountedValue c T β x)) := by
  obtain ⟨Mc, hMc⟩ := hMDP.cost_bdd
  obtain ⟨hmeas, hbdd, hfix, -⟩ := banach_iterate_fixedPoint (Φ := bellmanOp c T β) hβ0 hβ1
    (fun v hv ⟨Mv, hMv⟩ ↦ ⟨measurable_bellmanOp_of_fintype β hMDP.cost_measurable hv,
      ⟨max Mc 0 + β * max Mv 0, abs_bellmanOp_le T hβ0 (le_max_right Mv 0)
        (fun p ↦ (hMc p).trans (le_max_left Mc 0))
        (fun y ↦ (hMv y).trans (le_max_left Mv 0))⟩⟩)
    (fun v w hv hvb hw hwb x ↦ abs_bellmanOp_sub_le T hβ0 hMDP.cost_bdd hv hvb hw hwb x)
  set vStar : X → ℝ := fun x ↦ limUnder atTop (fun n : ℕ ↦ (bellmanOp c T β)^[n] 0 x)
  obtain ⟨γ, hγ, hγ_att⟩ := exists_measurable_argmin_of_fintype
    (F := fun p : X × U ↦ c p + β * ∫ y, vStar y ∂(T p)) fun u ↦
      (hMDP.cost_measurable.comp (measurable_id.prodMk measurable_const)).add
        (measurable_const.mul (measurable_kernel_integral_const T hmeas u))
  obtain ⟨hfun, hrest⟩ := dcoe_of_fixedPoint_argmin T hMDP hβ0 hβ1 hmeas hbdd
    (fun x ↦ (hfix x).symm) hγ hγ_att
  exact ⟨hfun ▸ hmeas, hfun ▸ hbdd, fun x ↦ by rw [hfun, hfix x], hrest⟩
end FintypeDCOE
end DCOE
/-! ### 4. Minorized Bellman Operator, ACOE, and Properties of `h*_{c, T, ε}` -/
section MinorizedACOE
variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
private lemma isFiniteMeasure_ofReal_smul {ρ : Measure X} [IsProbabilityMeasure ρ] (ε : ℝ) :
    IsFiniteMeasure (ENNReal.ofReal ε • ρ) := by
  refine ⟨?_⟩; rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.ofReal_lt_top
/-- Under `Minorization T ρ ε` for a Markov kernel `T`, the remainder measure `T (x, u) -
ENNReal.ofReal ε • ρ` has real total mass `1 - ε`. -/
theorem minorSub_real_univ {T : Kernel (X × U) X} [IsMarkovKernel T] {ρ : Measure X} {ε : ℝ} (hmin
    : Minorization T ρ ε) (x : X) (u : U) : (T (x, u) - ENNReal.ofReal ε • ρ).real Set.univ = 1 - ε
    := by
  have : IsProbabilityMeasure ρ := hmin.rho_prob
  have : IsFiniteMeasure (ENNReal.ofReal ε • ρ) := isFiniteMeasure_ofReal_smul ε
  have : Nonempty U := ⟨u⟩
  rw [Measure.real_def, Measure.sub_apply MeasurableSet.univ (hmin.smul_le x u), measure_univ,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hmin.eps_pos.le,
    ENNReal.toReal_ofReal (sub_nonneg.2 hmin.eps_le_one)]
/-- Integral decomposition under `Minorization T ρ ε`: for any bounded measurable function `v`,
`∫ y, v y ∂(T (x, u) - ENNReal.ofReal ε • ρ) = ∫ y, v y ∂(T (x, u)) - ε * ∫ y, v y ∂ρ`. -/
theorem integral_minorSub {T : Kernel (X × U) X} [IsMarkovKernel T] {ρ : Measure X} {ε : ℝ} (hmin :
    Minorization T ρ ε) (x : X) (u : U) {v : X → ℝ} (hv : Measurable v) (hv_bdd : ∃ M : ℝ, ∀ y, |v
    y| ≤ M) : ∫ y, v y ∂(T (x, u) - ENNReal.ofReal ε • ρ) = ∫ y, v y ∂(T (x, u)) - ε * ∫ y, v y ∂ρ
    := by
  have : IsProbabilityMeasure ρ := hmin.rho_prob
  have : IsFiniteMeasure (ENNReal.ofReal ε • ρ) := isFiniteMeasure_ofReal_smul ε
  have : Nonempty U := ⟨u⟩; have hsum := integral_add_measure
    (μ := T (x, u) - ENNReal.ofReal ε • ρ) (ν := ENNReal.ofReal ε • ρ)
    (integrable_of_bdd_meas hv hv_bdd) (integrable_of_bdd_meas hv hv_bdd)
  rw [Measure.sub_add_cancel_of_le (hmin.smul_le x u), integral_smul_measure,
    ENNReal.toReal_ofReal hmin.eps_pos.le, smul_eq_mul] at hsum
  linarith
private lemma abs_minor_integral_sub_le {T : Kernel (X × U) X} [IsMarkovKernel T] {ρ : Measure X}
    {ε : ℝ} (hmin : Minorization T ρ ε) (x : X) (u : U) {v w : X → ℝ} (hv : Measurable v) (hv_bdd :
    ∃ M : ℝ, ∀ y, |v y| ≤ M) (hw : Measurable w) (hw_bdd : ∃ M : ℝ, ∀ y, |w y| ≤ M) : |(∫ y, v y
    ∂(T (x, u)) - ε * ∫ y, v y ∂ρ) -
        (∫ y, w y ∂(T (x, u)) - ε * ∫ y, w y ∂ρ)| ≤ (1 - ε) * supNorm (fun y ↦ v y - w y) := by
  have : IsProbabilityMeasure ρ := hmin.rho_prob
  rw [← integral_minorSub hmin x u hv hv_bdd, ← integral_minorSub hmin x u hw hw_bdd,
    ← integral_sub (integrable_of_bdd_meas hv hv_bdd) (integrable_of_bdd_meas hw hw_bdd)]
  set μ := T (x, u) - ENNReal.ofReal ε • ρ; have hdiff_bdd := bdd_sub_of_bdd hv_bdd hw_bdd
  calc |∫ y, (v y - w y) ∂μ| ≤ ∫ y, |v y - w y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _y, supNorm (fun z ↦ v z - w z) ∂μ :=
        integral_mono (integrable_of_bdd_meas (hv.sub hw) hdiff_bdd).abs
          (integrable_const _) (fun y ↦ abs_le_supNorm_of_bdd hdiff_bdd y)
    _ = (1 - ε) * supNorm (fun y ↦ v y - w y) := by
        rw [integral_const, smul_eq_mul, minorSub_real_univ hmin x u]
private lemma abs_minor_integral_le {T : Kernel (X × U) X} [IsMarkovKernel T] {ρ : Measure X} {ε Mv
    : ℝ} (hmin : Minorization T ρ ε) (hMv0 : 0 ≤ Mv) {v : X → ℝ} (hv : Measurable v) (hMv : ∀ y, |v
    y| ≤ Mv) (x : X) (u : U) : |∫ y, v y ∂(T (x, u)) - ε * ∫ y, v y ∂ρ| ≤ (1 - ε) * Mv := by
  have h1 := abs_minor_integral_sub_le hmin x u hv ⟨Mv, hMv⟩ (w := (0 : X → ℝ))
    measurable_const ⟨0, fun _ ↦ by simp⟩
  simp only [Pi.zero_apply, integral_zero, mul_zero, sub_zero] at h1; have : Nonempty U := ⟨u⟩
  exact h1.trans (mul_le_mul_of_nonneg_left (supNorm_le hMv0 hMv) (sub_nonneg.2 hmin.eps_le_one))
/-- Minorized Bellman operator `T_{c, T, ε}`. -/
noncomputable def minorBellmanOp (c : X × U → ℝ) (T : Kernel (X × U) X) (ρ : Measure X) (ε : ℝ) (v
    : X → ℝ) (x : X) : ℝ :=
  ⨅ u : U, (c (x, u) + (∫ y, v y ∂(T (x, u)) - ε * ∫ y, v y ∂ρ))
/-- Definitional unfolding of `minorBellmanOp`. -/
theorem minorBellmanOp_def (c : X × U → ℝ) (T : Kernel (X × U) X) (ρ : Measure X) (ε : ℝ) (v : X →
    ℝ) : minorBellmanOp c T ρ ε v = fun x ↦ ⨅ u : U, (c (x, u) + (∫ y, v y ∂(T (x, u)) - ε * ∫ y, v
    y ∂ρ)) := by
  funext x; rw [minorBellmanOp]
/-- Pointwise evaluation of `minorBellmanOp`. -/
@[simp]
theorem minorBellmanOp_apply (c : X × U → ℝ) (T : Kernel (X × U) X) (ρ : Measure X) (ε : ℝ) (v : X
    → ℝ) (x : X) : minorBellmanOp c T ρ ε v x = ⨅ u : U, (c (x, u) + (∫ y, v y ∂(T (x, u)) - ε * ∫
    y, v y ∂ρ)) := by
  rw [minorBellmanOp_def]
/-- Pulling the action-independent offset `ε * ∫ v dρ` outside the infimum in `minorBellmanOp`. -/
theorem minorBellmanOp_eq_sub [Nonempty U] {c : X × U → ℝ} (T : Kernel (X × U) X) [IsMarkovKernel
    T] (ρ : Measure X) (ε : ℝ) {v : X → ℝ} (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M) (hv_bdd : ∃ M : ℝ, ∀
    y, |v y| ≤ M) (x : X) : minorBellmanOp c T ρ ε v x = (⨅ u : U, (c (x, u) + ∫ y, v y ∂(T (x,
    u)))) - ε * ∫ y, v y ∂ρ := by
  obtain ⟨Mc, hMc⟩ := hc_bdd; obtain ⟨Mv, hMv⟩ := hv_bdd
  have h1 : ∀ u, |c (x, u) + ∫ y, v y ∂(T (x, u))| ≤ Mc + Mv := fun u ↦ (abs_add_le _ _).trans
      (add_le_add (hMc (x, u)) (abs_integral_prob_le (le_trans (abs_nonneg (v x)) (hMv x)) hMv))
  have hbdd : BddBelow (Set.range fun u : U ↦ c (x, u) + ∫ y, v y ∂(T (x, u))) :=
    bddBelow_range_of_bdd ⟨Mc + Mv, h1⟩
  have hbdd' : BddBelow (Set.range fun u : U ↦
      c (x, u) + (∫ y, v y ∂(T (x, u)) - ε * ∫ y, v y ∂ρ)) :=
    bddBelow_range_of_bdd ⟨Mc + Mv + |ε * ∫ y, v y ∂ρ|, fun u ↦ by
      rw [show c (x, u) + (∫ y, v y ∂(T (x, u)) - ε * ∫ y, v y ∂ρ) =
        (c (x, u) + ∫ y, v y ∂(T (x, u))) - ε * ∫ y, v y ∂ρ by ring]
      exact (abs_sub _ _).trans (add_le_add (h1 u) le_rfl)⟩
  rw [minorBellmanOp_apply]
  refine le_antisymm ?_ (le_ciInf fun u ↦ by linarith [ciInf_le hbdd u])
  have hle : (⨅ u : U, (c (x, u) + (∫ y, v y ∂(T (x, u)) - ε * ∫ y, v y ∂ρ))) +
      ε * ∫ y, v y ∂ρ ≤ ⨅ u : U, (c (x, u) + ∫ y, v y ∂(T (x, u))) :=
    le_ciInf fun u ↦ by linarith [ciInf_le hbdd' u]
  linarith
/-- Uniform bound preservation for `minorBellmanOp` under `Minorization`. -/
theorem abs_minorBellmanOp_le [Nonempty U] {c : X × U → ℝ} (T : Kernel (X × U) X) [IsMarkovKernel
    T] {ρ : Measure X} {ε Mc Mv : ℝ} (hmin : Minorization T ρ ε) (hMv0 : 0 ≤ Mv) {v : X → ℝ}
    (hv_meas : Measurable v) (hc : ∀ p, |c p| ≤ Mc) (hv : ∀ y, |v y| ≤ Mv) (x : X) :
    |minorBellmanOp c T ρ ε v x| ≤ Mc + (1 - ε) * Mv := by
  rw [minorBellmanOp_apply]; exact abs_ciInf_le fun u ↦
    (abs_add_le _ _).trans (add_le_add (hc (x, u)) (abs_minor_integral_le hmin hMv0 hv_meas hv x u))
/-- Pointwise `(1 - ε)`-contraction bound for `minorBellmanOp` under `Minorization`. -/
theorem abs_minorBellmanOp_sub_le [Nonempty U] {c : X × U → ℝ} (T : Kernel (X × U) X)
    [IsMarkovKernel T] {ρ : Measure X} {ε : ℝ} (hmin : Minorization T ρ ε) (hc_bdd : ∃ M : ℝ, ∀ p,
    |c p| ≤ M) {v w : X → ℝ} (hv : Measurable v) (hv_bdd : ∃ M : ℝ, ∀ y, |v y| ≤ M) (hw :
    Measurable w) (hw_bdd : ∃ M : ℝ, ∀ y, |w y| ≤ M) (x : X) : |minorBellmanOp c T ρ ε v x -
    minorBellmanOp c T ρ ε w x| ≤ (1 - ε) * supNorm (fun y ↦ v y - w y) := by
  obtain ⟨Mc, hMc⟩ := hc_bdd; obtain ⟨Mv, hMv⟩ := hv_bdd; obtain ⟨Mw, hMw⟩ := hw_bdd
  rw [minorBellmanOp_apply, minorBellmanOp_apply]
  refine abs_ciInf_sub_ciInf_le
    (bddBelow_range_of_bdd ⟨Mc + (1 - ε) * Mv, fun u ↦ (abs_add_le _ _).trans
      (add_le_add (hMc (x, u))
        (abs_minor_integral_le hmin (le_trans (abs_nonneg (v x)) (hMv x)) hv hMv x u))⟩)
    (bddBelow_range_of_bdd ⟨Mc + (1 - ε) * Mw, fun u ↦ (abs_add_le _ _).trans
      (add_le_add (hMc (x, u))
        (abs_minor_integral_le hmin (le_trans (abs_nonneg (w x)) (hMw x)) hw hMw x u))⟩) fun u ↦ ?_
  rw [show (c (x, u) + (∫ y, v y ∂(T (x, u)) - ε * ∫ y, v y ∂ρ)) -
      (c (x, u) + (∫ y, w y ∂(T (x, u)) - ε * ∫ y, w y ∂ρ)) =
      (∫ y, v y ∂(T (x, u)) - ε * ∫ y, v y ∂ρ) - (∫ y, w y ∂(T (x, u)) - ε * ∫ y, w y ∂ρ) by ring]
  exact abs_minor_integral_sub_le hmin x u hv ⟨Mv, hMv⟩ hw ⟨Mw, hMw⟩
/-- Supremum-norm `(1 - ε)`-contraction bound for `minorBellmanOp`. -/
theorem supNorm_minorBellmanOp_sub_le [Nonempty U] {c : X × U → ℝ} (T : Kernel (X × U) X)
    [IsMarkovKernel T] {ρ : Measure X} {ε : ℝ} (hmin : Minorization T ρ ε) (hc_bdd : ∃ M : ℝ, ∀ p,
    |c p| ≤ M) {v w : X → ℝ} (hv : Measurable v) (hv_bdd : ∃ M : ℝ, ∀ y, |v y| ≤ M) (hw :
    Measurable w) (hw_bdd : ∃ M : ℝ, ∀ y, |w y| ≤ M) : supNorm (fun x ↦ minorBellmanOp c T ρ ε v x
    - minorBellmanOp c T ρ ε w x) ≤ (1 - ε) * supNorm (fun y ↦ v y - w y) :=
  supNorm_le (mul_nonneg (sub_nonneg.2 hmin.eps_le_one) (supNorm_nonneg _)) fun x ↦
    abs_minorBellmanOp_sub_le T hmin hc_bdd hv hv_bdd hw hw_bdd x
/-- Uniqueness of bounded measurable fixed points of `minorBellmanOp` under `Minorization`. -/
theorem minorBellmanOp_fixedPoint_unique [Nonempty U] {c : X × U → ℝ} (T : Kernel (X × U) X)
    [IsMarkovKernel T] {ρ : Measure X} {ε : ℝ} (hmin : Minorization T ρ ε) (hc_bdd : ∃ M : ℝ, ∀ p,
    |c p| ≤ M) {v w : X → ℝ} (hv : Measurable v) (hv_bdd : ∃ M : ℝ, ∀ y, |v y| ≤ M) (hw :
    Measurable w) (hw_bdd : ∃ M : ℝ, ∀ y, |w y| ≤ M) (hvf : ∀ x, v x = minorBellmanOp c T ρ ε v x)
    (hwf : ∀ x, w x = minorBellmanOp c T ρ ε w x) : ∀ x, v x = w x := by
  refine eq_of_supNorm_sub_le_mul (r := 1 - ε) (by linarith [hmin.eps_pos])
    (bdd_sub_of_bdd hv_bdd hw_bdd) ?_
  calc supNorm (fun x ↦ v x - w x) =
        supNorm (fun x ↦ minorBellmanOp c T ρ ε v x - minorBellmanOp c T ρ ε w x) := by
          simp_rw [← hvf, ← hwf]
    _ ≤ (1 - ε) * supNorm (fun y ↦ v y - w y) :=
        supNorm_minorBellmanOp_sub_le T hmin hc_bdd hv hv_bdd hw hw_bdd
/-- Policy minorized Bellman operator `T^g_{c, T, ε}` associated with a stationary policy `g`. -/
noncomputable def policyMinorBellmanOp (c : X × U → ℝ) (T : Kernel (X × U) X) (ρ : Measure X) (ε :
    ℝ) (g : X → U) (v : X → ℝ) (x : X) : ℝ :=
  c (x, g x) + (∫ y, v y ∂(T (x, g x)) - ε * ∫ y, v y ∂ρ)
/-- Definitional unfolding of `policyMinorBellmanOp`. -/
theorem policyMinorBellmanOp_def (c : X × U → ℝ) (T : Kernel (X × U) X) (ρ : Measure X) (ε : ℝ) (g
    : X → U) (v : X → ℝ) : policyMinorBellmanOp c T ρ ε g v = fun x ↦ c (x, g x) + (∫ y, v y ∂(T
    (x, g x)) - ε * ∫ y, v y ∂ρ) := by
  funext x; rw [policyMinorBellmanOp]
/-- Pointwise evaluation of `policyMinorBellmanOp`. -/
@[simp]
theorem policyMinorBellmanOp_apply (c : X × U → ℝ) (T : Kernel (X × U) X) (ρ : Measure X) (ε : ℝ)
    (g : X → U) (v : X → ℝ) (x : X) : policyMinorBellmanOp c T ρ ε g v x = c (x, g x) + (∫ y, v y
    ∂(T (x, g x)) - ε * ∫ y, v y ∂ρ) := by
  rw [policyMinorBellmanOp_def]
/-- Supremum-norm `(1 - ε)`-contraction bound for `policyMinorBellmanOp`. -/
theorem supNorm_policyMinorBellmanOp_sub_le (c : X × U → ℝ) (T : Kernel (X × U) X) [IsMarkovKernel
    T] {ρ : Measure X} {ε : ℝ} (hmin : Minorization T ρ ε) (g : X → U) {v w : X → ℝ} (hv :
    Measurable v) (hv_bdd : ∃ M : ℝ, ∀ y, |v y| ≤ M) (hw : Measurable w) (hw_bdd : ∃ M : ℝ, ∀ y, |w
    y| ≤ M) : supNorm (fun x ↦ policyMinorBellmanOp c T ρ ε g v x - policyMinorBellmanOp c T ρ ε g
    w x) ≤ (1 - ε) * supNorm (fun y ↦ v y - w y) := by
  have : IsProbabilityMeasure ρ := hmin.rho_prob
  obtain ⟨x₀⟩ := Measure.nonempty_of_neZero ρ; have : Nonempty U := ⟨g x₀⟩
  refine supNorm_le (mul_nonneg (sub_nonneg.2 hmin.eps_le_one) (supNorm_nonneg _)) fun x ↦ ?_
  rw [show policyMinorBellmanOp c T ρ ε g v x - policyMinorBellmanOp c T ρ ε g w x =
      (∫ y, v y ∂(T (x, g x)) - ε * ∫ y, v y ∂ρ) -
        (∫ y, w y ∂(T (x, g x)) - ε * ∫ y, w y ∂ρ) by simp only [policyMinorBellmanOp_apply]; ring]
  exact abs_minor_integral_sub_le hmin x (g x) hv hv_bdd hw hw_bdd
/-- Canonical minorized relative value function `h^*_{c, T, ε}`. -/
noncomputable def minorRelValue (c : X × U → ℝ) (T : Kernel (X × U) X) (ρ : Measure X) (ε : ℝ) (x :
    X) : ℝ :=
  limUnder atTop (fun n : ℕ ↦ (minorBellmanOp c T ρ ε)^[n] 0 x)
/-- Definitional unfolding of `minorRelValue`. -/
theorem minorRelValue_def (c : X × U → ℝ) (T : Kernel (X × U) X) (ρ : Measure X) (ε : ℝ) (x : X) :
    minorRelValue c T ρ ε x = limUnder atTop (fun n : ℕ ↦ (minorBellmanOp c T ρ ε)^[n] 0 x) := by
  rw [minorRelValue]
/-- Canonical minorized relative value function `h^g_{c, T, ε}` for stationary policy `g`. -/
noncomputable def policyMinorRelValue (c : X × U → ℝ) (T : Kernel (X × U) X) (ρ : Measure X) (ε :
    ℝ) (g : X → U) (x : X) : ℝ :=
  limUnder atTop (fun n : ℕ ↦ (policyMinorBellmanOp c T ρ ε g)^[n] 0 x)
/-- Definitional unfolding of `policyMinorRelValue`. -/
theorem policyMinorRelValue_def (c : X × U → ℝ) (T : Kernel (X × U) X) (ρ : Measure X) (ε : ℝ) (g :
    X → U) (x : X) : policyMinorRelValue c T ρ ε g x = limUnder atTop (fun n : ℕ ↦
    (policyMinorBellmanOp c T ρ ε g)^[n] 0 x) := by
  rw [policyMinorRelValue]
/-- **Average-cost Bellman consistency equation** for a deterministic stationary policy `g`:
under `BoundedMeasurableMDP` and `Minorization T ρ ε`, `policyMinorRelValue c T ρ ε g` is bounded
measurable, is the unique bounded measurable fixed point of `policyMinorBellmanOp c T ρ ε g`, and
with `g_val = ε * ∫ h dρ` satisfies `g_val + h(x) = c(x, g(x)) + ∫ h(y) T(dy | x, g(x))` and
`J_∞(c, T, g)(x) = g_val` for every `x`. -/
theorem averageValue_bellman_consistency {c : X × U → ℝ} {T : Kernel (X × U) X} [IsMarkovKernel T]
    {ρ : Measure X} {ε : ℝ} (hMDP : BoundedMeasurableMDP c T) (hmin : Minorization T ρ ε) {g : X →
    U} (hg : Measurable g) : let h := policyMinorRelValue c T ρ ε g
    let gVal := ε * ∫ y, h y ∂ρ
    Measurable h ∧ (∃ M : ℝ, ∀ x, |h x| ≤ M) ∧ (∀ x, h x = policyMinorBellmanOp c T ρ ε g h x) ∧
      (∀ w : X → ℝ, Measurable w → (∃ M : ℝ, ∀ x, |w x| ≤ M) →
        (∀ x, w x = policyMinorBellmanOp c T ρ ε g w x) → ∀ x, w x = h x) ∧
      (∀ x, gVal + h x = c (x, g x) + ∫ y, h y ∂(T (x, g x))) ∧
      (∀ x, averageValue c T (stationaryPolicy g hg) x = gVal) := by
  have : IsProbabilityMeasure ρ := hmin.rho_prob
  obtain ⟨x₀⟩ := Measure.nonempty_of_neZero ρ; have : Nonempty U := ⟨g x₀⟩
  obtain ⟨Mc, hMc⟩ := hMDP.cost_bdd; obtain ⟨hmeas, hbdd, hfix, huniq⟩ := banach_iterate_fixedPoint
    (Φ := policyMinorBellmanOp c T ρ ε g)
    (sub_nonneg.2 hmin.eps_le_one) (by linarith [hmin.eps_pos])
    (fun v hv ⟨Mv, hMv⟩ ↦ ⟨by
        rw [policyMinorBellmanOp_def]
        exact (hMDP.cost_measurable.comp (measurable_id.prodMk hg)).add
          (((hv.stronglyMeasurable.integral_kernel (κ := T)).measurable.comp
            (measurable_id.prodMk hg)).sub measurable_const),
      ⟨max Mc 0 + (1 - ε) * max Mv 0, fun x ↦ by
        rw [policyMinorBellmanOp_apply]
        exact (abs_add_le _ _).trans (add_le_add ((hMc (x, g x)).trans (le_max_left Mc 0))
          (abs_minor_integral_le hmin (le_max_right Mv 0) hv
            (fun y ↦ (hMv y).trans (le_max_left Mv 0)) x (g x)))⟩⟩)
    (fun v w hv hvb hw hwb x ↦ by
      rw [show policyMinorBellmanOp c T ρ ε g v x - policyMinorBellmanOp c T ρ ε g w x =
          (∫ y, v y ∂(T (x, g x)) - ε * ∫ y, v y ∂ρ) -
            (∫ y, w y ∂(T (x, g x)) - ε * ∫ y, w y ∂ρ) by
              simp only [policyMinorBellmanOp_apply]; ring]
      exact abs_minor_integral_sub_le hmin x (g x) hv hvb hw hwb)
  have hdef : policyMinorRelValue c T ρ ε g =
      fun x ↦ limUnder atTop (fun n : ℕ ↦ (policyMinorBellmanOp c T ρ ε g)^[n] 0 x) :=
    funext (policyMinorRelValue_def c T ρ ε g)
  have hbell : ∀ x, ε * ∫ y, policyMinorRelValue c T ρ ε g y ∂ρ + policyMinorRelValue c T ρ ε g x =
      c (x, g x) + ∫ y, policyMinorRelValue c T ρ ε g y ∂(T (x, g x)) := fun x ↦ by
    have hx := hfix x; rw [← hdef, policyMinorBellmanOp_apply] at hx; linarith
  exact ⟨hdef ▸ hmeas, hdef ▸ hbdd, fun x ↦ (hdef ▸ hfix x).symm,
    fun w hw hwb hwfix ↦ hdef ▸ huniq w hw hwb fun x ↦ (hwfix x).symm, hbell,
    averageValue_stationary_eq_of_bellman_eq T hMDP.cost_measurable hMDP.cost_bdd
      (hdef ▸ hmeas) (hdef ▸ hbdd) hg hbell⟩
private lemma minoracoe_of_fixedPoint_argmin [Nonempty U] {c : X × U → ℝ} (T : Kernel (X × U) X)
    [IsMarkovKernel T] (hMDP : BoundedMeasurableMDP c T) (ρ : Measure X) (ε : ℝ) (hm : Measurable
    (minorRelValue c T ρ ε)) (hb : ∃ M : ℝ, ∀ x, |minorRelValue c T ρ ε x| ≤ M) (hfix : ∀ x,
    minorRelValue c T ρ ε x = minorBellmanOp c T ρ ε (minorRelValue c T ρ ε) x) {γ : X → U} (hγ :
    Measurable γ) (hγ_att : ∀ x, c (x, γ x) + ∫ y, minorRelValue c T ρ ε y ∂(T (x, γ x)) = ⨅ u : U,
    (c (x, u) + ∫ y, minorRelValue c T ρ ε y ∂(T (x, u)))) : let hStar := minorRelValue c T ρ ε
    let gStar := ε * ∫ y, hStar y ∂ρ
    (∀ x, gStar + hStar x = ⨅ u : U, (c (x, u) + ∫ y, hStar y ∂(T (x, u)))) ∧
      (∀ x, optAverageValue c T x = gStar) ∧
      (∃ γ' : X → U, ∃ hγ' : Measurable γ',
        (∀ x, gStar + hStar x = c (x, γ' x) + ∫ y, hStar y ∂(T (x, γ' x))) ∧
        (∀ x, averageValue c T (stationaryPolicy γ' hγ') x = gStar)) := by
  set hStar := minorRelValue c T ρ ε; set gStar := ε * ∫ y, hStar y ∂ρ
  have hacoe : ∀ x, gStar + hStar x = ⨅ u : U, (c (x, u) + ∫ y, hStar y ∂(T (x, u))) := fun x ↦ by
    have hx := hfix x; rw [minorBellmanOp_eq_sub T ρ ε hMDP.cost_bdd hb x] at hx; linarith
  have hle_all : ∀ x u, gStar + hStar x ≤ c (x, u) + ∫ y, hStar y ∂(T (x, u)) := fun x u ↦ by
    rw [hacoe x]
    simpa only [bellmanOp_apply, one_mul] using bellmanOp_le T (β := 1) zero_le_one
      hMDP.cost_bdd hb x u
  have heq_γ : ∀ x, gStar + hStar x = c (x, γ x) + ∫ y, hStar y ∂(T (x, γ x)) := fun x ↦ by
    rw [hacoe x]; exact (hγ_att x).symm
  have hva := optAverageValue_eq_of_acoe T hMDP.cost_measurable hMDP.cost_bdd hm hb hγ hle_all heq_γ
  exact ⟨hacoe, hva.2, ⟨γ, hγ, heq_γ, hva.1⟩⟩
section BasicRegularityACOE
variable [TopologicalSpace X] [TopologicalSpace U] [CompactSpace U] [Nonempty U]
/-- Under `BasicRegularity`, `minorBellmanOp c T ρ ε` maps bounded continuous functions to
continuous functions. -/
theorem continuous_minorBellmanOp_of_basicRegularity {c : X × U → ℝ} {T : Kernel (X × U) X} (hreg :
    BasicRegularity c T) (ρ : Measure X) (ε : ℝ) (v : X →ᵇ ℝ) : Continuous (minorBellmanOp c T ρ ε
    v) := by
  rw [minorBellmanOp_def]; exact continuous_iInf_of_compactSpace
    (hreg.cost_continuous.add ((hreg.kernel_weaklyContinuous v).sub continuous_const))
/-- Minorized Bellman operator lifted to `X →ᵇ ℝ` under `BasicRegularity` and `Minorization`. -/
noncomputable def minorBellmanOpBdd [OpensMeasurableSpace X] {c : X × U → ℝ} {T : Kernel (X × U) X}
    [IsMarkovKernel T] {ρ : Measure X} {ε : ℝ} (hreg : BasicRegularity c T) (hmin : Minorization T
    ρ ε) (v : X →ᵇ ℝ) : X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (minorBellmanOp c T ρ ε v)
    (continuous_minorBellmanOp_of_basicRegularity hreg ρ ε v)
    (max (Classical.choose hreg.cost_bdd) 0 + (1 - ε) * ‖v‖)
    fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_minorBellmanOp_le T hmin (norm_nonneg v) v.continuous.measurable
        (fun p ↦ (Classical.choose_spec hreg.cost_bdd p).trans (le_max_left _ _))
        (fun y ↦ by simpa [Real.norm_eq_abs] using v.norm_coe_le_norm y) x
/-- Pointwise evaluation of `minorBellmanOpBdd`. -/
@[simp]
theorem minorBellmanOpBdd_apply [OpensMeasurableSpace X] {c : X × U → ℝ} {T : Kernel (X × U) X}
    [IsMarkovKernel T] {ρ : Measure X} {ε : ℝ} (hreg : BasicRegularity c T) (hmin : Minorization T
    ρ ε) (v : X →ᵇ ℝ) (x : X) : minorBellmanOpBdd hreg hmin v x = minorBellmanOp c T ρ ε v x := by
  rw [minorBellmanOpBdd]; rfl
/-- Under `BasicRegularity` and `Minorization T ρ ε`, `minorBellmanOpBdd` is a `(1 -
ε)`-contraction on `X →ᵇ ℝ`. -/
theorem contractingWith_minorBellmanOpBdd [OpensMeasurableSpace X] {c : X × U → ℝ} {T : Kernel (X ×
    U) X} [IsMarkovKernel T] {ρ : Measure X} {ε : ℝ} (hreg : BasicRegularity c T) (hmin :
    Minorization T ρ ε) : ContractingWith (⟨1 - ε, sub_nonneg.2 hmin.eps_le_one⟩ : ℝ≥0)
    (minorBellmanOpBdd hreg hmin) :=
  contractingWith_of_supNorm_le (sub_nonneg.2 hmin.eps_le_one) (by linarith [hmin.eps_pos])
    fun v w ↦ supNorm_minorBellmanOp_sub_le T hmin hreg.cost_bdd v.continuous.measurable
      (bdd_of_bcf v) w.continuous.measurable (bdd_of_bcf w)
/-- The bounded continuous Banach fixed point of `minorBellmanOpBdd`. -/
noncomputable def minorRelValueBdd [OpensMeasurableSpace X] {c : X × U → ℝ} {T : Kernel (X × U) X}
    [IsMarkovKernel T] {ρ : Measure X} {ε : ℝ} (hreg : BasicRegularity c T) (hmin : Minorization T
    ρ ε) : X →ᵇ ℝ :=
  (contractingWith_minorBellmanOpBdd hreg hmin).fixedPoint (minorBellmanOpBdd hreg hmin)
/-- Definitional unfolding of `minorRelValueBdd`. -/
theorem minorRelValueBdd_def [OpensMeasurableSpace X] {c : X × U → ℝ} {T : Kernel (X × U) X}
    [IsMarkovKernel T] {ρ : Measure X} {ε : ℝ} (hreg : BasicRegularity c T) (hmin : Minorization T
    ρ ε) : minorRelValueBdd hreg hmin = (contractingWith_minorBellmanOpBdd hreg hmin).fixedPoint
    (minorBellmanOpBdd hreg hmin) := by
  rw [minorRelValueBdd]
private lemma iterate_minorBellmanOp_eq_bdd [OpensMeasurableSpace X] {c : X × U → ℝ} {T : Kernel (X
    × U) X} [IsMarkovKernel T] {ρ : Measure X} {ε : ℝ} (hreg : BasicRegularity c T) (hmin :
    Minorization T ρ ε) (n : ℕ) (x : X) : (minorBellmanOp c T ρ ε)^[n] 0 x = ((minorBellmanOpBdd
    hreg hmin)^[n] 0) x := by
  induction n generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', minorBellmanOpBdd_apply,
      show (minorBellmanOp c T ρ ε)^[k] 0 = ⇑((minorBellmanOpBdd hreg hmin)^[k] 0) from funext ih]
/-- Pointwise evaluation of `minorRelValueBdd` agrees with the canonical `minorRelValue`. -/
@[simp]
theorem minorRelValueBdd_apply [OpensMeasurableSpace X] {c : X × U → ℝ} {T : Kernel (X × U) X}
    [IsMarkovKernel T] {ρ : Measure X} {ε : ℝ} (hreg : BasicRegularity c T) (hmin : Minorization T
    ρ ε) (x : X) : minorRelValueBdd hreg hmin x = minorRelValue c T ρ ε x := by
  have htend_bdd : Tendsto (fun n : ℕ ↦ (minorBellmanOpBdd hreg hmin)^[n] 0) atTop
      (𝓝 (minorRelValueBdd hreg hmin)) := by
    rw [minorRelValueBdd_def]
    exact (contractingWith_minorBellmanOpBdd hreg hmin).tendsto_iterate_fixedPoint 0
  have htend_pt : Tendsto (fun n : ℕ ↦ ((minorBellmanOpBdd hreg hmin)^[n] 0) x) atTop
      (𝓝 (minorRelValueBdd hreg hmin x)) := by
    rw [Metric.tendsto_atTop] at htend_bdd ⊢
    intro δ hδ; obtain ⟨N, hN⟩ := htend_bdd δ hδ
    exact ⟨N, fun n hn ↦ (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt (hN n hn)⟩
  rw [minorRelValue_def, show (fun n : ℕ ↦ (minorBellmanOp c T ρ ε)^[n] 0 x) =
      fun n : ℕ ↦ ((minorBellmanOpBdd hreg hmin)^[n] 0) x from
      funext fun n ↦ iterate_minorBellmanOp_eq_bdd hreg hmin n x]
  exact htend_pt.limUnder_eq.symm
private lemma minorRelValue_eq_bdd [OpensMeasurableSpace X] {c : X × U → ℝ} {T : Kernel (X × U) X}
    [IsMarkovKernel T] {ρ : Measure X} {ε : ℝ} (hreg : BasicRegularity c T)
    (hmin : Minorization T ρ ε) : minorRelValue c T ρ ε = ⇑(minorRelValueBdd hreg hmin) :=
  funext fun x ↦ (minorRelValueBdd_apply hreg hmin x).symm
/-- Fixed-point and regularity properties of `minorRelValue` under `BasicRegularity` and
`Minorization`. -/
theorem minorRelValue_isFixedPt_of_basicRegularity [OpensMeasurableSpace X] {c : X × U → ℝ} {T :
    Kernel (X × U) X} [IsMarkovKernel T] {ρ : Measure X} {ε : ℝ} (hreg : BasicRegularity c T) (hmin
    : Minorization T ρ ε) : Continuous (minorRelValue c T ρ ε) ∧ (∃ M : ℝ, ∀ x, |minorRelValue c T
    ρ ε x| ≤ M) ∧ (∀ x, minorRelValue c T ρ ε x = minorBellmanOp c T ρ ε (minorRelValue c T ρ ε) x)
    ∧ (∀ v : X → ℝ, Measurable v → (∃ M : ℝ, ∀ x, |v x| ≤ M) → (∀ x, v x = minorBellmanOp c T ρ ε v
    x) → ∀ x, v x = minorRelValue c T ρ ε x) := by
  have hfix_bdd : minorBellmanOpBdd hreg hmin (minorRelValueBdd hreg hmin) =
      minorRelValueBdd hreg hmin := by
    rw [minorRelValueBdd_def]
    exact (contractingWith_minorBellmanOpBdd hreg hmin).fixedPoint_isFixedPt
  set hBdd : X →ᵇ ℝ := minorRelValueBdd hreg hmin; have hfun := minorRelValue_eq_bdd hreg hmin
  have hfix : ∀ x, minorRelValue c T ρ ε x = minorBellmanOp c T ρ ε (minorRelValue c T ρ ε) x :=
    fun x ↦ by
      rw [hfun]; simpa only [minorBellmanOpBdd_apply] using (DFunLike.congr_fun hfix_bdd x).symm
  exact ⟨hfun ▸ hBdd.continuous, hfun ▸ bdd_of_bcf hBdd, hfix, fun v hv hvb hvfix ↦
    minorBellmanOp_fixedPoint_unique T hmin hreg.cost_bdd hv hvb
      (hfun ▸ hBdd.continuous.measurable) (hfun ▸ bdd_of_bcf hBdd) hvfix hfix⟩
private lemma minorRelValue_basicRegularity_acoe_attain [OpensMeasurableSpace X] {c : X × U → ℝ}
    {T : Kernel (X × U) X} [IsMarkovKernel T] {ρ : Measure X} {ε : ℝ}
    (hreg : BasicRegularity c T) (hmin : Minorization T ρ ε) :
    let h := minorRelValue c T ρ ε
    (∀ x, ε * ∫ y, h y ∂ρ + h x = ⨅ u : U, (c (x, u) + ∫ y, h y ∂(T (x, u)))) ∧
      (∀ x, ∃ u : U, ε * ∫ y, h y ∂ρ + h x = c (x, u) + ∫ y, h y ∂(T (x, u))) := by
  obtain ⟨_, hb, hfix, -⟩ := minorRelValue_isFixedPt_of_basicRegularity hreg hmin
  set h := minorRelValue c T ρ ε
  have heq : ∀ x, ε * ∫ y, h y ∂ρ + h x = ⨅ u : U, (c (x, u) + ∫ y, h y ∂(T (x, u))) := fun x ↦ by
    have hx := hfix x; rw [minorBellmanOp_eq_sub T ρ ε hreg.cost_bdd hb x] at hx; linarith
  refine ⟨heq, fun x ↦ ?_⟩
  have hcont : Continuous fun u : U ↦ c (x, u) + ∫ y, h y ∂(T (x, u)) := by
    rw [show h = ⇑(minorRelValueBdd hreg hmin) from minorRelValue_eq_bdd hreg hmin]
    exact (hreg.cost_continuous.add
      (hreg.kernel_weaklyContinuous (minorRelValueBdd hreg hmin))).comp
      (continuous_const.prodMk continuous_id)
  obtain ⟨u, -, hu⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  refine ⟨u, ?_⟩; rw [heq x]
  have hbdd_b : BddBelow (Set.range fun u' : U ↦ c (x, u') + ∫ y, h y ∂(T (x, u'))) := by
    simpa [Set.image_univ] using isCompact_univ.bddBelow_image hcont.continuousOn
  exact le_antisymm (ciInf_le hbdd_b u) (le_ciInf fun u' ↦ hu (mem_univ u'))
/-- **Average Cost Optimality Equation (ACOE) under minorization and basic regularity**: `h^* =
minorRelValue c T ρ ε` is bounded and continuous, uniquely solves `minorBellmanOp`, solves ACOE
with `g^* = ε * ∫ h^* dρ`, satisfies `optAverageValue c T x = g^*` for all `x`, and admits an
optimal measurable stationary policy. -/
theorem minoracoe_basicRegularity [OpensMeasurableSpace X] [PolishSpace U] [BorelSpace U]
    [OpensMeasurableSpace (X × U)] {c : X × U → ℝ} {T : Kernel (X × U) X} [IsMarkovKernel T] {ρ :
    Measure X} {ε : ℝ} (hreg : BasicRegularity c T) (hmin : Minorization T ρ ε) :
    let hStar := minorRelValue c T ρ ε
    let gStar := ε * ∫ y, hStar y ∂ρ
    Continuous hStar ∧ (∃ M : ℝ, ∀ x, |hStar x| ≤ M) ∧
      (∀ x, hStar x = minorBellmanOp c T ρ ε hStar x) ∧
      (∀ v : X → ℝ, Measurable v → (∃ M : ℝ, ∀ x, |v x| ≤ M) →
        (∀ x, v x = minorBellmanOp c T ρ ε v x) → ∀ x, v x = hStar x) ∧
      (∀ x, gStar + hStar x = ⨅ u : U, (c (x, u) + ∫ y, hStar y ∂(T (x, u)))) ∧
      (∀ x, optAverageValue c T x = gStar) ∧
      (∃ γ : X → U, ∃ hγ : Measurable γ,
        (∀ x, gStar + hStar x = c (x, γ x) + ∫ y, hStar y ∂(T (x, γ x))) ∧
        (∀ x, averageValue c T (stationaryPolicy γ hγ) x = gStar)) := by
  obtain ⟨hcont, hbdd, hfix, huniq⟩ := minorRelValue_isFixedPt_of_basicRegularity hreg hmin
  have hF_cont : Continuous fun p : X × U ↦ c p + ∫ y, minorRelValue c T ρ ε y ∂(T p) := by
    rw [minorRelValue_eq_bdd hreg hmin]
    exact hreg.cost_continuous.add (hreg.kernel_weaklyContinuous (minorRelValueBdd hreg hmin))
  obtain ⟨γ, hγ, hγ_att⟩ := exists_measurable_argmin_of_compactSpace hF_cont
  exact ⟨hcont, hbdd, hfix, huniq,
    minoracoe_of_fixedPoint_argmin T hreg.toBoundedMeasurableMDP ρ ε hcont.measurable hbdd
      hfix hγ hγ_att⟩
end BasicRegularityACOE
section FintypeACOE
variable [Finite U] [Nonempty U]
/-- For a finite nonempty action space `U`, `minorBellmanOp c T ρ ε` preserves measurability. -/
theorem measurable_minorBellmanOp_of_fintype {c : X × U → ℝ} {T : Kernel (X × U) X} (ρ : Measure X)
    (ε : ℝ) (hc : Measurable c) {v : X → ℝ} (hv : Measurable v) : Measurable (minorBellmanOp c T ρ
    ε v) := by
  rw [minorBellmanOp_def]; exact measurable_iInf_of_fintype
    (F := fun p : X × U ↦ c p + (∫ y, v y ∂(T p) - ε * ∫ y, v y ∂ρ)) fun u ↦
      (hc.comp (measurable_id.prodMk measurable_const)).add
        ((measurable_kernel_integral_const T hv u).sub measurable_const)
/-- **Average Cost Optimality Equation (ACOE) for finite-action bounded measurable MDPs under
minorization**: `minorRelValue c T ρ ε` is bounded measurable, uniquely solves `minorBellmanOp`,
solves ACOE with gain `g^* = ε * ∫ h^* dρ`, satisfies `optAverageValue c T x = g^*`, and admits
an optimal measurable stationary policy. -/
theorem minoracoe_boundedMeasurable_fintype {c : X × U → ℝ} {T : Kernel (X × U) X} [IsMarkovKernel
    T] {ρ : Measure X} {ε : ℝ} (hMDP : BoundedMeasurableMDP c T) (hmin : Minorization T ρ ε) :
    let hStar := minorRelValue c T ρ ε
    let gStar := ε * ∫ y, hStar y ∂ρ
    Measurable hStar ∧ (∃ M : ℝ, ∀ x, |hStar x| ≤ M) ∧
      (∀ x, hStar x = minorBellmanOp c T ρ ε hStar x) ∧
      (∀ v : X → ℝ, Measurable v → (∃ M : ℝ, ∀ x, |v x| ≤ M) →
        (∀ x, v x = minorBellmanOp c T ρ ε v x) → ∀ x, v x = hStar x) ∧
      (∀ x, gStar + hStar x = ⨅ u : U, (c (x, u) + ∫ y, hStar y ∂(T (x, u)))) ∧
      (∀ x, optAverageValue c T x = gStar) ∧
      (∃ γ : X → U, ∃ hγ : Measurable γ,
        (∀ x, gStar + hStar x = c (x, γ x) + ∫ y, hStar y ∂(T (x, γ x))) ∧
        (∀ x, averageValue c T (stationaryPolicy γ hγ) x = gStar)) := by
  obtain ⟨Mc, hMc⟩ := hMDP.cost_bdd
  obtain ⟨hmeas, hbdd, hfix, huniq⟩ := banach_iterate_fixedPoint (Φ := minorBellmanOp c T ρ ε)
    (sub_nonneg.2 hmin.eps_le_one) (by linarith [hmin.eps_pos])
    (fun v hv ⟨Mv, hMv⟩ ↦ ⟨measurable_minorBellmanOp_of_fintype ρ ε hMDP.cost_measurable hv,
      ⟨max Mc 0 + (1 - ε) * max Mv 0, abs_minorBellmanOp_le T hmin (le_max_right Mv 0) hv
        (fun p ↦ (hMc p).trans (le_max_left Mc 0))
        (fun y ↦ (hMv y).trans (le_max_left Mv 0))⟩⟩)
    (fun v w hv hvb hw hwb x ↦ abs_minorBellmanOp_sub_le T hmin hMDP.cost_bdd hv hvb hw hwb x)
  have hdef : minorRelValue c T ρ ε =
      fun x ↦ limUnder atTop (fun n : ℕ ↦ (minorBellmanOp c T ρ ε)^[n] 0 x) :=
    funext (minorRelValue_def c T ρ ε)
  have hmeas' : Measurable (minorRelValue c T ρ ε) := hdef ▸ hmeas
  have hbdd' : ∃ M : ℝ, ∀ x, |minorRelValue c T ρ ε x| ≤ M := hdef ▸ hbdd
  have hfix' : ∀ x, minorRelValue c T ρ ε x = minorBellmanOp c T ρ ε (minorRelValue c T ρ ε) x :=
    fun x ↦ (hdef ▸ hfix x).symm
  obtain ⟨γ, hγ, hγ_att⟩ := exists_measurable_argmin_of_fintype
    (F := fun p : X × U ↦ c p + ∫ y, minorRelValue c T ρ ε y ∂(T p)) fun u ↦
      (hMDP.cost_measurable.comp (measurable_id.prodMk measurable_const)).add
        (measurable_kernel_integral_const T hmeas' u)
  exact ⟨hmeas', hbdd', hfix', fun v hv hvb hvfix ↦ hdef ▸ huniq v hv hvb fun x ↦ (hvfix x).symm,
    minoracoe_of_fixedPoint_argmin T hMDP ρ ε hmeas' hbdd' hfix' hγ hγ_att⟩
end FintypeACOE
/-! ### 5. Structural Properties of `h*_{c, T, ε}` (Lemma 2.1 / Appendix A.1) -/
section RelativeValueProperties
/-- Under `Minorization T ρ ε`, any two bounded measurable solutions `(g₁, h₁)` and `(g₂, h₂)` of
the ACOE whose pointwise infima are attained have equal gain `g₁ = g₂` and differ by a constant. -/
theorem acoe_sub_const_of_minorization {c : X × U → ℝ} {T : Kernel (X × U) X} [IsMarkovKernel T] {ρ
    : Measure X} {ε : ℝ} (hmin : Minorization T ρ ε) {g₁ g₂ : ℝ} {h₁ h₂ : X → ℝ} (hh₁ : Measurable
    h₁) (hh₁_bdd : ∃ M : ℝ, ∀ x, |h₁ x| ≤ M) (hh₂ : Measurable h₂) (hh₂_bdd : ∃ M : ℝ, ∀ x, |h₂ x|
    ≤ M) (hle₁ : ∀ x u, g₁ + h₁ x ≤ c (x, u) + ∫ y, h₁ y ∂(T (x, u))) (hle₂ : ∀ x u, g₂ + h₂ x ≤ c
    (x, u) + ∫ y, h₂ y ∂(T (x, u))) (hatt₁ : ∀ x, ∃ u : U, g₁ + h₁ x = c (x, u) + ∫ y, h₁ y ∂(T (x,
    u))) (hatt₂ : ∀ x, ∃ u : U, g₂ + h₂ x = c (x, u) + ∫ y, h₂ y ∂(T (x, u))) : g₁ = g₂ ∧ ∀ x, h₁ x
    - h₂ x = ∫ y, (h₁ y - h₂ y) ∂ρ := by
  have : IsProbabilityMeasure ρ := hmin.rho_prob; have : Nonempty X := Measure.nonempty_of_neZero ρ
  set Δ : X → ℝ := fun x ↦ h₁ x - h₂ x; have hΔ_meas : Measurable Δ := hh₁.sub hh₂
  have hΔ_bdd : ∃ M : ℝ, ∀ x, |Δ x| ≤ M := bdd_sub_of_bdd hh₁_bdd hh₂_bdd
  set m : ℝ := ⨅ z : X, Δ z; set M : ℝ := ⨆ z : X, Δ z; set I : ℝ := ∫ y, Δ y ∂ρ
  have hm_le : ∀ y, m ≤ Δ y := fun y ↦ ciInf_le (bddBelow_range_of_bdd hΔ_bdd) y
  have hle_M : ∀ y, Δ y ≤ M := fun y ↦ le_ciSup (bddAbove_range_of_bdd hΔ_bdd) y
  have hm_le_I : m ≤ I := by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const m) (integrable_of_bdd_meas (μ := ρ) hΔ_meas hΔ_bdd) hm_le
  have hI_le_M : I ≤ M := by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_of_bdd_meas (μ := ρ) hΔ_meas hΔ_bdd) (integrable_const M) hle_M
  have hlower : ∀ x : X, (1 - ε) * m + ε * I - (g₁ - g₂) ≤ Δ x := fun x ↦ by
    obtain ⟨u₁, hu₁⟩ := hatt₁ x
    have hdiff : (g₁ - g₂) + Δ x ≥ ∫ y, Δ y ∂(T (x, u₁)) := by
      rw [integral_sub (integrable_of_bdd_meas hh₁ hh₁_bdd) (integrable_of_bdd_meas hh₂ hh₂_bdd)]
      linarith [hle₂ x u₁]
    set μ := T (x, u₁) - ENNReal.ofReal ε • ρ
    have hsub_ge : (1 - ε) * m ≤ ∫ y, Δ y ∂μ := by
      have hm1 := integral_mono (integrable_const m)
        (integrable_of_bdd_meas (μ := μ) hΔ_meas hΔ_bdd) hm_le
      rwa [integral_const, smul_eq_mul, minorSub_real_univ hmin x u₁] at hm1
    linarith [integral_minorSub hmin x u₁ hΔ_meas hΔ_bdd]
  have hupper : ∀ x : X, Δ x ≤ (1 - ε) * M + ε * I - (g₁ - g₂) := fun x ↦ by
    obtain ⟨u₂, hu₂⟩ := hatt₂ x
    have hdiff : (g₁ - g₂) + Δ x ≤ ∫ y, Δ y ∂(T (x, u₂)) := by
      rw [integral_sub (integrable_of_bdd_meas hh₁ hh₁_bdd) (integrable_of_bdd_meas hh₂ hh₂_bdd)]
      linarith [hle₁ x u₂]
    set μ := T (x, u₂) - ENNReal.ofReal ε • ρ
    have hsub_le : ∫ y, Δ y ∂μ ≤ (1 - ε) * M := by
      have hm1 := integral_mono (integrable_of_bdd_meas (μ := μ) hΔ_meas hΔ_bdd)
        (integrable_const M) hle_M
      rwa [integral_const, smul_eq_mul, minorSub_real_univ hmin x u₂] at hm1
    linarith [integral_minorSub hmin x u₂ hΔ_meas hΔ_bdd]
  have hm_ineq : (1 - ε) * m + ε * I - (g₁ - g₂) ≤ m := le_ciInf hlower
  have hM_ineq : M ≤ (1 - ε) * M + ε * I - (g₁ - g₂) := ciSup_le hupper
  have hε0 : 0 < ε := hmin.eps_pos
  have hg1 : 0 ≤ ε * (I - m) := mul_nonneg hε0.le (sub_nonneg.2 hm_le_I)
  have hg2 : ε * (I - M) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε0.le (sub_nonpos.2 hI_le_M)
  have hg_eq : g₁ = g₂ := by nlinarith
  have hmI : m = I := by nlinarith
  have hMI : M = I := by nlinarith
  exact ⟨hg_eq, fun x ↦ le_antisymm ((hle_M x).trans hMI.le) (hmI.ge.trans (hm_le x))⟩
private lemma minorRelValue_sub_const_of_acoe {c : X × U → ℝ} {T : Kernel (X × U) X}
    [IsMarkovKernel T] {ρ : Measure X} {ε₁ ε₂ : ℝ} (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M) (hmin :
    Minorization T ρ ε₁) (hm₁ : Measurable (minorRelValue c T ρ ε₁)) (hb₁ : ∃ M : ℝ, ∀ x,
    |minorRelValue c T ρ ε₁ x| ≤ M) (hacoe₁ : ∀ x, ε₁ * ∫ y, minorRelValue c T ρ ε₁ y ∂ρ +
    minorRelValue c T ρ ε₁ x = ⨅ u : U, (c (x, u) + ∫ y, minorRelValue c T ρ ε₁ y ∂(T (x, u))))
    (hatt₁ : ∀ x, ∃ u : U, ε₁ * ∫ y, minorRelValue c T ρ ε₁ y ∂ρ + minorRelValue c T ρ ε₁ x = c (x,
    u) + ∫ y, minorRelValue c T ρ ε₁ y ∂(T (x, u))) (hm₂ : Measurable (minorRelValue c T ρ ε₂))
    (hb₂ : ∃ M : ℝ, ∀ x, |minorRelValue c T ρ ε₂ x| ≤ M) (hacoe₂ : ∀ x, ε₂ * ∫ y, minorRelValue c T
    ρ ε₂ y ∂ρ + minorRelValue c T ρ ε₂ x = ⨅ u : U, (c (x, u) + ∫ y, minorRelValue c T ρ ε₂ y ∂(T
    (x, u)))) (hatt₂ : ∀ x, ∃ u : U, ε₂ * ∫ y, minorRelValue c T ρ ε₂ y ∂ρ + minorRelValue c T ρ ε₂
    x = c (x, u) + ∫ y, minorRelValue c T ρ ε₂ y ∂(T (x, u))) : ∃ C : ℝ, ∀ x, minorRelValue c T ρ
    ε₁ x - minorRelValue c T ρ ε₂ x = C :=
  have hle_of : ∀ {g : ℝ} {h : X → ℝ}, (∃ M : ℝ, ∀ x, |h x| ≤ M) →
      (∀ x, g + h x = ⨅ u : U, (c (x, u) + ∫ y, h y ∂(T (x, u)))) →
      ∀ x u, g + h x ≤ c (x, u) + ∫ y, h y ∂(T (x, u)) := fun hb hac x u ↦ by
    rw [hac x]; simpa only [bellmanOp_apply, one_mul] using bellmanOp_le T zero_le_one hc_bdd hb x u
  ⟨∫ y, (minorRelValue c T ρ ε₁ y - minorRelValue c T ρ ε₂ y) ∂ρ,
    (acoe_sub_const_of_minorization hmin hm₁ hb₁ hm₂ hb₂
      (hle_of hb₁ hacoe₁) (hle_of hb₂ hacoe₂) hatt₁ hatt₂).2⟩
private lemma supNorm_le_div_of_minorBellmanOp_eq [Nonempty U] {c : X × U → ℝ} (T : Kernel (X × U)
    X) [IsMarkovKernel T] {ρ : Measure X} {ε : ℝ} (hmin : Minorization T ρ ε) (hc_bdd : ∃ M : ℝ, ∀
    p, |c p| ≤ M) {h : X → ℝ} (hh : Measurable h) (hh_bdd : ∃ M : ℝ, ∀ x, |h x| ≤ M) (hfix : ∀ x, h
    x = minorBellmanOp c T ρ ε h x) : supNorm h ≤ supNorm c / ε := by
  have h0_pt : ∀ y, |minorBellmanOp c T ρ ε 0 y| ≤ supNorm c := fun y ↦ by
    rw [minorBellmanOp_apply];
    simp only [Pi.zero_apply, integral_zero, mul_zero, sub_zero, add_zero]
    exact abs_ciInf_le fun u ↦ abs_le_supNorm_of_bdd hc_bdd (y, u)
  have hle : supNorm h ≤ (1 - ε) * supNorm h + supNorm c :=
    supNorm_le (add_nonneg (mul_nonneg (sub_nonneg.2 hmin.eps_le_one) (supNorm_nonneg _))
      (supNorm_nonneg c)) fun x ↦ by
      have hd := abs_minorBellmanOp_sub_le T hmin hc_bdd hh hh_bdd (w := (0 : X → ℝ))
        measurable_const ⟨0, fun _ ↦ by simp⟩ x
      simp only [Pi.zero_apply, sub_zero] at hd
      calc |h x| = |(minorBellmanOp c T ρ ε h x - minorBellmanOp c T ρ ε 0 x) +
              minorBellmanOp c T ρ ε 0 x| := by rw [hfix x, sub_add_cancel]
        _ ≤ (1 - ε) * supNorm h + supNorm c := (abs_add_le _ _).trans (add_le_add hd (h0_pt x))
  exact (le_div_iff₀ hmin.eps_pos).2 (by linarith)
/-- **Constancy of differences across minorization constants (`BasicRegularity`)**: if `T`
satisfies minorization with constant `ε₁` and `0 < ε₂ ≤ ε₁`, then `minorRelValue c T ρ ε₁ -
minorRelValue c T ρ ε₂` is a constant function. -/
theorem minorRelValue_sub_const [TopologicalSpace X] [OpensMeasurableSpace X] [TopologicalSpace U]
    [CompactSpace U] [Nonempty U] {c : X × U → ℝ} {T : Kernel (X × U) X} [IsMarkovKernel T] {ρ :
    Measure X} {ε₁ ε₂ : ℝ} (hreg : BasicRegularity c T) (hmin : Minorization T ρ ε₁) (hε₂ : 0 < ε₂)
    (hle : ε₂ ≤ ε₁) : ∃ C : ℝ, ∀ x, minorRelValue c T ρ ε₁ x - minorRelValue c T ρ ε₂ x = C := by
  obtain ⟨hc₁, hb₁, -, -⟩ := minorRelValue_isFixedPt_of_basicRegularity hreg hmin
  obtain ⟨hc₂, hb₂, -, -⟩ := minorRelValue_isFixedPt_of_basicRegularity hreg (hmin.mono hε₂ hle)
  obtain ⟨hacoe₁, hatt₁⟩ := minorRelValue_basicRegularity_acoe_attain hreg hmin
  obtain ⟨hacoe₂, hatt₂⟩ := minorRelValue_basicRegularity_acoe_attain hreg (hmin.mono hε₂ hle)
  exact minorRelValue_sub_const_of_acoe hreg.cost_bdd hmin
    hc₁.measurable hb₁ hacoe₁ hatt₁ hc₂.measurable hb₂ hacoe₂ hatt₂
/-- **Constancy of differences across minorization constants (finite-action
`BoundedMeasurableMDP`)**: if `T` satisfies minorization with constant `ε₁` and `0 < ε₂ ≤ ε₁`,
then `minorRelValue c T ρ ε₁ - minorRelValue c T ρ ε₂` is a constant function. -/
theorem minorRelValue_sub_const_fintype [Finite U] [Nonempty U] {c : X × U → ℝ} {T : Kernel (X × U)
    X} [IsMarkovKernel T] {ρ : Measure X} {ε₁ ε₂ : ℝ} (hMDP : BoundedMeasurableMDP c T) (hmin :
    Minorization T ρ ε₁) (hε₂ : 0 < ε₂) (hle : ε₂ ≤ ε₁) : ∃ C : ℝ, ∀ x, minorRelValue c T ρ ε₁ x -
    minorRelValue c T ρ ε₂ x = C := by
  obtain ⟨hm₁, hb₁, -, -, hacoe₁, -, ⟨γ₁, _, hγ₁, -⟩⟩ :=
    minoracoe_boundedMeasurable_fintype hMDP hmin
  obtain ⟨hm₂, hb₂, -, -, hacoe₂, -, ⟨γ₂, _, hγ₂, -⟩⟩ :=
    minoracoe_boundedMeasurable_fintype hMDP (hmin.mono hε₂ hle)
  exact minorRelValue_sub_const_of_acoe hMDP.cost_bdd hmin
    hm₁ hb₁ hacoe₁ (fun x ↦ ⟨γ₁ x, hγ₁ x⟩) hm₂ hb₂ hacoe₂ (fun x ↦ ⟨γ₂ x, hγ₂ x⟩)
private lemma lipschitzWith_iff_of_sub_const {α : Type*} [PseudoEMetricSpace α] {f g : α → ℝ} {L :
    ℝ≥0} (hC : ∃ C : ℝ, ∀ x, f x - g x = C) : LipschitzWith L g ↔ LipschitzWith L f := by
  obtain ⟨C, hC⟩ := hC; rw [show f = fun x ↦ g x + C from funext fun x ↦ by linarith [hC x]]
  exact ⟨fun h x y ↦ by simpa only [edist_add_right] using h x y,
    fun h x y ↦ by simpa only [edist_add_right] using h x y⟩
/-- **Invariance of Lipschitz regularity across minorization constants (`BasicRegularity`)**: for
any `0 < ε ≤ ε₁` and `L : ℝ≥0`, `minorRelValue c T ρ ε` is `L`-Lipschitz if and only if
`minorRelValue c T ρ ε₁` is `L`-Lipschitz. -/
theorem lipschitzWith_minorRelValue_iff [PseudoEMetricSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace U] [CompactSpace U] [Nonempty U] {c : X × U → ℝ} {T : Kernel (X × U) X}
    [IsMarkovKernel T] {ρ : Measure X} {ε ε₁ : ℝ} {L : ℝ≥0} (hreg : BasicRegularity c T) (hmin :
    Minorization T ρ ε₁) (hε0 : 0 < ε) (hε1 : ε ≤ ε₁) : LipschitzWith L (minorRelValue c T ρ ε) ↔
    LipschitzWith L (minorRelValue c T ρ ε₁) :=
  lipschitzWith_iff_of_sub_const (minorRelValue_sub_const hreg hmin hε0 hε1)
/-- **Invariance of Lipschitz regularity across minorization constants (finite-action
`BoundedMeasurableMDP`)**: for any `0 < ε ≤ ε₁` and `L : ℝ≥0`, `minorRelValue c T ρ ε` is
`L`-Lipschitz if and only if `minorRelValue c T ρ ε₁` is `L`-Lipschitz. -/
theorem lipschitzWith_minorRelValue_iff_fintype [PseudoEMetricSpace X] [Finite U] [Nonempty U] {c :
    X × U → ℝ} {T : Kernel (X × U) X} [IsMarkovKernel T] {ρ : Measure X} {ε ε₁ : ℝ} {L : ℝ≥0} (hMDP
    : BoundedMeasurableMDP c T) (hmin : Minorization T ρ ε₁) (hε0 : 0 < ε) (hε1 : ε ≤ ε₁) :
    LipschitzWith L (minorRelValue c T ρ ε) ↔ LipschitzWith L (minorRelValue c T ρ ε₁) :=
  lipschitzWith_iff_of_sub_const (minorRelValue_sub_const_fintype hMDP hmin hε0 hε1)
/-- **Supremum-norm bound for `minorRelValue` (`BasicRegularity`)**: for every `ε ∈ (0, ε₁]`,
`supNorm (minorRelValue c T ρ ε) ≤ supNorm c / ε`. -/
theorem supNorm_minorRelValue_le [TopologicalSpace X] [OpensMeasurableSpace X] [TopologicalSpace U]
    [CompactSpace U] [Nonempty U] {c : X × U → ℝ} {T : Kernel (X × U) X} [IsMarkovKernel T] {ρ :
    Measure X} {ε ε₁ : ℝ} (hreg : BasicRegularity c T) (hmin : Minorization T ρ ε₁) (hε0 : 0 < ε)
    (hε1 : ε ≤ ε₁) : supNorm (minorRelValue c T ρ ε) ≤ supNorm c / ε := by
  obtain ⟨hc, hb, hfix, -⟩ := minorRelValue_isFixedPt_of_basicRegularity hreg (hmin.mono hε0 hε1)
  exact supNorm_le_div_of_minorBellmanOp_eq T (hmin.mono hε0 hε1) hreg.cost_bdd hc.measurable hb
    hfix
/-- **Supremum-norm bound for `minorRelValue` (finite-action `BoundedMeasurableMDP`)**: for every
`ε ∈ (0, ε₁]`, `supNorm (minorRelValue c T ρ ε) ≤ supNorm c / ε`. -/
theorem supNorm_minorRelValue_le_fintype [Finite U] [Nonempty U] {c : X × U → ℝ} {T : Kernel (X ×
    U) X} [IsMarkovKernel T] {ρ : Measure X} {ε ε₁ : ℝ} (hMDP : BoundedMeasurableMDP c T) (hmin :
    Minorization T ρ ε₁) (hε0 : 0 < ε) (hε1 : ε ≤ ε₁) : supNorm (minorRelValue c T ρ ε) ≤ supNorm c
    / ε := by
  obtain ⟨hm, hb, hfix, -⟩ := minoracoe_boundedMeasurable_fintype hMDP (hmin.mono hε0 hε1)
  exact supNorm_le_div_of_minorBellmanOp_eq T (hmin.mono hε0 hε1) hMDP.cost_bdd hm hb hfix
end RelativeValueProperties
end MinorizedACOE
end Papers.arxiv_2410_14116
