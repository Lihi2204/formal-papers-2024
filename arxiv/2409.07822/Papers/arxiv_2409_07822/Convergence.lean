module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Leandros
   Tassiulas, "Over-the-Air Federated Learning via Weighted Aggregation", arXiv:2409.07822 (v1),
   https://arxiv.org/abs/2409.07822. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_07822/README.md.
-/

public import Papers.arxiv_2409_07822.Defs
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Independence.Conditional

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# WAFeL Convergence Analysis and Heterogeneity Remarks

Formalization of Section IV and Appendix A of *Over-the-Air Federated Learning via Weighted
Aggregation* (`arXiv:2409.07822v1`): local SGD recursion (`localUpdate`,
`weighted_localUpdate_sub`), orthogonality criteria (`integral_inner_eq_zero_of_condIndepFun`,
`integral_inner_grad_sub_smul_err_eq_zero`), exact one-round biased descent
(`oneRound_descent_with_bias`), exact `τ = 1` Theorem 2 and Corollary 1
(`convergenceRate_tau_one`, `fedAvg_convergenceRate_tau_one`), repaired general-`τ` bounds
(`convergenceRate_repaired`, `fedAvg_convergenceRate_repaired`), Remarks 2/3/6/7/8/9, and a joint
non-vacuity witness (`exists_joint_convergenceRate_witness`).
-/

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped ENNReal MeasureTheory ProbabilityTheory InnerProductSpace Matrix

namespace Papers.arxiv_2409_07822

public section

/-! ### Local SGD updates and algebraic trajectory identities -/

section LocalSGD

/-- Local SGD trajectory `w_{k,t,i}` starting from `w0` with step size `η` and stochastic
gradient sequence `stGrad`. -/
def localUpdate {s : ℕ} (η : ℝ) (stGrad : ℕ → EuclideanSpace ℝ (Fin s))
    (w0 : EuclideanSpace ℝ (Fin s)) : ℕ → EuclideanSpace ℝ (Fin s)
  | 0 => w0 | i + 1 => localUpdate η stGrad w0 i - η • stGrad i

/-- Base step of `localUpdate` at `i = 0`. -/
@[simp] theorem localUpdate_zero {s : ℕ} (η : ℝ) (stGrad : ℕ → EuclideanSpace ℝ (Fin s))
    (w0 : EuclideanSpace ℝ (Fin s)) : localUpdate η stGrad w0 0 = w0 := by rfl

/-- Recursive step of `localUpdate` at `i + 1`. -/
@[simp] theorem localUpdate_succ {s : ℕ} (η : ℝ) (stGrad : ℕ → EuclideanSpace ℝ (Fin s))
    (w0 : EuclideanSpace ℝ (Fin s)) (i : ℕ) :
    localUpdate η stGrad w0 (i + 1) = localUpdate η stGrad w0 i - η • stGrad i := by rfl

/-- Closed-form telescope for `localUpdate`: `w_i = w_0 - η • ∑_{j < i} stGrad j`. -/
theorem localUpdate_eq_sub_sum {s : ℕ} (η : ℝ) (stGrad : ℕ → EuclideanSpace ℝ (Fin s))
    (w0 : EuclideanSpace ℝ (Fin s)) (i : ℕ) :
    localUpdate η stGrad w0 i = w0 - η • ∑ j ∈ Finset.range i, stGrad j := by
  induction i with
  | zero => simp
  | succ i ih => rw [localUpdate_succ, ih, Finset.sum_range_succ, smul_add]; abel

/-- One-round weighted global update difference (Appendix A, eq. `(870)`). -/
theorem weighted_localUpdate_sub {K s τ : ℕ} {η : ℝ} {α : Fin K → ℝ}
    (hα : ∑ k : Fin K, α k = 1) (stGrad : Fin K → ℕ → EuclideanSpace ℝ (Fin s))
    (wG err wNext : EuclideanSpace ℝ (Fin s))
    (hw : wNext = (∑ k : Fin K, α k • localUpdate η (stGrad k) wG τ) + err) :
    wNext - wG = -(η • ∑ k : Fin K, α k • ∑ i ∈ Finset.range τ, stGrad k i) + err := by
  have hsum : ∑ k : Fin K, α k • localUpdate η (stGrad k) wG τ =
      wG - η • ∑ k : Fin K, α k • ∑ i ∈ Finset.range τ, stGrad k i := by
    simp_rw [localUpdate_eq_sub_sum, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hα,
      one_smul, smul_comm (α _), ← Finset.smul_sum]
  rw [hw, hsum]; abel

end LocalSGD

/-! ### Elementary inner-product and summation helpers -/

section AlgHelpers

private lemma sum_range_cast_eq (τ : ℕ) :
    ∑ i ∈ Finset.range τ, (i : ℝ) = (τ : ℝ) * ((τ : ℝ) - 1) / 2 := by
  cases τ with | zero => simp | succ n =>
    have h := congrArg (Nat.cast (R := ℝ)) (Finset.sum_range_id_mul_two (n + 1))
    push_cast at h; simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; linarith

private lemma norm_add_sq_le_two_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h0 : 0 ≤ ‖a - b‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real]; rw [norm_sub_sq_real] at h0; linarith

private lemma norm_sum_range_sq_le {E : Type*} [NormedAddCommGroup E]
    (τ : ℕ) (u : ℕ → E) :
    ‖∑ i ∈ Finset.range τ, u i‖ ^ 2 ≤ (τ : ℝ) * ∑ i ∈ Finset.range τ, ‖u i‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (by
    simpa [Finset.card_range] using
      sq_sum_le_card_mul_sum_sq (s := Finset.range τ) (f := fun i ↦ ‖u i‖))

private lemma norm_sum_smul_sq_le {K : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {α : Fin K → ℝ} (hα0 : ∀ k, 0 ≤ α k) (hα1 : ∑ k : Fin K, α k = 1)
    (v : Fin K → E) : ‖∑ k : Fin K, α k • v k‖ ^ 2 ≤ ∑ k : Fin K, α k * ‖v k‖ ^ 2 := by
  set m : E := ∑ k : Fin K, α k • v k
  have hnn : 0 ≤ ∑ k : Fin K, α k * ‖v k - m‖ ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hα0 k) (sq_nonneg _)
  have h_in (k : Fin K) : α k * (2 * ⟪v k, m⟫_ℝ) = 2 * ⟪α k • v k, m⟫_ℝ := by
    rw [real_inner_smul_left]; ring
  simp_rw [norm_sub_sq_real, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hα1, one_mul, h_in, ← Finset.mul_sum] at hnn
  rw [← sum_inner, real_inner_self_eq_norm_sq] at hnn; linarith

private lemma sum_range_mul_sum_range_le (τ : ℕ) {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) :
    ∑ i ∈ Finset.range τ, (i : ℝ) * ∑ j ∈ Finset.range i, a j ≤
      ((τ : ℝ) * ((τ : ℝ) - 1) / 2) * ∑ j ∈ Finset.range τ, a j :=
  (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Finset.mem_range.mp hi).le) fun j _ _ ↦ ha j)
    (Nat.cast_nonneg i)).trans_eq (by rw [← Finset.sum_mul, sum_range_cast_eq])

end AlgHelpers

/-! ### Conditional independence and conditional expectation orthogonality helpers -/

section Orthogonality

private lemma integral_mul_eq_of_indicator {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f G H : Ω → ℝ} (hf_meas : Measurable f) (hf_L2 : MemLp f 2 μ)
    (hG_L2 : MemLp G 2 μ) (hH_L2 : MemLp H 2 μ)
    (h_ind : ∀ s : Set ℝ, MeasurableSet s →
      ∫ ω, (f ⁻¹' s).indicator (1 : Ω → ℝ) ω * G ω ∂μ =
        ∫ ω, (f ⁻¹' s).indicator (1 : Ω → ℝ) ω * H ω ∂μ) :
    ∫ ω, f ω * G ω ∂μ = ∫ ω, f ω * H ω ∂μ := by
  have h_int (ψ : SimpleFunc ℝ ℝ) {K : Ω → ℝ} (hK : MemLp K 2 μ) :
      Integrable (fun ω ↦ ψ (f ω) * K ω) μ := by
    let C := Finset.sup' ψ.range ⟨ψ 0, SimpleFunc.mem_range_self ψ 0⟩ (fun y ↦ ‖y‖)
    simpa only [mul_comm, Function.comp_def] using (hK.integrable one_le_two).bdd_mul
      (ψ.measurable.comp hf_meas).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ Finset.le_sup' (fun y ↦ ‖y‖) (SimpleFunc.mem_range_self ψ (f ω)) :
        ∀ᵐ ω ∂μ, ‖(ψ ∘ f) ω‖ ≤ C)
  have h_simple (φ : SimpleFunc ℝ ℝ) : ∫ ω, φ (f ω) * G ω ∂μ = ∫ ω, φ (f ω) * H ω ∂μ := by
    induction φ using SimpleFunc.induction with
    | @const c s hs =>
      have hrw (K : Ω → ℝ) : (fun ω ↦ (SimpleFunc.piecewise s hs (.const ℝ c) (.const ℝ 0))
          (f ω) * K ω) = fun ω ↦ c * ((f ⁻¹' s).indicator (1 : Ω → ℝ) ω * K ω) :=
        funext fun ω ↦ by by_cases h : f ω ∈ s <;> simp [h]
      rw [hrw G, hrw H, integral_const_mul, integral_const_mul, h_ind s hs]
    | @add φ₁ φ₂ _ hφ₁ hφ₂ =>
      simp only [FunLike.coe_add, Pi.add_apply, add_mul]
      rw [integral_add (h_int φ₁ hG_L2) (h_int φ₂ hG_L2),
        integral_add (h_int φ₁ hH_L2) (h_int φ₂ hH_L2), hφ₁, hφ₂]
  let approx := SimpleFunc.approxOn (id : ℝ → ℝ) measurable_id Set.univ 0 (Set.mem_univ 0)
  have htend {K : Ω → ℝ} (hK : MemLp K 2 μ) :
      Tendsto (fun n ↦ ∫ ω, approx n (f ω) * K ω ∂μ) atTop (𝓝 (∫ ω, f ω * K ω ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ 2 * (‖f ω‖ * ‖K ω‖))
      (fun n ↦ ((approx n).measurable.comp hf_meas).aestronglyMeasurable.mul
        hK.aestronglyMeasurable) ((hf_L2.norm.integrable_mul hK.norm).const_mul 2)
      (fun n ↦ ae_of_all _ fun ω ↦ by
        have hle := SimpleFunc.norm_approxOn_zero_le measurable_id (Set.mem_univ 0) (f ω) n
        rw [id_eq, ← two_mul] at hle; rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans_eq (by ring))
      (ae_of_all _ fun ω ↦ (SimpleFunc.tendsto_approxOn measurable_id (Set.mem_univ (0 : ℝ))
        (subset_closure (Set.mem_univ (f ω)))).mul_const _)
  have h1 := htend hG_L2; simp_rw [h_simple] at h1; exact tendsto_nhds_unique h1 (htend hH_L2)

private lemma integral_mul_eq_zero_of_condIndepFun {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] (hm : m ≤ mΩ) {μ : Measure Ω}
    [IsFiniteMeasure μ] {f g : Ω → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_L2 : MemLp f 2 μ) (hg_L2 : MemLp g 2 μ)
    (hInd : CondIndepFun m hm f g μ) (hCond : μ[f | m] =ᵐ[μ] 0) :
    ∫ ω, f ω * g ω ∂μ = 0 := by
  have hcond_ind := (condIndepFun_iff_condExp_inter_preimage_eq_mul hf_meas hg_meas).mp hInd
  have hf_int : Integrable f μ := hf_L2.integrable one_le_two
  have h_ind_step (t : Set ℝ) (ht : MeasurableSet t) :
      ∫ ω, f ω * (g ⁻¹' t).indicator (1 : Ω → ℝ) ω ∂μ = 0 := by
    set Mt : Ω → ℝ := μ⟦g ⁻¹' t | m⟧
    have hgt_int : Integrable ((g ⁻¹' t).indicator (1 : Ω → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator (hg_meas ht)
    have hgt_L2 : MemLp ((g ⁻¹' t).indicator (1 : Ω → ℝ)) 2 μ :=
      MemLp.of_bound hgt_int.aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by by_cases h : ω ∈ g ⁻¹' t <;> simp [h])
    have hMt_bdd : ∀ᵐ ω ∂μ, ‖Mt ω‖ ≤ 1 := by
      have h0 : 0 ≤ᵐ[μ] Mt :=
        condExp_nonneg (ae_of_all _ fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
      have h1 : Mt ≤ᵐ[μ] 1 := by
        have hle := condExp_mono (m := m) hgt_int (integrable_const (1 : ℝ))
          (ae_of_all _ fun ω ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω)
        rwa [condExp_const (μ := μ) hm (1 : ℝ)] at hle
      filter_upwards [h0, h1] with ω ha hb
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [show (0 : ℝ) ≤ Mt ω from ha], hb⟩
    have h_eq := integral_mul_eq_of_indicator hf_meas hf_L2 hgt_L2
      (MemLp.of_bound (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable 1 hMt_bdd)
      fun s hs ↦ by
        have hfs : Integrable ((f ⁻¹' s).indicator (1 : Ω → ℝ)) μ :=
          (integrable_const (1 : ℝ)).indicator (hf_meas hs)
        have hmul : Integrable (fun ω ↦ (f ⁻¹' s).indicator (1 : Ω → ℝ) ω * Mt ω) μ := by
          simpa only [mul_comm] using
            hfs.bdd_mul (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable hMt_bdd
        have hlhs : ∫ ω, (f ⁻¹' s).indicator (1 : Ω → ℝ) ω *
            (g ⁻¹' t).indicator (1 : Ω → ℝ) ω ∂μ = ∫ ω, (μ⟦f ⁻¹' s | m⟧) ω * Mt ω ∂μ := by
          rw [show (fun ω ↦ (f ⁻¹' s).indicator (1 : Ω → ℝ) ω *
              (g ⁻¹' t).indicator (1 : Ω → ℝ) ω) = (f ⁻¹' s ∩ g ⁻¹' t).indicator 1 from
            funext fun ω ↦ by by_cases a : ω ∈ f ⁻¹' s <;> by_cases b : ω ∈ g ⁻¹' t <;>
              simp [a, b], ← integral_condExp (m := m) hm]
          exact integral_congr_ae (hcond_ind s t hs ht)
        rw [hlhs]; symm; rw [← integral_condExp (m := m) hm]
        exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_right
          stronglyMeasurable_condExp hmul hfs)
    have hfMt : Integrable (fun ω ↦ f ω * Mt ω) μ := by
      simpa only [mul_comm] using
        hf_int.bdd_mul (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable hMt_bdd
    rw [h_eq]; change ∫ ω, (f * Mt) ω ∂μ = 0
    rw [← integral_condExp (m := m) hm, integral_congr_ae (condExp_mul_of_stronglyMeasurable_right
      stronglyMeasurable_condExp hfMt hf_int), integral_congr_ae
      (by filter_upwards [hCond] with ω hω; simp [Pi.mul_apply, hω] :
        (fun ω ↦ (μ[f | m] * Mt) ω) =ᵐ[μ] 0)]; simp
  rw [show (fun ω ↦ f ω * g ω) = fun ω ↦ g ω * f ω from funext fun _ ↦ mul_comm _ _,
    integral_mul_eq_of_indicator hg_meas hg_L2 hf_L2 MemLp.zero fun t ht ↦ by
      simp only [Pi.zero_apply, mul_zero, integral_zero]
      rw [show (fun ω ↦ (g ⁻¹' t).indicator (1 : Ω → ℝ) ω * f ω) =
        fun ω ↦ f ω * (g ⁻¹' t).indicator (1 : Ω → ℝ) ω from funext fun _ ↦ mul_comm _ _,
        h_ind_step t ht]]; simp

/-- Conditional independence given a sub-`σ`-algebra `m` plus zero conditional expectation
`μ[X | m] =ᵐ[μ] 0` implies `L²` inner-product orthogonality `∫ ω, ⟪X ω, Y ω⟫_ℝ ∂μ = 0`. -/
theorem integral_inner_eq_zero_of_condIndepFun {s : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] (hm : m ≤ mΩ) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → EuclideanSpace ℝ (Fin s)} (hX_meas : Measurable X)
    (hY_meas : Measurable Y) (hX_L2 : MemLp X 2 μ) (hY_L2 : MemLp Y 2 μ)
    (hInd : CondIndepFun m hm X Y μ) (hCond : μ[X | m] =ᵐ[μ] 0) :
    ∫ ω, ⟪X ω, Y ω⟫_ℝ ∂μ = 0 := by
  let proj : Fin s → EuclideanSpace ℝ (Fin s) →L[ℝ] ℝ := fun a ↦ EuclideanSpace.proj a
  have hcoord (a : Fin s) : ∫ ω, X ω a * Y ω a ∂μ = 0 := by
    have hCond_a : μ[fun ω ↦ X ω a | m] =ᵐ[μ] 0 := by
      have hcomm := (proj a).comp_condExp_comm (m := m) (hX_L2.integrable one_le_two)
      change μ[fun ω ↦ (proj a) (X ω) | m] =ᵐ[μ] 0
      filter_upwards [hcomm, hCond] with ω hc h0
      simp only [Function.comp_def, Pi.zero_apply] at hc h0 ⊢; rw [← hc, h0, map_zero]
    exact integral_mul_eq_zero_of_condIndepFun hm ((proj a).continuous.measurable.comp hX_meas)
      ((proj a).continuous.measurable.comp hY_meas) ((proj a).comp_memLp' hX_L2)
      ((proj a).comp_memLp' hY_L2)
      (hInd.comp (proj a).continuous.measurable (proj a).continuous.measurable) hCond_a
  have hint (a : Fin s) : Integrable (fun ω ↦ X ω a * Y ω a) μ :=
    ((proj a).comp_memLp' hX_L2).integrable_mul ((proj a).comp_memLp' hY_L2)
  rw [show (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) = fun ω ↦ ∑ a : Fin s, X ω a * Y ω a from
    funext fun ω ↦ by simp [PiLp.inner_apply, mul_comm],
    integral_finsetSum Finset.univ fun a _ ↦ hint a]
  simp [hcoord]

/-- Orthogonality of `err` against `gradF (wG ω) - (L * η) • gSum` derived from `μ[err | m] =ᵐ[μ] 0`
for any sub-`σ`-algebra `m ≤ mΩ` making `wG` and `stGrad k i` (`i < τ`) strongly measurable. -/
theorem integral_inner_grad_sub_smul_err_eq_zero {K s τ : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (hm : m ≤ mΩ) {μ : Measure Ω} [IsProbabilityMeasure μ] {L η : ℝ}
    {F : EuclideanSpace ℝ (Fin s) → ℝ} {gradF : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s)}
    (hLip : TauCeti.HasLipschitzGrad L F gradF) {wG err : Ω → EuclideanSpace ℝ (Fin s)}
    {stGrad : Fin K → ℕ → Ω → EuclideanSpace ℝ (Fin s)} (α : Fin K → ℝ)
    (hwG_meas : StronglyMeasurable[m] wG)
    (hst_meas : ∀ k : Fin K, ∀ i < τ, StronglyMeasurable[m] (stGrad k i))
    (hwG_L2 : MemLp (fun ω ↦ gradF (wG ω)) 2 μ)
    (hst_L2 : ∀ k : Fin K, ∀ i < τ, MemLp (stGrad k i) 2 μ)
    (herr_L2 : MemLp err 2 μ) (herr_cond : μ[err | m] =ᵐ[μ] 0) :
    ∫ ω, ⟪gradF (wG ω) - (L * η) •
        ∑ k : Fin K, α k • ∑ i ∈ Finset.range τ, stGrad k i ω, err ω⟫_ℝ ∂μ = 0 := by
  let X : Ω → EuclideanSpace ℝ (Fin s) := fun ω ↦
    gradF (wG ω) - (L * η) • ∑ k : Fin K, α k • ∑ i ∈ Finset.range τ, stGrad k i ω
  have hX_meas : StronglyMeasurable[m] X :=
    (hLip.continuous_grad.comp_stronglyMeasurable hwG_meas).sub <| by
      rw [show (fun ω ↦ (L * η) • ∑ k : Fin K, α k • ∑ i ∈ Finset.range τ, stGrad k i ω) =
          (L * η) • ∑ k : Fin K, (α k) • ∑ i ∈ Finset.range τ, stGrad k i by
        ext ω; simp [Finset.sum_apply]]
      exact (Finset.stronglyMeasurable_sum Finset.univ fun k _ ↦
        (Finset.stronglyMeasurable_sum (Finset.range τ) fun i hi ↦
          hst_meas k i (Finset.mem_range.mp hi)).const_smul (α k)).const_smul (L * η)
  have hX_L2 : MemLp X 2 μ := hwG_L2.sub ((memLp_finsetSum Finset.univ fun k _ ↦
    (memLp_finsetSum (Finset.range τ) fun i hi ↦
      hst_L2 k i (Finset.mem_range.mp hi)).const_smul (α k)).const_smul (L * η))
  have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hX_meas
    (memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hX_L2 herr_L2))
    (herr_L2.integrable one_le_two)
  have hzero : μ[fun ω ↦ ⟪X ω, err ω⟫_ℝ | m] =ᵐ[μ] 0 := by
    change μ[fun ω ↦ (innerSL ℝ) (X ω) (err ω) | m] =ᵐ[μ] 0
    filter_upwards [hpull, herr_cond] with ω hp hz
    simp only [Pi.zero_apply] at hz ⊢; rw [hp, hz, map_zero]
  change ∫ ω, ⟪X ω, err ω⟫_ℝ ∂μ = 0
  rw [← integral_condExp (m := m) hm, integral_congr_ae hzero]; simp

end Orthogonality

/-! ### One-round descent and `T`-round convergence rate bounds -/

section ConvergenceRates

private lemma memLp_inner_integrable {s : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Ω → EuclideanSpace ℝ (Fin s)} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) μ :=
  memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hu hv)

private lemma memLp_weighted_sum {K s τ : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (α : Fin K → ℝ) {f : Fin K → ℕ → Ω → EuclideanSpace ℝ (Fin s)}
    (hf : ∀ k, ∀ i < τ, MemLp (f k i) 2 μ) :
    MemLp (fun ω ↦ ∑ k : Fin K, α k • ∑ i ∈ Finset.range τ, f k i ω) 2 μ :=
  memLp_finsetSum Finset.univ fun k _ ↦
    (memLp_finsetSum (Finset.range τ) fun i hi ↦ hf k i (Finset.mem_range.mp hi)).const_smul (α k)

private lemma stronglyMeasurable_memLp_localUpdate {s τ : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {L η : ℝ} {F : EuclideanSpace ℝ (Fin s) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s)}
    (hLip : TauCeti.HasLipschitzGrad L F gradF) {𝒢 : Filtration ℕ mΩ}
    {wG : Ω → EuclideanSpace ℝ (Fin s)} {stGrad : ℕ → Ω → EuclideanSpace ℝ (Fin s)}
    (hwG_meas : StronglyMeasurable[𝒢 0] wG) (hwG_L2 : MemLp (fun ω ↦ gradF (wG ω)) 2 μ)
    (hmd : IsMartingaleDifference
      (fun i ω ↦ stGrad i ω - gradF (localUpdate η (fun j ↦ stGrad j ω) (wG ω) i)) 𝒢 μ)
    (hδ_L2 : ∀ i < τ,
      MemLp (fun ω ↦ stGrad i ω - gradF (localUpdate η (fun j ↦ stGrad j ω) (wG ω) i)) 2 μ) :
    (∀ i < τ, MemLp (fun ω ↦ gradF (localUpdate η (fun j ↦ stGrad j ω) (wG ω) i)) 2 μ) ∧
    (∀ i < τ, MemLp (stGrad i) 2 μ) := by
  let wL (i : ℕ) (ω : Ω) := localUpdate η (fun j ↦ stGrad j ω) (wG ω) i
  have hmeas (i : ℕ) : StronglyMeasurable[𝒢 i] (wL i) := by
    induction i with
    | zero => exact hwG_meas
    | succ i ih =>
      have hst' : StronglyMeasurable[𝒢 (i + 1)] (stGrad i) := by
        rw [show stGrad i = fun ω ↦ (stGrad i ω - gradF (wL i ω)) + gradF (wL i ω) from
          funext fun ω ↦ (sub_add_cancel _ _).symm]
        exact (hmd.stronglyMeasurable_succ i).add
          ((hLip.continuous_grad.comp_stronglyMeasurable ih).mono (𝒢.mono (Nat.le_succ i)))
      rw [show wL (i + 1) = fun ω ↦ wL i ω - η • stGrad i ω from
        funext fun ω ↦ localUpdate_succ _ _ _ _]
      exact (ih.mono (𝒢.mono (Nat.le_succ i))).sub (hst'.const_smul η)
  have hst_of (i : ℕ) (hgi : MemLp (fun ω ↦ gradF (wL i ω)) 2 μ) (hi : i < τ) :
      MemLp (stGrad i) 2 μ :=
    (show stGrad i = fun ω ↦ gradF (wL i ω) + (stGrad i ω - gradF (wL i ω)) from
      funext fun ω ↦ (add_sub_cancel _ _).symm) ▸ hgi.add (hδ_L2 i hi)
  have hgrad_L2 (i : ℕ) (hi : i < τ) : MemLp (fun ω ↦ gradF (wL i ω)) 2 μ := by
    induction i with
    | zero => exact hwG_L2
    | succ i ih =>
      have hi' := Nat.lt_of_succ_lt hi; have hgi := ih hi'
      refine MemLp.mono' (hgi.norm.add ((hst_of i hgi hi').norm.const_mul (L * |η|)))
        ((hLip.continuous_grad.comp_stronglyMeasurable (hmeas (i + 1))).mono
          (𝒢.le (i + 1))).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      have hlip := hLip.lipschitz (wL (i + 1) ω) (wL i ω)
      rw [show wL (i + 1) ω - wL i ω = -(η • stGrad i ω) by
        dsimp [wL]; rw [localUpdate_succ]; abel,
        norm_neg, norm_smul, Real.norm_eq_abs, ← mul_assoc] at hlip
      simp only [Pi.add_apply]
      calc ‖gradF (wL (i + 1) ω)‖
          = ‖gradF (wL i ω) + (gradF (wL (i + 1) ω) - gradF (wL i ω))‖ := by rw [add_sub_cancel]
        _ ≤ ‖gradF (wL i ω)‖ + ‖gradF (wL (i + 1) ω) - gradF (wL i ω)‖ := norm_add_le _ _
        _ ≤ _ := add_le_add le_rfl hlip
  exact ⟨hgrad_L2, fun i hi ↦ hst_of i (hgrad_L2 i hi) hi⟩

private lemma integral_norm_noiseSum_sq_eq {s τ : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {𝒢 : Filtration ℕ mΩ}
    {δ : ℕ → Ω → EuclideanSpace ℝ (Fin s)} (hmd : IsMartingaleDifference δ 𝒢 μ)
    (hδ_L2 : ∀ i < τ, MemLp (δ i) 2 μ) {m : ℕ} (hm : m ≤ τ) :
    ∫ ω, ‖∑ i ∈ Finset.range m, δ i ω‖ ^ 2 ∂μ = ∑ i ∈ Finset.range m, ∫ ω, ‖δ i ω‖ ^ 2 ∂μ := by
  let δT (i : ℕ) (ω : Ω) := if i < τ then δ i ω else 0
  have h0 {i : ℕ} (hi : ¬i < τ) : δT i = 0 :=
    funext fun ω ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi
  have hmdT : IsMartingaleDifference δT 𝒢 μ := isMartingaleDifference_iff.mpr
    ⟨fun i ↦ if hi : i < τ then by simpa [δT, hi] using hmd.stronglyMeasurable_succ i
      else by rw [h0 hi]; exact stronglyMeasurable_zero,
     fun i ↦ if hi : i < τ then by simpa [δT, hi] using hmd.integrable i else by simp [δT, hi],
     fun i ↦ if hi : i < τ then by simpa [δT, hi] using hmd.condExp_ae_eq_zero i
      else by rw [h0 hi, condExp_zero]⟩
  have hpyth := hmdT.integral_norm_martingaleSum_sq_eq
    (fun i ↦ if hi : i < τ then by simpa [δT, hi] using hδ_L2 i hi else by simp [δT, hi]) m
  have hit : ∀ i ∈ Finset.range m, δT i = δ i := fun i hi ↦ funext fun ω ↦
    ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_lt_of_le (Finset.mem_range.mp hi) hm) h
  have hsum_eq (ω : Ω) : martingaleSum δT m ω = ∑ i ∈ Finset.range m, δ i ω := by
    rw [martingaleSum_def]; exact Finset.sum_congr rfl fun i hi ↦ congrFun (hit i hi) ω
  simp_rw [hsum_eq] at hpyth
  exact hpyth.trans (Finset.sum_congr rfl fun i hi ↦ by simp_rw [congrFun (hit i hi)])

private lemma integral_norm_weighted_noiseSum_sq_le {K s τ : ℕ} {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {𝒢 : Fin K → Filtration ℕ mΩ}
    {σg : ℝ} {B : Fin K → ℕ} (α : Fin K → ℝ) {δ : Fin K → ℕ → Ω → EuclideanSpace ℝ (Fin s)}
    (hmd : ∀ k, IsMartingaleDifference (δ k) (𝒢 k) μ)
    (hδ_L2 : ∀ k, ∀ i < τ, MemLp (δ k i) 2 μ)
    (hδ_orth : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ i₁ < τ, ∀ i₂ < τ, ∫ ω, ⟪δ k₁ i₁ ω, δ k₂ i₂ ω⟫_ℝ ∂μ = 0)
    (hδ_var : ∀ k, ∀ i < τ, ∫ ω, ‖δ k i ω‖ ^ 2 ∂μ ≤ σg ^ 2 / (B k : ℝ)) :
    ∫ ω, ‖∑ k : Fin K, α k • ∑ i ∈ Finset.range τ, δ k i ω‖ ^ 2 ∂μ ≤
      σg ^ 2 * (τ : ℝ) * (α ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ α)) := by
  let S (k : Fin K) (ω : Ω) := α k • ∑ i ∈ Finset.range τ, δ k i ω
  have hS_L2 (k : Fin K) : MemLp (S k) 2 μ :=
    (memLp_finsetSum (Finset.range τ) fun i hi ↦
      hδ_L2 k i (Finset.mem_range.mp hi)).const_smul (α k)
  have hInt (k₁ k₂ : Fin K) : Integrable (fun ω ↦ ⟪S k₁ ω, S k₂ ω⟫_ℝ) μ :=
    memLp_inner_integrable (hS_L2 k₁) (hS_L2 k₂)
  have hcross (k₁ k₂ : Fin K) (hne : k₁ ≠ k₂) : ∫ ω, ⟪S k₁ ω, S k₂ ω⟫_ℝ ∂μ = 0 := by
    have hpt : (fun ω ↦ ⟪S k₁ ω, S k₂ ω⟫_ℝ) = fun ω ↦ ∑ i₁ ∈ Finset.range τ,
        ∑ i₂ ∈ Finset.range τ, (α k₁ * α k₂) * ⟪δ k₁ i₁ ω, δ k₂ i₂ ω⟫_ℝ := funext fun ω ↦ by
      dsimp only [S]
      rw [real_inner_smul_left, real_inner_smul_right, sum_inner]
      simp_rw [inner_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hI2 (i₁ : ℕ) (hi₁ : i₁ ∈ Finset.range τ) (i₂ : ℕ) (hi₂ : i₂ ∈ Finset.range τ) :
        Integrable (fun ω ↦ (α k₁ * α k₂) * ⟪δ k₁ i₁ ω, δ k₂ i₂ ω⟫_ℝ) μ :=
      (memLp_inner_integrable (hδ_L2 k₁ i₁ (Finset.mem_range.mp hi₁))
        (hδ_L2 k₂ i₂ (Finset.mem_range.mp hi₂))).const_mul _
    rw [hpt, integral_finsetSum _ fun i₁ hi₁ ↦ integrable_finsetSum _ (hI2 i₁ hi₁)]
    exact Finset.sum_eq_zero fun i₁ hi₁ ↦ (integral_finsetSum _ (hI2 i₁ hi₁)).trans <|
      Finset.sum_eq_zero fun i₂ hi₂ ↦ by
        rw [integral_const_mul, hδ_orth k₁ k₂ hne _ (Finset.mem_range.mp hi₁) _
          (Finset.mem_range.mp hi₂), mul_zero]
  rw [show (fun ω ↦ ‖∑ k : Fin K, S k ω‖ ^ 2) = fun ω ↦ ∑ k₁ : Fin K, ∑ k₂ : Fin K,
      ⟪S k₁ ω, S k₂ ω⟫_ℝ from funext fun ω ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]; simp_rw [inner_sum],
    integral_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun k₂ _ ↦ hInt k₁ k₂]
  have hdiag : (∑ k₁ : Fin K, ∫ ω, ∑ k₂ : Fin K, ⟪S k₁ ω, S k₂ ω⟫_ℝ ∂μ) =
      ∑ k : Fin K, α k ^ 2 * ∫ ω, ‖∑ i ∈ Finset.range τ, δ k i ω‖ ^ 2 ∂μ :=
    Finset.sum_congr rfl fun k₁ _ ↦ by
      rw [integral_finsetSum _ fun k₂ _ ↦ hInt k₁ k₂, Finset.sum_eq_single k₁
        (fun k₂ _ hne ↦ hcross k₁ k₂ hne.symm) (fun h ↦ absurd (Finset.mem_univ k₁) h),
        show (fun ω ↦ ⟪S k₁ ω, S k₁ ω⟫_ℝ) = fun ω ↦ α k₁ ^ 2 * ‖∑ i ∈ Finset.range τ,
          δ k₁ i ω‖ ^ 2 from funext fun ω ↦ by
          rw [real_inner_self_eq_norm_sq]; dsimp [S]
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs], integral_const_mul]
  calc ∑ k₁ : Fin K, ∫ ω, ∑ k₂ : Fin K, ⟪S k₁ ω, S k₂ ω⟫_ℝ ∂μ
      = ∑ k : Fin K, α k ^ 2 * ∑ i ∈ Finset.range τ, ∫ ω, ‖δ k i ω‖ ^ 2 ∂μ := hdiag.trans <|
        Finset.sum_congr rfl fun k _ ↦ by rw [integral_norm_noiseSum_sq_eq (hmd k) (hδ_L2 k) le_rfl]
    _ ≤ ∑ k : Fin K, α k ^ 2 * ∑ _i ∈ Finset.range τ, (σg ^ 2 / (B k : ℝ)) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i hi ↦ hδ_var k i (Finset.mem_range.mp hi)) (sq_nonneg _)
    _ = σg ^ 2 * (τ : ℝ) * (α ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ α)) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, dotProduct,
          Matrix.mulVec_diagonal, invBatchVec_apply, div_eq_mul_inv, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma oneRound_smooth_desc {s : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L η : ℝ} {F : EuclideanSpace ℝ (Fin s) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s)}
    (hLip : TauCeti.HasLipschitzGrad L F gradF) {wG gSum err wNext : Ω → EuclideanSpace ℝ (Fin s)}
    (hwG_meas : StronglyMeasurable wG) (hwG_L2 : MemLp (fun ω ↦ gradF (wG ω)) 2 μ)
    (hFwG_int : Integrable (fun ω ↦ F (wG ω)) μ) (hgSum_L2 : MemLp gSum 2 μ)
    (herr_L2 : MemLp err 2 μ) (hΔ_eq : ∀ ω, wNext ω - wG ω = -(η • gSum ω) + err ω) :
    Integrable (fun ω ↦ F (wNext ω)) μ ∧
    ∫ ω, F (wNext ω) ∂μ - ∫ ω, F (wG ω) ∂μ ≤
      -η * ∫ ω, ⟪gradF (wG ω), gSum ω⟫_ℝ ∂μ + (L * η ^ 2 / 2) * ∫ ω, ‖gSum ω‖ ^ 2 ∂μ +
        (L / 2) * ∫ ω, ‖err ω‖ ^ 2 ∂μ +
        ∫ ω, ⟪gradF (wG ω) - (L * η) • gSum ω, err ω⟫_ℝ ∂μ := by
  have hΔ_L2 : MemLp (fun ω ↦ -(η • gSum ω) + err ω) 2 μ :=
    (hgSum_L2.const_smul η).neg.add herr_L2
  have hF_meas : AEStronglyMeasurable (fun ω ↦ F (wNext ω) - F (wG ω)) μ :=
    (hLip.continuous.comp_aestronglyMeasurable ((show wNext = fun ω ↦ wG ω +
      (-(η • gSum ω) + err ω) from funext fun ω ↦ by rw [← hΔ_eq ω, add_sub_cancel]) ▸
        hwG_meas.aestronglyMeasurable.add hΔ_L2.aestronglyMeasurable)).sub
      hFwG_int.aestronglyMeasurable
  have hdiff_int : Integrable (fun ω ↦ F (wNext ω) - F (wG ω)) μ := by
    refine ((hwG_L2.norm.integrable_mul hΔ_L2.norm).add
      (hΔ_L2.norm.integrable_sq.const_mul (L / 2))).mono' hF_meas (ae_of_all _ fun ω ↦ ?_)
    have hs := hLip.abs_sub_sub_inner_le (wG ω) (wNext ω); rw [hΔ_eq ω] at hs
    have htri := abs_sub_abs_le_abs_sub (F (wNext ω) - F (wG ω))
      ⟪gradF (wG ω), -(η • gSum ω) + err ω⟫_ℝ
    rw [Real.norm_eq_abs]; simp only [Pi.add_apply, Pi.mul_apply]
    exact (by linarith only [hs, htri] : |F (wNext ω) - F (wG ω)| ≤
      |⟪gradF (wG ω), -(η • gSum ω) + err ω⟫_ℝ| + (L / 2) * ‖-(η • gSum ω) + err ω‖ ^ 2).trans
      (add_le_add (abs_real_inner_le_norm _ _) le_rfl)
  have hFwNext_int : Integrable (fun ω ↦ F (wNext ω)) μ :=
    (show (fun ω ↦ F (wNext ω)) = (fun ω ↦ F (wNext ω) - F (wG ω)) + fun ω ↦ F (wG ω) from
      funext fun ω ↦ (sub_add_cancel _ _).symm) ▸ hdiff_int.add hFwG_int
  have hI1 := (memLp_inner_integrable hwG_L2 hgSum_L2).const_mul (-η)
  have hI2 := hgSum_L2.norm.integrable_sq.const_mul (L * η ^ 2 / 2)
  have hI3 := herr_L2.norm.integrable_sq.const_mul (L / 2)
  have hX_L2 : MemLp (fun ω ↦ gradF (wG ω) - (L * η) • gSum ω) 2 μ :=
    hwG_L2.sub (hgSum_L2.const_smul (L * η))
  have hI4 := memLp_inner_integrable hX_L2 herr_L2
  have hI12 : Integrable (fun ω ↦
      (-η) * ⟪gradF (wG ω), gSum ω⟫_ℝ + (L * η ^ 2 / 2) * ‖gSum ω‖ ^ 2) μ := hI1.add hI2
  have hI34 : Integrable (fun ω ↦
      (L / 2) * ‖err ω‖ ^ 2 + ⟪gradF (wG ω) - (L * η) • gSum ω, err ω⟫_ℝ) μ := hI3.add hI4
  have hI14 : Integrable (fun ω ↦
      ((-η) * ⟪gradF (wG ω), gSum ω⟫_ℝ + (L * η ^ 2 / 2) * ‖gSum ω‖ ^ 2) +
      ((L / 2) * ‖err ω‖ ^ 2 + ⟪gradF (wG ω) - (L * η) • gSum ω, err ω⟫_ℝ)) μ := hI12.add hI34
  have hmono := integral_mono hdiff_int hI14 fun ω ↦ by
    have hs := hLip.apply_le_add_inner_add_div_norm_sq (wG ω) (wNext ω); rw [hΔ_eq ω] at hs
    have hid : ⟪gradF (wG ω), -(η • gSum ω) + err ω⟫_ℝ + (L / 2) * ‖-(η • gSum ω) + err ω‖ ^ 2 =
        ((-η) * ⟪gradF (wG ω), gSum ω⟫_ℝ + (L * η ^ 2 / 2) * ‖gSum ω‖ ^ 2) +
          ((L / 2) * ‖err ω‖ ^ 2 + ⟪gradF (wG ω) - (L * η) • gSum ω, err ω⟫_ℝ) := by
      rw [inner_add_right, inner_neg_right, real_inner_smul_right, norm_add_sq_real, norm_neg,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_neg_left, real_inner_smul_left,
        inner_sub_left, real_inner_smul_left]; ring
    linarith only [hs, hid]
  rw [integral_sub hFwNext_int hFwG_int, integral_add hI12 hI34, integral_add hI1 hI2,
    integral_add hI3 hI4, integral_const_mul, integral_const_mul, integral_const_mul] at hmono
  exact ⟨hFwNext_int, by linarith only [hmono]⟩

private lemma drift_term_bound {K s τ : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {L η σg : ℝ} {B : Fin K → ℕ} {α : Fin K → ℝ}
    {F : EuclideanSpace ℝ (Fin s) → ℝ} {gradF : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s)}
    (hLip : TauCeti.HasLipschitzGrad L F gradF) (hη : 0 ≤ η) (hα0 : ∀ k, 0 ≤ α k)
    (hα1 : ∑ k : Fin K, α k = 1) {𝒢 : Fin K → Filtration ℕ mΩ} {wG : Ω → EuclideanSpace ℝ (Fin s)}
    {stGrad : Fin K → ℕ → Ω → EuclideanSpace ℝ (Fin s)}
    (hwG_meas : ∀ k, StronglyMeasurable[𝒢 k 0] wG) (hwG_L2 : MemLp (fun ω ↦ gradF (wG ω)) 2 μ)
    (hmd : ∀ k, IsMartingaleDifference
      (fun i ω ↦ stGrad k i ω - gradF (localUpdate η (fun j ↦ stGrad k j ω) (wG ω) i)) (𝒢 k) μ)
    (hgrad_L2 : ∀ k, ∀ i < τ,
      MemLp (fun ω ↦ gradF (localUpdate η (fun j ↦ stGrad k j ω) (wG ω) i)) 2 μ)
    (hδ_L2 : ∀ k, ∀ i < τ,
      MemLp (fun ω ↦ stGrad k i ω - gradF (localUpdate η (fun j ↦ stGrad k j ω) (wG ω) i)) 2 μ)
    (hst_L2 : ∀ k, ∀ i < τ, MemLp (stGrad k i) 2 μ)
    (hδ_var : ∀ k, ∀ i < τ,
      ∫ ω, ‖stGrad k i ω - gradF (localUpdate η (fun j ↦ stGrad k j ω) (wG ω) i)‖ ^ 2 ∂μ ≤
        σg ^ 2 / (B k : ℝ)) :
    -η * ∫ ω, ⟪gradF (wG ω), ∑ k : Fin K, α k • ∑ i ∈ Finset.range τ, stGrad k i ω⟫_ℝ ∂μ ≤
      -(η * (τ : ℝ) / 2) * ∫ ω, ‖gradF (wG ω)‖ ^ 2 ∂μ -
        (η / 2) * (1 - L ^ 2 * η ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1)) * ∑ k : Fin K, α k *
          ∑ i ∈ Finset.range τ, ∫ ω, ‖gradF (localUpdate η (fun j ↦ stGrad k j ω) (wG ω) i)‖ ^ 2
            ∂μ +
        (L / 2) * (L * η ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1)) * σg ^ 2 * (α ⬝ᵥ invBatchVec B)) := by
  let wL (k : Fin K) (i : ℕ) (ω : Ω) := localUpdate η (fun j ↦ stGrad k j ω) (wG ω) i
  let δ (k : Fin K) (i : ℕ) (ω : Ω) := stGrad k i ω - gradF (wL k i ω)
  have hinner_grad (k : Fin K) (i : ℕ) (hi : i < τ) :
      ∫ ω, ⟪gradF (wG ω), stGrad k i ω⟫_ℝ ∂μ = ∫ ω, ⟪gradF (wG ω), gradF (wL k i ω)⟫_ℝ ∂μ := by
    have hsplit : (fun ω ↦ ⟪gradF (wG ω), stGrad k i ω⟫_ℝ) =
        fun ω ↦ ⟪gradF (wG ω), gradF (wL k i ω)⟫_ℝ + ⟪gradF (wG ω), δ k i ω⟫_ℝ := funext fun ω ↦ by
      rw [show stGrad k i ω = gradF (wL k i ω) + δ k i ω from (add_sub_cancel _ _).symm,
        inner_add_right]
    rw [hsplit, integral_add (memLp_inner_integrable hwG_L2 (hgrad_L2 k i hi))
      (memLp_inner_integrable hwG_L2 (hδ_L2 k i hi)), (hmd k).integral_inner_left_eq_zero
        (hLip.continuous_grad.comp_stronglyMeasurable
          ((hwG_meas k).mono ((𝒢 k).mono (Nat.zero_le i)))) hwG_L2 (hδ_L2 k i hi), add_zero]
  have hdiff_bound (k : Fin K) (i : ℕ) (hi : i < τ) :
      ∫ ω, ‖gradF (wG ω) - gradF (wL k i ω)‖ ^ 2 ∂μ ≤ 2 * L ^ 2 * η ^ 2 * (i : ℝ) *
        (∑ j ∈ Finset.range i, ∫ ω, ‖gradF (wL k j ω)‖ ^ 2 ∂μ + σg ^ 2 / (B k : ℝ)) := by
    have hpt (ω : Ω) : ‖gradF (wG ω) - gradF (wL k i ω)‖ ^ 2 ≤
        2 * L ^ 2 * η ^ 2 * (i : ℝ) * ∑ j ∈ Finset.range i, ‖gradF (wL k j ω)‖ ^ 2 +
          2 * L ^ 2 * η ^ 2 * ‖∑ j ∈ Finset.range i, δ k j ω‖ ^ 2 := by
      have hwsub : wG ω - wL k i ω =
          η • (∑ j ∈ Finset.range i, gradF (wL k j ω) + ∑ j ∈ Finset.range i, δ k j ω) := by
        dsimp [wL, δ]; rw [localUpdate_eq_sub_sum, sub_sub_cancel, ← Finset.sum_add_distrib]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ (add_sub_cancel _ _).symm
      have h1 := (norm_add_sq_le_two_mul (∑ j ∈ Finset.range i, gradF (wL k j ω))
        (∑ j ∈ Finset.range i, δ k j ω)).trans (add_le_add
        (mul_le_mul_of_nonneg_left
          (norm_sum_range_sq_le i (fun j ↦ gradF (wL k j ω))) zero_le_two) le_rfl)
      have hL1 : ‖gradF (wG ω) - gradF (wL k i ω)‖ ^ 2 ≤ L ^ 2 * ‖wG ω - wL k i ω‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hLip.lipschitz (wG ω) (wL k i ω)) 2
      have h2 := (by
        rw [hwsub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        exact mul_le_mul_of_nonneg_left h1 (sq_nonneg η) : ‖wG ω - wL k i ω‖ ^ 2 ≤
          η ^ 2 * (2 * ((i : ℝ) * ∑ j ∈ Finset.range i, ‖gradF (wL k j ω)‖ ^ 2) +
            2 * ‖∑ j ∈ Finset.range i, δ k j ω‖ ^ 2))
      exact (hL1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg L))).trans_eq (by ring)
    have hGint : Integrable (fun ω ↦ 2 * L ^ 2 * η ^ 2 * (i : ℝ) *
        ∑ j ∈ Finset.range i, ‖gradF (wL k j ω)‖ ^ 2) μ := (integrable_finsetSum _ fun j hj ↦
      (hgrad_L2 k j (lt_trans (Finset.mem_range.mp hj) hi)).norm.integrable_sq).const_mul _
    have hDint : Integrable (fun ω ↦ 2 * L ^ 2 * η ^ 2 * ‖∑ j ∈ Finset.range i, δ k j ω‖ ^ 2) μ :=
      (memLp_finsetSum _ fun j hj ↦
        hδ_L2 k j (lt_trans (Finset.mem_range.mp hj) hi)).norm.integrable_sq.const_mul _
    have hGD : Integrable (fun ω ↦
        2 * L ^ 2 * η ^ 2 * (i : ℝ) * ∑ j ∈ Finset.range i, ‖gradF (wL k j ω)‖ ^ 2 +
        2 * L ^ 2 * η ^ 2 * ‖∑ j ∈ Finset.range i, δ k j ω‖ ^ 2) μ := hGint.add hDint
    have hmono := integral_mono (hwG_L2.sub (hgrad_L2 k i hi)).norm.integrable_sq hGD hpt
    rw [integral_add hGint hDint, integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun j hj ↦ (hgrad_L2 k j
        (lt_trans (Finset.mem_range.mp hj) hi)).norm.integrable_sq,
      integral_norm_noiseSum_sq_eq (hmd k) (hδ_L2 k) hi.le] at hmono
    have hvar : ∑ j ∈ Finset.range i, ∫ ω, ‖δ k j ω‖ ^ 2 ∂μ ≤ (i : ℝ) * (σg ^ 2 / (B k : ℝ)) :=
      (Finset.sum_le_sum fun j hj ↦ hδ_var k j (lt_trans (Finset.mem_range.mp hj) hi)).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
    exact (hmono.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hvar
      (by positivity)))).trans_eq (by ring)
  have hterm1_k (k : Fin K) : ((τ : ℝ) / 2) * ∫ ω, ‖gradF (wG ω)‖ ^ 2 ∂μ +
      (1 / 2 - L ^ 2 * η ^ 2 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2)) *
        ∑ i ∈ Finset.range τ, ∫ ω, ‖gradF (wL k i ω)‖ ^ 2 ∂μ -
      L ^ 2 * η ^ 2 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2) * (σg ^ 2 / (B k : ℝ)) ≤
      ∑ i ∈ Finset.range τ, ∫ ω, ⟪gradF (wG ω), stGrad k i ω⟫_ℝ ∂μ := by
    have hsum_ge := Finset.sum_le_sum (s := Finset.range τ) fun i hi ↦ show
        ((1 / 2 : ℝ) * ∫ ω, ‖gradF (wG ω)‖ ^ 2 ∂μ +
          (1 / 2 : ℝ) * ∫ ω, ‖gradF (wL k i ω)‖ ^ 2 ∂μ) -
          (L ^ 2 * η ^ 2) * ((i : ℝ) * ∑ j ∈ Finset.range i, ∫ ω, ‖gradF (wL k j ω)‖ ^ 2 ∂μ) -
          (L ^ 2 * η ^ 2 * (σg ^ 2 / (B k : ℝ))) * (i : ℝ) ≤
        ∫ ω, ⟪gradF (wG ω), stGrad k i ω⟫_ℝ ∂μ from by
      have hi' := Finset.mem_range.mp hi; rw [hinner_grad k i hi']
      have h12 : Integrable (fun ω ↦ (1 / 2 : ℝ) * ‖gradF (wG ω)‖ ^ 2 +
          (1 / 2 : ℝ) * ‖gradF (wL k i ω)‖ ^ 2) μ :=
        (hwG_L2.norm.integrable_sq.const_mul _).add
          ((hgrad_L2 k i hi').norm.integrable_sq.const_mul _)
      have hsub_L2 : MemLp (fun ω ↦ gradF (wG ω) - gradF (wL k i ω)) 2 μ :=
        hwG_L2.sub (hgrad_L2 k i hi')
      rw [show (fun ω ↦ ⟪gradF (wG ω), gradF (wL k i ω)⟫_ℝ) = fun ω ↦ ((1 / 2 : ℝ) *
          ‖gradF (wG ω)‖ ^ 2 + (1 / 2 : ℝ) * ‖gradF (wL k i ω)‖ ^ 2) -
          (1 / 2 : ℝ) * ‖gradF (wG ω) - gradF (wL k i ω)‖ ^ 2 from
        funext fun ω ↦ by rw [norm_sub_sq_real]; ring,
        integral_sub h12 (hsub_L2.norm.integrable_sq.const_mul _),
        integral_add (hwG_L2.norm.integrable_sq.const_mul _)
          ((hgrad_L2 k i hi').norm.integrable_sq.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul]
      linarith only
        [mul_le_mul_of_nonneg_left (hdiff_bound k i hi') (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum, sum_range_cast_eq] at hsum_ge
    have htri := mul_le_mul_of_nonneg_left (sum_range_mul_sum_range_le τ
      (a := fun j ↦ ∫ ω, ‖gradF (wL k j ω)‖ ^ 2 ∂μ)
      fun j ↦ integral_nonneg fun _ ↦ sq_nonneg _) (by positivity : 0 ≤ L ^ 2 * η ^ 2)
    rw [show (τ : ℝ) * (1 / 2 * ∫ ω, ‖gradF (wG ω)‖ ^ 2 ∂μ) =
      ((τ : ℝ) / 2) * ∫ ω, ‖gradF (wG ω)‖ ^ 2 ∂μ by ring] at hsum_ge
    linarith only [hsum_ge, htri]
  have hinner_exp : ∫ ω, ⟪gradF (wG ω), ∑ k : Fin K, α k •
      ∑ i ∈ Finset.range τ, stGrad k i ω⟫_ℝ ∂μ =
      ∑ k : Fin K, α k * ∑ i ∈ Finset.range τ, ∫ ω, ⟪gradF (wG ω), stGrad k i ω⟫_ℝ ∂μ := by
    rw [show (fun ω ↦ ⟪gradF (wG ω), ∑ k : Fin K, α k • ∑ i ∈ Finset.range τ, stGrad k i ω⟫_ℝ) =
        fun ω ↦ ∑ k : Fin K, α k * ∑ i ∈ Finset.range τ, ⟪gradF (wG ω), stGrad k i ω⟫_ℝ from
      funext fun ω ↦ by simp only [inner_sum, real_inner_smul_right, Finset.mul_sum],
      integral_finsetSum _ fun k _ ↦ (integrable_finsetSum _ fun i hi ↦
        memLp_inner_integrable hwG_L2 (hst_L2 k i (Finset.mem_range.mp hi))).const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [integral_const_mul, integral_finsetSum _ fun i hi ↦
        memLp_inner_integrable hwG_L2 (hst_L2 k i (Finset.mem_range.mp hi))]
  have hsum_k := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_left (hterm1_k k) (hα0 k)
  simp_rw [show ∀ x a b c : ℝ, x * (a + b - c) = x * a + x * b - x * c from fun _ _ _ _ ↦ by ring,
    Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_k
  have ha_dot : ∑ k : Fin K, α k * (L ^ 2 * η ^ 2 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2) *
      (σg ^ 2 / (B k : ℝ))) =
      L ^ 2 * η ^ 2 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2) * σg ^ 2 * (α ⬝ᵥ invBatchVec B) := by
    simp only [dotProduct, invBatchVec_apply, div_eq_mul_inv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [show ∀ c : ℝ, ∑ k : Fin K, α k * c = c from fun c ↦ by rw [← Finset.sum_mul, hα1, one_mul],
    show ∀ (c : ℝ) (f : Fin K → ℝ), ∑ k : Fin K, α k * (c * f k) = c * ∑ k : Fin K, α k * f k from
      fun c f ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring,
    ha_dot, ← hinner_exp] at hsum_k
  linarith only [mul_le_mul_of_nonneg_left hsum_k hη]

private lemma oneRound_tau_one_scalar_comb {dF g0 gn2 errI L η σg q1 mseVal : ℝ}
    (hdesc : dF ≤ -η * g0 + (L * η ^ 2 / 2) * (g0 + gn2) + (L / 2) * errI)
    (hgn : (L * η ^ 2 / 2) * gn2 ≤ (L * η ^ 2 / 2) * (σg ^ 2 * q1))
    (herr : (L / 2) * errI ≤ (L / 2) * mseVal) (hdrop : 0 ≤ (η / 2 * (1 - L * η)) * g0) :
    dF ≤ -(η / 2) * g0 + (L / 2) * (η ^ 2 * σg ^ 2 * q1 + mseVal) := by linarith

/-- Exact one-round expected-descent inequality with explicit bias inner-product term for
arbitrary local step count `τ : ℕ` (repairing Appendix A, eqs. (875)–(980)). -/
theorem oneRound_descent_with_bias {K s τ : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {L η σg mseVal : ℝ} {B : Fin K → ℕ} {α : Fin K → ℝ}
    {F : EuclideanSpace ℝ (Fin s) → ℝ} {gradF : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s)}
    (hLip : TauCeti.HasLipschitzGrad L F gradF) (hη : 0 ≤ η) (hα0 : ∀ k, 0 ≤ α k)
    (hα1 : ∑ k : Fin K, α k = 1) {𝒢 : Fin K → Filtration ℕ mΩ}
    {wG err wNext : Ω → EuclideanSpace ℝ (Fin s)}
    {stGrad : Fin K → ℕ → Ω → EuclideanSpace ℝ (Fin s)}
    (hwNext : ∀ ω, wNext ω = (∑ k : Fin K, α k • localUpdate η (fun j ↦ stGrad k j ω) (wG ω) τ) +
      err ω) (hwG_meas : ∀ k, StronglyMeasurable[𝒢 k 0] wG)
    (hwG_L2 : MemLp (fun ω ↦ gradF (wG ω)) 2 μ) (hFwG_int : Integrable (fun ω ↦ F (wG ω)) μ)
    (hmd : ∀ k, IsMartingaleDifference
      (fun i ω ↦ stGrad k i ω - gradF (localUpdate η (fun j ↦ stGrad k j ω) (wG ω) i)) (𝒢 k) μ)
    (hδ_L2 : ∀ k, ∀ i < τ,
      MemLp (fun ω ↦ stGrad k i ω - gradF (localUpdate η (fun j ↦ stGrad k j ω) (wG ω) i)) 2 μ)
    (hδ_orth : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ i₁ < τ, ∀ i₂ < τ,
      ∫ ω, ⟪stGrad k₁ i₁ ω - gradF (localUpdate η (fun j ↦ stGrad k₁ j ω) (wG ω) i₁),
        stGrad k₂ i₂ ω - gradF (localUpdate η (fun j ↦ stGrad k₂ j ω) (wG ω) i₂)⟫_ℝ ∂μ = 0)
    (hδ_var : ∀ k, ∀ i < τ,
      ∫ ω, ‖stGrad k i ω - gradF (localUpdate η (fun j ↦ stGrad k j ω) (wG ω) i)‖ ^ 2 ∂μ ≤
        σg ^ 2 / (B k : ℝ))
    (herr_L2 : MemLp err 2 μ) (herr_mse : ∫ ω, ‖err ω‖ ^ 2 ∂μ ≤ mseVal) :
    Integrable (fun ω ↦ F (wNext ω)) μ ∧
    ∫ ω, F (wNext ω) ∂μ - ∫ ω, F (wG ω) ∂μ ≤
      -(η * (τ : ℝ) / 2) * ∫ ω, ‖gradF (wG ω)‖ ^ 2 ∂μ -
      (η / 2) * (1 - L ^ 2 * η ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) - 2 * L * η * (τ : ℝ)) *
        ∑ k : Fin K, α k * ∑ i ∈ Finset.range τ,
          ∫ ω, ‖gradF (localUpdate η (fun j ↦ stGrad k j ω) (wG ω) i)‖ ^ 2 ∂μ +
      (L / 2) * wafelRepairedErrorTerm L η τ σg B mseVal α +
      ∫ ω, ⟪gradF (wG ω) - (L * η) • ∑ k : Fin K, α k • ∑ i ∈ Finset.range τ, stGrad k i ω,
        err ω⟫_ℝ ∂μ := by
  have hKpos : 0 < K := Nat.pos_of_ne_zero fun hK0 ↦ by subst hK0; simp at hα1
  let wL (k : Fin K) (i : ℕ) (ω : Ω) := localUpdate η (fun j ↦ stGrad k j ω) (wG ω) i
  let δ (k : Fin K) (i : ℕ) (ω : Ω) := stGrad k i ω - gradF (wL k i ω)
  let gDet (ω : Ω) := ∑ k : Fin K, α k • ∑ i ∈ Finset.range τ, gradF (wL k i ω)
  let gNoise (ω : Ω) := ∑ k : Fin K, α k • ∑ i ∈ Finset.range τ, δ k i ω
  let gSum (ω : Ω) := ∑ k : Fin K, α k • ∑ i ∈ Finset.range τ, stGrad k i ω
  have hprep := fun k ↦
    stronglyMeasurable_memLp_localUpdate hLip (hwG_meas k) hwG_L2 (hmd k) (hδ_L2 k)
  have hgrad_L2 : ∀ k, ∀ i < τ, MemLp (fun ω ↦ gradF (wL k i ω)) 2 μ :=
    fun k i hi ↦ (hprep k).1 i hi
  have hst_L2 : ∀ k, ∀ i < τ, MemLp (stGrad k i) 2 μ := fun k i hi ↦ (hprep k).2 i hi
  have hgDet_L2 : MemLp gDet 2 μ := memLp_weighted_sum α hgrad_L2
  have hgNoise_L2 : MemLp gNoise 2 μ := memLp_weighted_sum α hδ_L2
  have hgSum_L2 : MemLp gSum 2 μ := memLp_weighted_sum α hst_L2
  have hdesc := oneRound_smooth_desc hLip ((hwG_meas ⟨0, hKpos⟩).mono ((𝒢 ⟨0, hKpos⟩).le 0))
    hwG_L2 hFwG_int hgSum_L2 herr_L2 (fun ω ↦ weighted_localUpdate_sub hα1
      (fun k j ↦ stGrad k j ω) (wG ω) (err ω) (wNext ω) (hwNext ω))
  refine ⟨hdesc.1, ?_⟩
  have hterm1 := drift_term_bound hLip hη hα0 hα1 hwG_meas hwG_L2 hmd hgrad_L2 hδ_L2 hst_L2 hδ_var
  have hsplit : ∫ ω, ‖gSum ω‖ ^ 2 ∂μ ≤ 2 * ∫ ω, ‖gDet ω‖ ^ 2 ∂μ + 2 * ∫ ω, ‖gNoise ω‖ ^ 2 ∂μ := by
    have hGN : Integrable (fun ω ↦ 2 * ‖gDet ω‖ ^ 2 + 2 * ‖gNoise ω‖ ^ 2) μ :=
      (hgDet_L2.norm.integrable_sq.const_mul 2).add (hgNoise_L2.norm.integrable_sq.const_mul 2)
    have hmono := integral_mono hgSum_L2.norm.integrable_sq hGN fun ω ↦ by
      rw [show gSum ω = gDet ω + gNoise ω by
        dsimp [gSum, gDet, gNoise]
        simp_rw [show ∀ k i, stGrad k i ω = gradF (wL k i ω) + δ k i ω from
          fun _ _ ↦ (add_sub_cancel _ _).symm, Finset.sum_add_distrib, smul_add,
          Finset.sum_add_distrib]]
      exact norm_add_sq_le_two_mul _ _
    rwa [integral_add (hgDet_L2.norm.integrable_sq.const_mul 2)
      (hgNoise_L2.norm.integrable_sq.const_mul 2), integral_const_mul, integral_const_mul] at hmono
  have hgDet_le : ∫ ω, ‖gDet ω‖ ^ 2 ∂μ ≤
      (τ : ℝ) * ∑ k : Fin K, α k * ∑ i ∈ Finset.range τ, ∫ ω, ‖gradF (wL k i ω)‖ ^ 2 ∂μ := by
    have hR1 (k : Fin K) : Integrable (fun ω ↦ α k * ∑ i ∈ Finset.range τ,
        ‖gradF (wL k i ω)‖ ^ 2) μ := (integrable_finsetSum _ fun i hi ↦
      (hgrad_L2 k i (Finset.mem_range.mp hi)).norm.integrable_sq).const_mul _
    have hmono := integral_mono hgDet_L2.norm.integrable_sq
      ((integrable_finsetSum Finset.univ fun k _ ↦ hR1 k).const_mul (τ : ℝ)) fun ω ↦
      (norm_sum_smul_sq_le hα0 hα1 _).trans <|
        (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (norm_sum_range_sq_le τ _)
          (hα0 k)).trans_eq (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring)
    rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hR1 k] at hmono
    refine hmono.trans_eq (congrArg ((τ : ℝ) * ·) (Finset.sum_congr rfl fun k _ ↦ ?_))
    rw [integral_const_mul, integral_finsetSum _ fun i hi ↦
      (hgrad_L2 k i (Finset.mem_range.mp hi)).norm.integrable_sq]
  have hterm2 : (L * η ^ 2 / 2) * ∫ ω, ‖gSum ω‖ ^ 2 ∂μ ≤
      (η / 2) * (2 * L * η * (τ : ℝ)) *
        ∑ k : Fin K, α k * ∑ i ∈ Finset.range τ, ∫ ω, ‖gradF (wL k i ω)‖ ^ 2 ∂μ +
      (L / 2) * (2 * η ^ 2 * σg ^ 2 * (τ : ℝ) *
        (α ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ α))) :=
    (mul_le_mul_of_nonneg_left (hsplit.trans (add_le_add
      (mul_le_mul_of_nonneg_left hgDet_le zero_le_two) (mul_le_mul_of_nonneg_left
        (integral_norm_weighted_noiseSum_sq_le α hmd hδ_L2 hδ_orth hδ_var) zero_le_two)))
      (div_nonneg (mul_nonneg hLip.nonneg (sq_nonneg η)) zero_le_two)).trans_eq (by ring)
  have herr_le := mul_le_mul_of_nonneg_left herr_mse (div_nonneg hLip.nonneg zero_le_two)
  rw [wafelRepairedErrorTerm_def]; linarith only [hdesc.2, hterm1, hterm2, herr_le]

private lemma iterate_oneRound_rate {s T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L a Fstar : ℝ} (ha : 0 < a) {wG : ℕ → Ω → EuclideanSpace ℝ (Fin s)}
    {F : EuclideanSpace ℝ (Fin s) → ℝ} {gradF : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s)}
    (hFstar : ∀ w, Fstar ≤ F w) (hF0_int : Integrable (fun ω ↦ F (wG 0 ω)) μ) (e : ℕ → ℝ)
    (hone : ∀ t < T, Integrable (fun ω ↦ F (wG t ω)) μ → Integrable (fun ω ↦ F (wG (t + 1) ω)) μ ∧
      ∫ ω, F (wG (t + 1) ω) ∂μ - ∫ ω, F (wG t ω) ∂μ ≤
        -(a / 2) * ∫ ω, ‖gradF (wG t ω)‖ ^ 2 ∂μ + (L / 2) * e t) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradF (wG t ω)‖ ^ 2 ∂μ ≤
      2 * (∫ ω, F (wG 0 ω) ∂μ - Fstar) / (a * T) + (L / (a * T)) * ∑ t ∈ Finset.range T, e t := by
  have hF_int : ∀ t ≤ T, Integrable (fun ω ↦ F (wG t ω)) μ := fun t ht ↦ by
    induction t with
    | zero => exact hF0_int
    | succ t ih => exact (hone t ht (ih (Nat.le_of_succ_le ht))).1
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  · have hT0 : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hFT : Fstar ≤ ∫ ω, F (wG T ω) ∂μ := by
      simpa [integral_const] using
        integral_mono (integrable_const Fstar) (hF_int T le_rfl) (fun ω ↦ hFstar _)
    have hsum := Finset.sum_le_sum fun t ht ↦
      (hone t (Finset.mem_range.mp ht) (hF_int t (Finset.mem_range.mp ht).le)).2
    rw [Finset.sum_range_sub (fun t ↦ ∫ ω, F (wG t ω) ∂μ) T, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hmul : (a / 2) * ∑ t ∈ Finset.range T, ∫ ω, ‖gradF (wG t ω)‖ ^ 2 ∂μ ≤
        (∫ ω, F (wG 0 ω) ∂μ - Fstar) + (L / 2) * ∑ t ∈ Finset.range T, e t := by linarith
    have hdiv := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ 2 * (a * (T : ℝ))⁻¹)
    have ha0 : a ≠ 0 := ha.ne'
    calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradF (wG t ω)‖ ^ 2 ∂μ
        = ((a / 2) * ∑ t ∈ Finset.range T, ∫ ω, ‖gradF (wG t ω)‖ ^ 2 ∂μ) *
            (2 * (a * (T : ℝ))⁻¹) := by field_simp
      _ ≤ _ := hdiv
      _ = _ := by ring

private lemma batchWeightVec_dots {K : ℕ} [NeZero K] {B : Fin K → ℕ} (hB : ∀ k, 0 < B k) :
    batchWeightVec B ⬝ᵥ invBatchVec B = (K : ℝ) / (totalBatch B : ℝ) ∧
    batchWeightVec B ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ batchWeightVec B) =
      (totalBatch B : ℝ)⁻¹ := by
  have hBtot : (totalBatch B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (by rw [totalBatch_def]; exact (Finset.sum_pos (fun k _ ↦ hB k) ⟨0, Finset.mem_univ 0⟩).ne')
  have hBk (k : Fin K) : (B k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hB k).ne'
  refine ⟨?_, ?_⟩
  · simp only [dotProduct, batchWeightVec_apply, invBatchVec_apply]
    rw [Finset.sum_congr rfl fun k _ ↦ show (B k : ℝ) / (totalBatch B : ℝ) * (B k : ℝ)⁻¹ =
      (totalBatch B : ℝ)⁻¹ from by have := hBk k; field_simp]; simp [div_eq_mul_inv]
  · simp only [dotProduct, Matrix.mulVec_diagonal, invBatchVec_apply, batchWeightVec_apply]
    rw [Finset.sum_congr rfl fun k _ ↦ show (B k : ℝ) / (totalBatch B : ℝ) * ((B k : ℝ)⁻¹ *
      ((B k : ℝ) / (totalBatch B : ℝ))) = (B k : ℝ) / (totalBatch B : ℝ) ^ 2 from by
        have := hBk k; field_simp, ← Finset.sum_div, ← Nat.cast_sum, ← totalBatch_def]
    field_simp

/-- Exact Theorem 2 of `arXiv:2409.07822v1` for `τ = 1` under `1 - L * η ≥ 0` and roundwise
error orthogonality. -/
theorem convergenceRate_tau_one {K s T : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L η σg Fstar : ℝ} {B : Fin K → ℕ} {α : ℕ → Fin K → ℝ} {mse : ℕ → ℝ}
    {F : EuclideanSpace ℝ (Fin s) → ℝ} {gradF : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s)}
    (hLip : TauCeti.HasLipschitzGrad L F gradF) (hFstar : ∀ w, Fstar ≤ F w) (hη : 0 < η)
    (h1 : 1 - L * η ≥ 0) (hα1 : ∀ t < T, ∑ k : Fin K, α t k = 1) (ℱ : Filtration ℕ mΩ)
    (𝒢 : Fin K → ℕ → Filtration ℕ mΩ) (wG : ℕ → Ω → EuclideanSpace ℝ (Fin s))
    (stGrad : Fin K → ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin s)) (err : ℕ → Ω → EuclideanSpace ℝ (Fin s))
    (hwG_next : ∀ t < T, ∀ ω, wG (t + 1) ω =
      (∑ k : Fin K, α t k • localUpdate η (fun j ↦ stGrad k t j ω) (wG t ω) 1) + err t ω)
    (hwG_meas : ∀ t < T, StronglyMeasurable[ℱ t] (wG t)) (hℱ𝒢 : ∀ k, ∀ t < T, ℱ t ≤ 𝒢 k t 0)
    (hwG_L2 : ∀ t < T, MemLp (fun ω ↦ gradF (wG t ω)) 2 μ)
    (hF0_int : Integrable (fun ω ↦ F (wG 0 ω)) μ)
    (hmd : ∀ k, ∀ t < T, IsMartingaleDifference
      (fun i ω ↦ stGrad k t i ω - gradF (localUpdate η (fun j ↦ stGrad k t j ω) (wG t ω) i))
      (𝒢 k t) μ) (hδ_L2 : ∀ k, ∀ t < T, ∀ i < 1, MemLp
      (fun ω ↦ stGrad k t i ω - gradF (localUpdate η (fun j ↦ stGrad k t j ω) (wG t ω) i)) 2 μ)
    (hδ_orth : ∀ t < T, ∀ k₁ k₂, k₁ ≠ k₂ → ∀ i₁ < 1, ∀ i₂ < 1,
      ∫ ω, ⟪stGrad k₁ t i₁ ω - gradF (localUpdate η (fun j ↦ stGrad k₁ t j ω) (wG t ω) i₁),
        stGrad k₂ t i₂ ω - gradF (localUpdate η (fun j ↦ stGrad k₂ t j ω) (wG t ω) i₂)⟫_ℝ ∂μ = 0)
    (hδ_var : ∀ k, ∀ t < T, ∀ i < 1,
      ∫ ω, ‖stGrad k t i ω - gradF (localUpdate η (fun j ↦ stGrad k t j ω) (wG t ω) i)‖ ^ 2 ∂μ ≤
        σg ^ 2 / (B k : ℝ))
    (herr_L2 : ∀ t < T, MemLp (err t) 2 μ) (herr_mse : ∀ t < T, ∫ ω, ‖err t ω‖ ^ 2 ∂μ ≤ mse t)
    (herr_orth : ∀ t < T, ∫ ω, ⟪gradF (wG t ω) - (L * η) •
      ∑ k : Fin K, α t k • ∑ i ∈ Finset.range 1, stGrad k t i ω, err t ω⟫_ℝ ∂μ = 0) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradF (wG t ω)‖ ^ 2 ∂μ ≤
      2 * (∫ ω, F (wG 0 ω) ∂μ - Fstar) / (η * T) +
        (L / (η * T)) * ∑ t ∈ Finset.range T, wafelErrorTerm L η 1 σg B (mse t) (α t) := by
  refine iterate_oneRound_rate hη hFstar hF0_int _ fun t ht hFt ↦ ?_
  let δ (k : Fin K) (i : ℕ) (ω : Ω) :=
    stGrad k t i ω - gradF (localUpdate η (fun j ↦ stGrad k t j ω) (wG t ω) i)
  let gNoise (ω : Ω) := ∑ k : Fin K, α t k • ∑ i ∈ Finset.range 1, δ k i ω
  let gSum (ω : Ω) := ∑ k : Fin K, α t k • ∑ i ∈ Finset.range 1, stGrad k t i ω
  have hgNoise_L2 : MemLp gNoise 2 μ := memLp_weighted_sum (α t) fun k i hi ↦ hδ_L2 k t ht i hi
  have hgSum_L2 : MemLp gSum 2 μ := memLp_weighted_sum (α t) fun k i hi ↦ by
    rw [Nat.lt_one_iff.mp hi, show stGrad k t 0 = fun ω ↦ gradF (wG t ω) + δ k 0 ω from
      funext fun ω ↦ by dsimp [δ]; rw [localUpdate_zero, add_sub_cancel]]
    exact (hwG_L2 t ht).add (hδ_L2 k t ht 0 Nat.zero_lt_one)
  have hdesc := oneRound_smooth_desc hLip ((hwG_meas t ht).mono (ℱ.le t)) (hwG_L2 t ht) hFt
    hgSum_L2 (herr_L2 t ht) (fun ω ↦ weighted_localUpdate_sub (hα1 t ht)
      (fun k j ↦ stGrad k t j ω) (wG t ω) (err t ω) (wG (t + 1) ω) (hwG_next t ht ω))
  have hgSum_eq (ω : Ω) : gSum ω = gradF (wG t ω) + gNoise ω := by
    dsimp only [gSum, gNoise]
    simp_rw [Finset.sum_range_one, show ∀ k, stGrad k t 0 ω = gradF (wG t ω) + δ k 0 ω from
      fun k ↦ by dsimp [δ]; rw [localUpdate_zero, add_sub_cancel],
      smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hα1 t ht, one_smul]
  have hcross : ∫ ω, ⟪gradF (wG t ω), gNoise ω⟫_ℝ ∂μ = 0 := by
    rw [show (fun ω ↦ ⟪gradF (wG t ω), gNoise ω⟫_ℝ) = fun ω ↦
        ∑ k : Fin K, α t k * ⟪gradF (wG t ω), δ k 0 ω⟫_ℝ from
      funext fun ω ↦ by simp [gNoise, inner_sum, real_inner_smul_right],
      integral_finsetSum _ fun k _ ↦
        (memLp_inner_integrable (hwG_L2 t ht) (hδ_L2 k t ht 0 Nat.zero_lt_one)).const_mul _]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [integral_const_mul, (hmd k t ht).integral_inner_left_eq_zero
        (hLip.continuous_grad.comp_stronglyMeasurable ((hwG_meas t ht).mono (hℱ𝒢 k t ht)))
        (hwG_L2 t ht) (hδ_L2 k t ht 0 Nat.zero_lt_one), mul_zero]
  have h1_int : ∫ ω, ⟪gradF (wG t ω), gSum ω⟫_ℝ ∂μ = ∫ ω, ‖gradF (wG t ω)‖ ^ 2 ∂μ := by
    rw [show (fun ω ↦ ⟪gradF (wG t ω), gSum ω⟫_ℝ) = fun ω ↦ ‖gradF (wG t ω)‖ ^ 2 +
        ⟪gradF (wG t ω), gNoise ω⟫_ℝ from funext fun ω ↦ by
      rw [hgSum_eq ω, inner_add_right, real_inner_self_eq_norm_sq], integral_add
      (hwG_L2 t ht).norm.integrable_sq (memLp_inner_integrable (hwG_L2 t ht) hgNoise_L2),
      hcross, add_zero]
  have h2_int : ∫ ω, ‖gSum ω‖ ^ 2 ∂μ = ∫ ω, ‖gradF (wG t ω)‖ ^ 2 ∂μ + ∫ ω, ‖gNoise ω‖ ^ 2 ∂μ := by
    have h12 : Integrable (fun ω ↦ ‖gradF (wG t ω)‖ ^ 2 + 2 * ⟪gradF (wG t ω), gNoise ω⟫_ℝ) μ :=
      (hwG_L2 t ht).norm.integrable_sq.add
        ((memLp_inner_integrable (hwG_L2 t ht) hgNoise_L2).const_mul 2)
    rw [show (fun ω ↦ ‖gSum ω‖ ^ 2) = fun ω ↦ (‖gradF (wG t ω)‖ ^ 2 +
        2 * ⟪gradF (wG t ω), gNoise ω⟫_ℝ) + ‖gNoise ω‖ ^ 2 from funext fun ω ↦ by
      rw [hgSum_eq ω, norm_add_sq_real], integral_add h12 hgNoise_L2.norm.integrable_sq,
      integral_add (hwG_L2 t ht).norm.integrable_sq
        ((memLp_inner_integrable (hwG_L2 t ht) hgNoise_L2).const_mul 2),
      integral_const_mul, hcross, mul_zero, add_zero]
  have hdesc' := hdesc.2; rw [h1_int, h2_int, herr_orth t ht, add_zero] at hdesc'
  have hgn := mul_le_mul_of_nonneg_left (integral_norm_weighted_noiseSum_sq_le (α t)
    (fun k ↦ hmd k t ht) (fun k ↦ hδ_L2 k t ht) (hδ_orth t ht) (fun k ↦ hδ_var k t ht))
    (div_nonneg (mul_nonneg hLip.nonneg (sq_nonneg η)) zero_le_two)
  rw [wafelErrorTerm_def]
  simp only [Nat.cast_one, sub_self, mul_zero, zero_div, zero_mul, zero_add, mul_one] at hgn ⊢
  refine ⟨hdesc.1, (oneRound_tau_one_scalar_comb hdesc' hgn
    (mul_le_mul_of_nonneg_left (herr_mse t ht) (div_nonneg hLip.nonneg zero_le_two))
    (mul_nonneg (mul_nonneg (div_nonneg hη.le zero_le_two) h1)
      (integral_nonneg fun _ ↦ sq_nonneg _))).trans_eq (by ring)⟩

/-- Exact Corollary 1 of `arXiv:2409.07822v1` for error-free FedAvg at `τ = 1`. -/
theorem fedAvg_convergenceRate_tau_one {K s T : ℕ} [NeZero K] {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {L η σg Fstar : ℝ} {B : Fin K → ℕ} (hB : ∀ k, 0 < B k)
    {F : EuclideanSpace ℝ (Fin s) → ℝ} {gradF : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s)}
    (hLip : TauCeti.HasLipschitzGrad L F gradF) (hFstar : ∀ w, Fstar ≤ F w) (hη : 0 < η)
    (h1 : 1 - L * η ≥ 0) (ℱ : Filtration ℕ mΩ) (𝒢 : Fin K → ℕ → Filtration ℕ mΩ)
    (wG : ℕ → Ω → EuclideanSpace ℝ (Fin s)) (stGrad : Fin K → ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin s))
    (hwG_next : ∀ t < T, ∀ ω, wG (t + 1) ω = ∑ k : Fin K,
      batchWeightVec B k • localUpdate η (fun j ↦ stGrad k t j ω) (wG t ω) 1)
    (hwG_meas : ∀ t < T, StronglyMeasurable[ℱ t] (wG t)) (hℱ𝒢 : ∀ k, ∀ t < T, ℱ t ≤ 𝒢 k t 0)
    (hwG_L2 : ∀ t < T, MemLp (fun ω ↦ gradF (wG t ω)) 2 μ)
    (hF0_int : Integrable (fun ω ↦ F (wG 0 ω)) μ)
    (hmd : ∀ k, ∀ t < T, IsMartingaleDifference
      (fun i ω ↦ stGrad k t i ω - gradF (localUpdate η (fun j ↦ stGrad k t j ω) (wG t ω) i))
      (𝒢 k t) μ) (hδ_L2 : ∀ k, ∀ t < T, ∀ i < 1, MemLp
      (fun ω ↦ stGrad k t i ω - gradF (localUpdate η (fun j ↦ stGrad k t j ω) (wG t ω) i)) 2 μ)
    (hδ_orth : ∀ t < T, ∀ k₁ k₂, k₁ ≠ k₂ → ∀ i₁ < 1, ∀ i₂ < 1,
      ∫ ω, ⟪stGrad k₁ t i₁ ω - gradF (localUpdate η (fun j ↦ stGrad k₁ t j ω) (wG t ω) i₁),
        stGrad k₂ t i₂ ω - gradF (localUpdate η (fun j ↦ stGrad k₂ t j ω) (wG t ω) i₂)⟫_ℝ ∂μ = 0)
    (hδ_var : ∀ k, ∀ t < T, ∀ i < 1,
      ∫ ω, ‖stGrad k t i ω - gradF (localUpdate η (fun j ↦ stGrad k t j ω) (wG t ω) i)‖ ^ 2 ∂μ ≤
        σg ^ 2 / (B k : ℝ)) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradF (wG t ω)‖ ^ 2 ∂μ ≤
      2 * (∫ ω, F (wG 0 ω) ∂μ - Fstar) / (η * T) +
        (L / (η * T)) * ∑ _t ∈ Finset.range T, idealErrorTerm K L η 1 σg (totalBatch B) := by
  have hBtot : 0 < totalBatch B :=
    totalBatch_def B ▸ Finset.sum_pos (fun k _ ↦ hB k) ⟨0, Finset.mem_univ 0⟩
  have hrate := convergenceRate_tau_one (mse := fun _ ↦ 0) hLip hFstar hη h1
    (fun _ _ ↦ sum_batchWeightVec hBtot) ℱ 𝒢 wG stGrad (fun _ _ ↦ 0)
    (fun t ht ω ↦ by simp only [add_zero]; exact hwG_next t ht ω) hwG_meas hℱ𝒢 hwG_L2 hF0_int
    hmd hδ_L2 hδ_orth hδ_var (fun _ _ ↦ MemLp.zero) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  refine hrate.trans_eq ?_; congr 2; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [wafelErrorTerm_def, idealErrorTerm_def, (batchWeightVec_dots hB).2]
  simp only [Nat.cast_one, sub_self, mul_zero, zero_mul, add_zero, mul_one, div_eq_mul_inv]; ring

/-- Repaired Theorem 2 of `arXiv:2409.07822v1` for general `τ ≥ 1`, using Young's inequality
instead of the invalid variance-splitting equalities in Appendix A, eqs. (905) and (945). -/
theorem convergenceRate_repaired {K s τ T : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L η σg Fstar : ℝ} {B : Fin K → ℕ} {α : ℕ → Fin K → ℝ} {mse : ℕ → ℝ}
    {F : EuclideanSpace ℝ (Fin s) → ℝ} {gradF : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s)}
    (hτ : 0 < τ) (hLip : TauCeti.HasLipschitzGrad L F gradF) (hFstar : ∀ w, Fstar ≤ F w)
    (hη : 0 < η) (hcond : 1 - L ^ 2 * η ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) - 2 * L * η * (τ : ℝ) ≥ 0)
    (hα0 : ∀ t < T, ∀ k, 0 ≤ α t k) (hα1 : ∀ t < T, ∑ k : Fin K, α t k = 1)
    (ℱ : Filtration ℕ mΩ) (𝒢 : Fin K → ℕ → Filtration ℕ mΩ) (wG : ℕ → Ω → EuclideanSpace ℝ (Fin s))
    (stGrad : Fin K → ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin s)) (err : ℕ → Ω → EuclideanSpace ℝ (Fin s))
    (hwG_next : ∀ t < T, ∀ ω, wG (t + 1) ω =
      (∑ k : Fin K, α t k • localUpdate η (fun j ↦ stGrad k t j ω) (wG t ω) τ) + err t ω)
    (hwG_meas : ∀ t < T, StronglyMeasurable[ℱ t] (wG t)) (hℱ𝒢 : ∀ k, ∀ t < T, ℱ t ≤ 𝒢 k t 0)
    (hwG_L2 : ∀ t < T, MemLp (fun ω ↦ gradF (wG t ω)) 2 μ)
    (hF0_int : Integrable (fun ω ↦ F (wG 0 ω)) μ)
    (hmd : ∀ k, ∀ t < T, IsMartingaleDifference
      (fun i ω ↦ stGrad k t i ω - gradF (localUpdate η (fun j ↦ stGrad k t j ω) (wG t ω) i))
      (𝒢 k t) μ) (hδ_L2 : ∀ k, ∀ t < T, ∀ i < τ, MemLp
      (fun ω ↦ stGrad k t i ω - gradF (localUpdate η (fun j ↦ stGrad k t j ω) (wG t ω) i)) 2 μ)
    (hδ_orth : ∀ t < T, ∀ k₁ k₂, k₁ ≠ k₂ → ∀ i₁ < τ, ∀ i₂ < τ,
      ∫ ω, ⟪stGrad k₁ t i₁ ω - gradF (localUpdate η (fun j ↦ stGrad k₁ t j ω) (wG t ω) i₁),
        stGrad k₂ t i₂ ω - gradF (localUpdate η (fun j ↦ stGrad k₂ t j ω) (wG t ω) i₂)⟫_ℝ ∂μ = 0)
    (hδ_var : ∀ k, ∀ t < T, ∀ i < τ,
      ∫ ω, ‖stGrad k t i ω - gradF (localUpdate η (fun j ↦ stGrad k t j ω) (wG t ω) i)‖ ^ 2 ∂μ ≤
        σg ^ 2 / (B k : ℝ))
    (herr_L2 : ∀ t < T, MemLp (err t) 2 μ) (herr_mse : ∀ t < T, ∫ ω, ‖err t ω‖ ^ 2 ∂μ ≤ mse t)
    (herr_orth : ∀ t < T, ∫ ω, ⟪gradF (wG t ω) - (L * η) •
      ∑ k : Fin K, α t k • ∑ i ∈ Finset.range τ, stGrad k t i ω, err t ω⟫_ℝ ∂μ = 0) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradF (wG t ω)‖ ^ 2 ∂μ ≤
      2 * (∫ ω, F (wG 0 ω) ∂μ - Fstar) / (η * τ * T) +
        (L / (η * τ * T)) *
          ∑ t ∈ Finset.range T, wafelRepairedErrorTerm L η τ σg B (mse t) (α t) := by
  refine iterate_oneRound_rate (mul_pos hη (Nat.cast_pos.mpr hτ)) hFstar hF0_int _ fun t ht hFt ↦ ?_
  have h1d := oneRound_descent_with_bias hLip hη.le (hα0 t ht) (hα1 t ht) (hwG_next t ht)
    (fun k ↦ (hwG_meas t ht).mono (hℱ𝒢 k t ht)) (hwG_L2 t ht) hFt (fun k ↦ hmd k t ht)
    (fun k ↦ hδ_L2 k t ht) (hδ_orth t ht) (fun k ↦ hδ_var k t ht) (herr_L2 t ht) (herr_mse t ht)
  have hdrop : 0 ≤ (η / 2) * (1 - L ^ 2 * η ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) -
      2 * L * η * (τ : ℝ)) * ∑ k : Fin K, α t k * ∑ i ∈ Finset.range τ,
        ∫ ω, ‖gradF (localUpdate η (fun j ↦ stGrad k t j ω) (wG t ω) i)‖ ^ 2 ∂μ :=
    mul_nonneg (mul_nonneg (div_nonneg hη.le zero_le_two) hcond) (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hα0 t ht k) (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))
  have hle := h1d.2; rw [herr_orth t ht, add_zero] at hle; exact ⟨h1d.1, by linarith⟩

/-- Repaired Corollary 1 of `arXiv:2409.07822v1` for error-free FedAvg for general `τ ≥ 1`. -/
theorem fedAvg_convergenceRate_repaired {K s τ T : ℕ} [NeZero K] {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {L η σg Fstar : ℝ}
    {B : Fin K → ℕ} (hB : ∀ k, 0 < B k) {F : EuclideanSpace ℝ (Fin s) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s)} (hτ : 0 < τ)
    (hLip : TauCeti.HasLipschitzGrad L F gradF) (hFstar : ∀ w, Fstar ≤ F w) (hη : 0 < η)
    (hcond : 1 - L ^ 2 * η ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) - 2 * L * η * (τ : ℝ) ≥ 0)
    (ℱ : Filtration ℕ mΩ) (𝒢 : Fin K → ℕ → Filtration ℕ mΩ) (wG : ℕ → Ω → EuclideanSpace ℝ (Fin s))
    (stGrad : Fin K → ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin s))
    (hwG_next : ∀ t < T, ∀ ω, wG (t + 1) ω = ∑ k : Fin K,
      batchWeightVec B k • localUpdate η (fun j ↦ stGrad k t j ω) (wG t ω) τ)
    (hwG_meas : ∀ t < T, StronglyMeasurable[ℱ t] (wG t)) (hℱ𝒢 : ∀ k, ∀ t < T, ℱ t ≤ 𝒢 k t 0)
    (hwG_L2 : ∀ t < T, MemLp (fun ω ↦ gradF (wG t ω)) 2 μ)
    (hF0_int : Integrable (fun ω ↦ F (wG 0 ω)) μ)
    (hmd : ∀ k, ∀ t < T, IsMartingaleDifference
      (fun i ω ↦ stGrad k t i ω - gradF (localUpdate η (fun j ↦ stGrad k t j ω) (wG t ω) i))
      (𝒢 k t) μ) (hδ_L2 : ∀ k, ∀ t < T, ∀ i < τ, MemLp
      (fun ω ↦ stGrad k t i ω - gradF (localUpdate η (fun j ↦ stGrad k t j ω) (wG t ω) i)) 2 μ)
    (hδ_orth : ∀ t < T, ∀ k₁ k₂, k₁ ≠ k₂ → ∀ i₁ < τ, ∀ i₂ < τ,
      ∫ ω, ⟪stGrad k₁ t i₁ ω - gradF (localUpdate η (fun j ↦ stGrad k₁ t j ω) (wG t ω) i₁),
        stGrad k₂ t i₂ ω - gradF (localUpdate η (fun j ↦ stGrad k₂ t j ω) (wG t ω) i₂)⟫_ℝ ∂μ = 0)
    (hδ_var : ∀ k, ∀ t < T, ∀ i < τ,
      ∫ ω, ‖stGrad k t i ω - gradF (localUpdate η (fun j ↦ stGrad k t j ω) (wG t ω) i)‖ ^ 2 ∂μ ≤
        σg ^ 2 / (B k : ℝ)) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradF (wG t ω)‖ ^ 2 ∂μ ≤
      2 * (∫ ω, F (wG 0 ω) ∂μ - Fstar) / (η * τ * T) + (L / (η * τ * T)) *
        ∑ _t ∈ Finset.range T, idealRepairedErrorTerm K L η τ σg (totalBatch B) := by
  have hBtot : 0 < totalBatch B :=
    totalBatch_def B ▸ Finset.sum_pos (fun k _ ↦ hB k) ⟨0, Finset.mem_univ 0⟩
  have hrate := convergenceRate_repaired (mse := fun _ ↦ 0) hτ hLip hFstar hη hcond
    (fun _ _ k ↦ batchWeightVec_nonneg B k) (fun _ _ ↦ sum_batchWeightVec hBtot) ℱ 𝒢 wG stGrad
    (fun _ _ ↦ 0) (fun t ht ω ↦ by simp only [add_zero]; exact hwG_next t ht ω) hwG_meas hℱ𝒢
    hwG_L2 hF0_int hmd hδ_L2 hδ_orth hδ_var (fun _ _ ↦ MemLp.zero) (fun _ _ ↦ by simp)
    (fun _ _ ↦ by simp)
  refine hrate.trans_eq ?_; congr 2; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [wafelRepairedErrorTerm_def, idealRepairedErrorTerm_def,
    (batchWeightVec_dots hB).1, (batchWeightVec_dots hB).2, add_zero, div_eq_mul_inv]; ring

end ConvergenceRates

/-! ### Batch-heterogeneity remarks (Section IV, Remarks 2, 3, 6, 7, 8, and repaired 9) -/

section BatchHeterogeneityRemarks

/-- Monotonicity of `wafelErrorTerm` in batch sizes, gradient variance bound `σg`, and MSE
(Section IV, Remark 2). -/
theorem wafelErrorTerm_mono {K : ℕ} {L η : ℝ} {τ : ℕ} (hL : 0 ≤ L) (hη : 0 ≤ η) (hτ : 1 ≤ τ)
    {σg₁ σg₂ : ℝ} (hσ : 0 ≤ σg₁) (hσ_le : σg₁ ≤ σg₂) {B₁ B₂ : Fin K → ℕ}
    (hB₁ : ∀ k, 0 < B₁ k) (hB_le : ∀ k, B₁ k ≤ B₂ k) {mse₁ mse₂ : ℝ} (hmse : mse₁ ≤ mse₂)
    {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) :
    wafelErrorTerm L η τ σg₁ B₂ mse₁ α ≤ wafelErrorTerm L η τ σg₂ B₁ mse₂ α := by
  have hinv : ∀ k, invBatchVec B₂ k ≤ invBatchVec B₁ k := fun k ↦ by
    rw [invBatchVec_apply, invBatchVec_apply]
    exact inv_anti₀ (Nat.cast_pos.mpr (hB₁ k)) (Nat.cast_le.mpr (hB_le k))
  have hlin : α ⬝ᵥ invBatchVec B₂ ≤ α ⬝ᵥ invBatchVec B₁ :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hinv k) (hα k)
  have hquad : α ⬝ᵥ (Matrix.diagonal (invBatchVec B₂) *ᵥ α) ≤
      α ⬝ᵥ (Matrix.diagonal (invBatchVec B₁) *ᵥ α) := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hα k)
    exact mul_le_mul_of_nonneg_right (hinv k) (hα k)
  have hlin_nn : 0 ≤ α ⬝ᵥ invBatchVec B₂ :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hα k) (by rw [invBatchVec_apply]; positivity)
  have hquad_nn : 0 ≤ α ⬝ᵥ (Matrix.diagonal (invBatchVec B₂) *ᵥ α) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, invBatchVec_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hα k) (mul_nonneg (by positivity) (hα k))
  have hτ1 : (0 : ℝ) ≤ (τ : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hτ)
  have hsq : σg₁ ^ 2 ≤ σg₂ ^ 2 := pow_le_pow_left₀ hσ hσ_le 2
  rw [wafelErrorTerm_def, wafelErrorTerm_def]
  refine add_le_add (add_le_add ?_ ?_) hmse
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hsq (by positivity)) hlin hlin_nn (by positivity)
  · exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hsq (sq_nonneg η))
      le_rfl (Nat.cast_nonneg τ) (by positivity)) hquad hquad_nn (by positivity)

/-- Relative scaling ratio between the linear and quadratic batch-mismatch coefficients in
`wafelErrorTerm_sub_idealErrorTerm` equals `L * η * ((τ - 1) / 2)` (Section IV, Remark 6). -/
theorem wafelErrorTerm_mismatch_scaling_ratio (L η σg : ℝ) (τ : ℕ)
    (hη : η ≠ 0) (hσ : σg ≠ 0) (hτ : 0 < τ) :
    (L * η ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2) * σg ^ 2) / (η ^ 2 * σg ^ 2 * (τ : ℝ)) =
      L * η * (((τ : ℝ) - 1) / 2) := by
  have hτ0 : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hτ.ne'
  field_simp

/-- Difference `I_t(α) - I` between the WAFeL error term and the ideal FedAvg error term
(Section IV, Remark 3). -/
theorem wafelErrorTerm_sub_idealErrorTerm (K : ℕ) (L η : ℝ) (τ : ℕ) (σg : ℝ) (B : Fin K → ℕ)
    (mseVal : ℝ) (α : Fin K → ℝ) :
    wafelErrorTerm L η τ σg B mseVal α - idealErrorTerm K L η τ σg (totalBatch B) =
      L * η ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2) * σg ^ 2 *
          (α ⬝ᵥ invBatchVec B - (K : ℝ) / (totalBatch B : ℝ)) +
        η ^ 2 * σg ^ 2 * (τ : ℝ) *
          (α ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ α) - (totalBatch B : ℝ)⁻¹) + mseVal := by
  rw [wafelErrorTerm_def, idealErrorTerm_def, div_eq_mul_inv]; ring

/-- For equal batch sizes `B k = B 0`, the linear batch-mismatch term vanishes and the quadratic
mismatch reduces to `(B 0 : ℝ)⁻¹ * (∑ k, α k ^ 2 - (K : ℝ)⁻¹) ≥ 0` (Section IV, Remark 7). -/
theorem mismatch_equal_batch {K : ℕ} [NeZero K] {B : Fin K → ℕ}
    (hB_eq : ∀ k : Fin K, B k = B 0) {α : Fin K → ℝ} (hα1 : ∑ k : Fin K, α k = 1) :
    α ⬝ᵥ invBatchVec B - (K : ℝ) / (totalBatch B : ℝ) = 0 ∧
    α ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ α) - (totalBatch B : ℝ)⁻¹ =
      (B 0 : ℝ)⁻¹ * (∑ k : Fin K, α k ^ 2 - (K : ℝ)⁻¹) ∧
    0 ≤ (B 0 : ℝ)⁻¹ * (∑ k : Fin K, α k ^ 2 - (K : ℝ)⁻¹) := by
  have htot : (totalBatch B : ℝ) = (K : ℝ) * (B 0 : ℝ) := by
    rw [totalBatch_def, Nat.cast_sum]; simp [hB_eq, Finset.sum_const, nsmul_eq_mul]
  have h1 : α ⬝ᵥ invBatchVec B = (B 0 : ℝ)⁻¹ := by
    simp only [dotProduct, invBatchVec_apply, hB_eq, ← Finset.sum_mul, hα1, one_mul]
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have h2 : (K : ℝ) / (totalBatch B : ℝ) = (B 0 : ℝ)⁻¹ := by
    by_cases hB0 : (B 0 : ℝ) = 0 <;> [simp [htot, hB0]; (rw [htot]; field_simp)]
  have hq : α ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ α) = (B 0 : ℝ)⁻¹ * ∑ k : Fin K, α k ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal, invBatchVec_apply, hB_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin K))) (f := α)
  simp only [Finset.card_univ, Fintype.card_fin, hα1, one_pow] at hcs
  refine ⟨by rw [h1, h2, sub_self], by rw [hq, htot, mul_inv, mul_comm (K : ℝ)⁻¹]; ring,
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sub_nonneg.mpr
      (by simpa only [one_div] using (div_le_iff₀' (Nat.cast_pos.mpr (NeZero.pos K))).mpr hcs))⟩

/-- When `τ = 1`, the linear batch-mismatch term vanishes from `wafelErrorTerm`
(Section IV, Remark 8). -/
theorem wafelErrorTerm_tau_one (K : ℕ) (L η σg : ℝ) (B : Fin K → ℕ) (mseVal : ℝ) (α : Fin K → ℝ) :
    wafelErrorTerm L η 1 σg B mseVal α =
      η ^ 2 * σg ^ 2 * (α ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ α)) + mseVal ∧
    wafelErrorTerm L η 1 σg B mseVal α - idealErrorTerm K L η 1 σg (totalBatch B) =
      η ^ 2 * σg ^ 2 * (α ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ α) - (totalBatch B : ℝ)⁻¹) +
        mseVal :=
  ⟨by rw [wafelErrorTerm_def]; simp,
   by rw [wafelErrorTerm_def, idealErrorTerm_def, div_eq_mul_inv]; simp; ring⟩

/-- For positive batch sizes `B k > 0` and weights summing to `1`, `batchWeightVec B` uniquely
minimizes the quadratic mismatch term `α ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ α)`
(Section IV, repaired Remark 9). -/
theorem batchWeightVec_minimizes_quad_mismatch {K : ℕ} [NeZero K] {B : Fin K → ℕ}
    (hB : ∀ k, 0 < B k) {α : Fin K → ℝ} (hα1 : ∑ k : Fin K, α k = 1) :
    α ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ α) - (totalBatch B : ℝ)⁻¹ =
      ∑ k : Fin K, (B k : ℝ)⁻¹ * (α k - batchWeightVec B k) ^ 2 ∧
    (totalBatch B : ℝ)⁻¹ ≤ α ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ α) ∧
    (α ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ α) = (totalBatch B : ℝ)⁻¹ ↔
      α = batchWeightVec B) := by
  have hBtot0 : (totalBatch B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (by rw [totalBatch_def]; exact (Finset.sum_pos (fun k _ ↦ hB k) ⟨0, Finset.mem_univ 0⟩).ne')
  have hsq : α ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ α) - (totalBatch B : ℝ)⁻¹ =
      ∑ k : Fin K, (B k : ℝ)⁻¹ * (α k - batchWeightVec B k) ^ 2 := by
    rw [Finset.sum_congr rfl fun k _ ↦ show (B k : ℝ)⁻¹ * (α k - batchWeightVec B k) ^ 2 =
        α k * ((B k : ℝ)⁻¹ * α k) - 2 * (totalBatch B : ℝ)⁻¹ * α k +
          (B k : ℝ) / (totalBatch B : ℝ) ^ 2 from by
      have hBk0 : (B k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hB k).ne'; rw [batchWeightVec_apply]
      field_simp; ring]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
      hα1, mul_one, ← Nat.cast_sum, ← totalBatch_def]
    simp only [dotProduct, Matrix.mulVec_diagonal, invBatchVec_apply]; field_simp; ring
  have hnn : 0 ≤ ∑ k : Fin K, (B k : ℝ)⁻¹ * (α k - batchWeightVec B k) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sq_nonneg _)
  refine ⟨hsq, by linarith, ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]; exact (batchWeightVec_dots hB).2⟩⟩
  have h0 : ∑ k : Fin K, (B k : ℝ)⁻¹ * (α k - batchWeightVec B k) ^ 2 = 0 := by linarith
  have hmem := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sq_nonneg _)).mp h0
  ext k; exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp
    (hmem k (Finset.mem_univ k))).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (hB k).ne'))))

/-- When `τ = 1` and estimation error vanishes (`mseVal = 0`), `batchWeightVec B` minimizes
`wafelErrorTerm` and recovers `idealErrorTerm` (Section IV, repaired Remark 9). -/
theorem batchWeightVec_minimizes_error_of_tau_one {K : ℕ} [NeZero K] (L η σg : ℝ)
    {B : Fin K → ℕ} (hB : ∀ k, 0 < B k) {α : Fin K → ℝ} (hα1 : ∑ k : Fin K, α k = 1) :
    wafelErrorTerm L η 1 σg B 0 (batchWeightVec B) = idealErrorTerm K L η 1 σg (totalBatch B) ∧
    wafelErrorTerm L η 1 σg B 0 (batchWeightVec B) ≤ wafelErrorTerm L η 1 σg B 0 α := by
  rw [(wafelErrorTerm_tau_one K L η σg B 0 (batchWeightVec B)).1,
    (wafelErrorTerm_tau_one K L η σg B 0 α).1, (batchWeightVec_dots hB).2, add_zero, add_zero]
  exact ⟨by rw [idealErrorTerm_def, div_eq_mul_inv]; simp; ring, mul_le_mul_of_nonneg_left
    (batchWeightVec_minimizes_quad_mismatch hB hα1).2.1 (mul_nonneg (sq_nonneg η) (sq_nonneg σg))⟩

/-- For equal positive batch sizes `B k = B 0` and vanishing estimation error (`mseVal = 0`),
`batchWeightVec B` minimizes `wafelErrorTerm` and recovers `idealErrorTerm`
(Section IV, repaired Remark 9). -/
theorem batchWeightVec_minimizes_error_of_equal_batch {K : ℕ} [NeZero K] (L η : ℝ) (τ : ℕ)
    (σg : ℝ) {B : Fin K → ℕ} (hB : ∀ k, 0 < B k) (hB_eq : ∀ k : Fin K, B k = B 0)
    {α : Fin K → ℝ} (hα1 : ∑ k : Fin K, α k = 1) :
    wafelErrorTerm L η τ σg B 0 (batchWeightVec B) = idealErrorTerm K L η τ σg (totalBatch B) ∧
    wafelErrorTerm L η τ σg B 0 (batchWeightVec B) ≤ wafelErrorTerm L η τ σg B 0 α := by
  have hlin : α ⬝ᵥ invBatchVec B = batchWeightVec B ⬝ᵥ invBatchVec B := by
    have h1 := (mismatch_equal_batch hB_eq hα1).1; rw [(batchWeightVec_dots hB).1]; linarith
  refine ⟨by rw [wafelErrorTerm_def, idealErrorTerm_def, (batchWeightVec_dots hB).1,
      (batchWeightVec_dots hB).2, add_zero, div_eq_mul_inv]; ring, ?_⟩
  rw [wafelErrorTerm_def, wafelErrorTerm_def, hlin, add_zero, add_zero]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (mul_nonneg (sq_nonneg η) (sq_nonneg σg)) (Nat.cast_nonneg τ)))
  rw [(batchWeightVec_dots hB).2]; exact (batchWeightVec_minimizes_quad_mismatch hB hα1).2.1

end BatchHeterogeneityRemarks

/-! ### Concrete joint non-vacuity witness -/

section Witness

private abbrev WΩ := Fin 10 → Bool
private def wProj (n : ℕ) (ω : WΩ) : WΩ := fun j ↦ if j.1 < n then ω j else false
private abbrev wSigma (n : ℕ) : MeasurableSpace WΩ := MeasurableSpace.comap (wProj n) inferInstance
private noncomputable def wMu : Measure WΩ := ((2 ^ 10 : ℝ≥0∞)⁻¹) • Measure.count
private def wFlip (j : Fin 10) (ω : WΩ) : WΩ := fun i ↦ if i = j then !(ω j) else ω i

private lemma measurable_wProj (n : ℕ) : Measurable (wProj n) := measurable_pi_iff.mpr fun j ↦
  if h : j.1 < n then by simp only [wProj, h, ↓reduceIte]; exact measurable_pi_apply j
  else by simp only [wProj, h, ↓reduceIte]; exact measurable_const

private lemma wSigma_le (n : ℕ) : wSigma n ≤ (inferInstance : MeasurableSpace WΩ) :=
  measurable_iff_comap_le.mp (measurable_wProj n)

private lemma wSigma_mono {n m : ℕ} (hnm : n ≤ m) : wSigma n ≤ wSigma m := by
  have hc : wProj n = wProj n ∘ wProj m := by
    ext ω j; dsimp [wProj]; split_ifs <;> [rfl; omega; rfl]
  rw [wSigma, hc]
  exact measurable_iff_comap_le.mp ((measurable_wProj n).comp (measurable_iff_comap_le.mpr le_rfl))

private lemma stronglyMeasurable_of_wProj {n : ℕ} {g : WΩ → EuclideanSpace ℝ (Fin 1)}
    (hg : ∀ ω, g (wProj n ω) = g ω) : StronglyMeasurable[wSigma n] g := by
  have hm : Measurable g := fun s _ ↦ (Set.toFinite (g ⁻¹' s)).measurableSet
  rw [show g = g ∘ wProj n from funext fun ω ↦ (hg ω).symm]
  exact (hm.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable

private lemma memLp_wMu {μ : Measure WΩ} [IsProbabilityMeasure μ]
    (g : WΩ → EuclideanSpace ℝ (Fin 1)) : MemLp g 2 μ :=
  MemLp.of_bound (Measurable.aestronglyMeasurable fun s _ ↦ (Set.toFinite (g ⁻¹' s)).measurableSet)
    (∑ ω₀ : WΩ, ‖g ω₀‖)
    (ae_of_all _ fun ω ↦ Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ ω))

private lemma isProbabilityMeasure_wMu : IsProbabilityMeasure wMu := ⟨by
  rw [wMu, smul_apply, smul_eq_mul, Measure.count_apply_finite _ (Set.toFinite _),
    Set.Finite.toFinset_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, show ((2 ^ 10 : ℕ) : ℝ≥0∞) = (2 ^ 10 : ℝ≥0∞) by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

private lemma integral_wMu_eq_zero_of_wFlip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {j : Fin 10} {f : WΩ → E} (hf : ∀ ω, f (wFlip j ω) = -f ω) :
    ∫ ω, f ω ∂wMu = 0 := by
  have hinv : Function.Involutive (wFlip j) := fun ω ↦ by
    ext i; by_cases h : i = j <;> simp [wFlip, h]
  rw [wMu, integral_smul_measure, integral_count]
  have hs := Equiv.sum_comp hinv.toPerm f
  simp only [Function.Involutive.coe_toPerm, hf, Finset.sum_neg_distrib] at hs
  have h2 : (2 : ℝ) • ∑ ω : WΩ, f ω = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hs.symm
  rw [(smul_eq_zero.mp h2).resolve_left two_ne_zero, smul_zero]

private lemma condExp_wMu_eq_zero_of_wFlip {n : ℕ} {j : Fin 10} (hjn : n ≤ j.1)
    {f : WΩ → EuclideanSpace ℝ (Fin 1)} (hf : ∀ ω, f (wFlip j ω) = -f ω) :
    wMu[f | wSigma n] =ᵐ[wMu] 0 := by
  let : IsProbabilityMeasure wMu := isProbabilityMeasure_wMu
  symm; refine ae_eq_condExp_of_forall_setIntegral_eq (wSigma_le n) Integrable.of_finite
    (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_) aestronglyMeasurable_zero
  rw [show (∫ x in s, (0 : WΩ → EuclideanSpace ℝ (Fin 1)) x ∂wMu) = 0 by simp,
    ← integral_indicator (wSigma_le n _ hs)]
  symm; obtain ⟨t, _, rfl⟩ := hs
  refine integral_wMu_eq_zero_of_wFlip (j := j) fun ω ↦ ?_
  have hw : wProj n (wFlip j ω) = wProj n ω := by
    ext i; dsimp [wProj, wFlip]; split_ifs <;> [omega; rfl; rfl]
  have hm : wFlip j ω ∈ wProj n ⁻¹' t ↔ ω ∈ wProj n ⁻¹' t := by simp [hw]
  by_cases h : ω ∈ wProj n ⁻¹' t <;> simp [h, hm, hf ω]

private def wRad (j : Fin 10) (c : ℝ) (ω : WΩ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ if ω j then c else -c)

private lemma wRad_wFlip_self (j : Fin 10) (c : ℝ) (ω : WΩ) :
    wRad j c (wFlip j ω) = -wRad j c ω := by
  ext _; rw [PiLp.neg_apply]; change (if wFlip j ω j then c else -c) = -(if ω j then c else -c)
  have hj : wFlip j ω j = !(ω j) := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  rw [hj]; cases ω j <;> simp

private lemma norm_wRad_sq (j : Fin 10) (c : ℝ) (ω : WΩ) : ‖wRad j c ω‖ ^ 2 = c ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [wRad]

private def wNoise (k : Fin 2) (t i : ℕ) (ω : WΩ) : EuclideanSpace ℝ (Fin 1) :=
  if _ : t < 2 then if _ : i < 2 then
    wRad ⟨5 * t + 2 * i + k.1, by omega⟩ (if k.1 = 0 then 2 else 1) ω else 0 else 0

private def wErr (t : ℕ) (ω : WΩ) : EuclideanSpace ℝ (Fin 1) :=
  if _ : t < 2 then wRad ⟨5 * t + 4, by omega⟩ (1 / 2) ω else 0

private def wGradLoc (η : ℝ) (ns : ℕ → EuclideanSpace ℝ (Fin 1))
    (w0 : EuclideanSpace ℝ (Fin 1)) : ℕ → EuclideanSpace ℝ (Fin 1)
  | 0 => w0 | i + 1 => let wi := wGradLoc η ns w0 i; wi - η • (wi + ns i)

private def wStGradLoc (η : ℝ) (ns : ℕ → EuclideanSpace ℝ (Fin 1))
    (w0 : EuclideanSpace ℝ (Fin 1)) (i : ℕ) : EuclideanSpace ℝ (Fin 1) := wGradLoc η ns w0 i + ns i

private lemma localUpdate_wStGradLoc (η : ℝ) (ns : ℕ → EuclideanSpace ℝ (Fin 1))
    (w0 : EuclideanSpace ℝ (Fin 1)) (i : ℕ) :
    localUpdate η (fun j ↦ wStGradLoc η ns w0 j) w0 i = wGradLoc η ns w0 i := by
  induction i with | zero => rfl | succ i ih => rw [localUpdate_succ, ih]; rfl

private def wTraj (τ : ℕ) : ℕ → WΩ → EuclideanSpace ℝ (Fin 1)
  | 0, _ => WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  | t + 1, ω => (∑ k : Fin 2, (1 / 2 : ℝ) • localUpdate (1 / 8)
      (fun j ↦ wStGradLoc (1 / 8) (fun m ↦ wNoise k t m ω) (wTraj τ t ω) j)
      (wTraj τ t ω) τ) + wErr t ω

/-- Concrete non-vacuity witness on a `10`-bit fair-coin probability space (`K = 2, s = 1,
τ = 2, T = 2`, quadratic loss `w ↦ ‖w‖ ^ 2 / 2` with `L = 1`, batch sizes `![1, 4]`, non-ideal
weights `α _ = ![1 / 2, 1 / 2]`, and nonzero aggregation error `‖err t ω‖ = 1 / 2`) verifying all
hypotheses and conclusions of both `convergenceRate_repaired` and `convergenceRate_tau_one` hold
jointly on non-degenerate trajectories. -/
theorem exists_joint_convergenceRate_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (F : EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (L η σg Fstar : ℝ) (B : Fin 2 → ℕ) (α : ℕ → Fin 2 → ℝ) (mse : ℕ → ℝ)
      (ℱ : Filtration ℕ mΩ) (𝒢 : Fin 2 → ℕ → Filtration ℕ mΩ)
      (wG₁ wG₂ : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
      (stGrad₁ stGrad₂ : Fin 2 → ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin 1))
      (err : ℕ → Ω → EuclideanSpace ℝ (Fin 1)),
      TauCeti.HasLipschitzGrad L F gradF ∧ (∀ w, Fstar ≤ F w) ∧ 0 < η ∧ 1 - L * η ≥ 0 ∧
      1 - L ^ 2 * η ^ 2 * (2 : ℝ) * ((2 : ℝ) - 1) - 2 * L * η * (2 : ℝ) ≥ 0 ∧
      (∀ t < 2, ∀ k, 0 ≤ α t k) ∧ (∀ t < 2, ∑ k : Fin 2, α t k = 1) ∧
      α 0 ≠ batchWeightVec B ∧ (∀ t < 2, ∀ ω, err t ω ≠ 0) ∧ wG₁ 0 ≠ 0 ∧ wG₂ 0 ≠ 0 ∧
      (∀ t < 2, ∀ ω, wG₁ (t + 1) ω =
        (∑ k : Fin 2, α t k • localUpdate η (fun j ↦ stGrad₁ k t j ω) (wG₁ t ω) 1) + err t ω) ∧
      (∀ t < 2, ∀ ω, wG₂ (t + 1) ω =
        (∑ k : Fin 2, α t k • localUpdate η (fun j ↦ stGrad₂ k t j ω) (wG₂ t ω) 2) + err t ω) ∧
      (∀ t < 2, StronglyMeasurable[ℱ t] (wG₁ t) ∧ StronglyMeasurable[ℱ t] (wG₂ t)) ∧
      (∀ k, ∀ t < 2, ℱ t ≤ 𝒢 k t 0) ∧
      (∀ t < 2, MemLp (fun ω ↦ gradF (wG₁ t ω)) 2 μ ∧ MemLp (fun ω ↦ gradF (wG₂ t ω)) 2 μ) ∧
      Integrable (fun ω ↦ F (wG₁ 0 ω)) μ ∧ Integrable (fun ω ↦ F (wG₂ 0 ω)) μ ∧
      (∀ k, ∀ t < 2, IsMartingaleDifference (fun i ω ↦ stGrad₁ k t i ω -
          gradF (localUpdate η (fun j ↦ stGrad₁ k t j ω) (wG₁ t ω) i)) (𝒢 k t) μ ∧
        IsMartingaleDifference (fun i ω ↦ stGrad₂ k t i ω -
          gradF (localUpdate η (fun j ↦ stGrad₂ k t j ω) (wG₂ t ω) i)) (𝒢 k t) μ) ∧
      (∀ t < 2, ∀ k₁ k₂, k₁ ≠ k₂ → ∀ i₁ < 2, ∀ i₂ < 2, ∫ ω, ⟪
        stGrad₂ k₁ t i₁ ω - gradF (localUpdate η (fun j ↦ stGrad₂ k₁ t j ω) (wG₂ t ω) i₁),
        stGrad₂ k₂ t i₂ ω - gradF (localUpdate η (fun j ↦ stGrad₂ k₂ t j ω) (wG₂ t ω) i₂)⟫_ℝ ∂μ =
          0) ∧
      (∀ k, ∀ t < 2, ∀ i < 2, ∫ ω, ‖stGrad₂ k t i ω -
        gradF (localUpdate η (fun j ↦ stGrad₂ k t j ω) (wG₂ t ω) i)‖ ^ 2 ∂μ ≤
          σg ^ 2 / (B k : ℝ)) ∧
      (∀ t < 2, MemLp (err t) 2 μ ∧ ∫ ω, ‖err t ω‖ ^ 2 ∂μ ≤ mse t) ∧
      (2 : ℝ)⁻¹ * ∑ t ∈ Finset.range 2, ∫ ω, ‖gradF (wG₁ t ω)‖ ^ 2 ∂μ ≤
        2 * (∫ ω, F (wG₁ 0 ω) ∂μ - Fstar) / (η * 2) +
          (L / (η * 2)) * ∑ t ∈ Finset.range 2, wafelErrorTerm L η 1 σg B (mse t) (α t) ∧
      (2 : ℝ)⁻¹ * ∑ t ∈ Finset.range 2, ∫ ω, ‖gradF (wG₂ t ω)‖ ^ 2 ∂μ ≤
        2 * (∫ ω, F (wG₂ 0 ω) ∂μ - Fstar) / (η * 2 * 2) + (L / (η * 2 * 2)) *
          ∑ t ∈ Finset.range 2, wafelRepairedErrorTerm L η 2 σg B (mse t) (α t) := by
  let : IsProbabilityMeasure wMu := isProbabilityMeasure_wMu
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ ‖w‖ ^ 2 / 2
  let gradF : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
  let B : Fin 2 → ℕ := ![1, 4]; let α : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  let mse : ℕ → ℝ := fun _ ↦ 1 / 4
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace WΩ) :=
    ⟨fun t ↦ wSigma (5 * t), fun _ _ h ↦ wSigma_mono (Nat.mul_le_mul_left 5 h),
     fun t ↦ wSigma_le (5 * t)⟩
  let 𝒢 : Fin 2 → ℕ → Filtration ℕ (inferInstance : MeasurableSpace WΩ) := fun k t ↦
    ⟨fun i ↦ wSigma (5 * t + 2 * i + k.1), fun _ _ h ↦ wSigma_mono (by omega),
     fun i ↦ wSigma_le (5 * t + 2 * i + k.1)⟩
  let stG (τ : ℕ) (k : Fin 2) (t i : ℕ) (ω : WΩ) :=
    wStGradLoc (1 / 8) (fun m ↦ wNoise k t m ω) (wTraj τ t ω) i
  have hLip : TauCeti.HasLipschitzGrad 1 F gradF := TauCeti.hasLipschitzGrad_half_norm_sq
  have hnoise_p (k : Fin 2) (t i n : ℕ) (ω : WΩ) (h : 5 * t + 2 * i + k.1 < n) :
      wNoise k t i (wProj n ω) = wNoise k t i ω := by
    by_cases ht : t < 2 <;> [by_cases hi : i < 2; simp [wNoise, ht]]
    · simp only [wNoise, ht, hi, ↓reduceDIte]; ext _; simp [wRad, wProj, h]
    · simp [wNoise, ht, hi]
  have herr_p (t n : ℕ) (ω : WΩ) (h : 5 * t + 4 < n) : wErr t (wProj n ω) = wErr t ω := by
    by_cases ht : t < 2
    · simp only [wErr, ht, ↓reduceDIte]; ext _; simp [wRad, wProj, h]
    · simp [wErr, ht]
  have hgrad_p (k : Fin 2) (t n i : ℕ) (w0 : WΩ → EuclideanSpace ℝ (Fin 1))
      (hw0 : ∀ ω, w0 (wProj n ω) = w0 ω) (hlt : ∀ j < i, 5 * t + 2 * j + k.1 < n) (ω : WΩ) :
      wGradLoc (1 / 8) (fun j ↦ wNoise k t j (wProj n ω)) (w0 (wProj n ω)) i =
        wGradLoc (1 / 8) (fun j ↦ wNoise k t j ω) (w0 ω) i := by
    induction i with | zero => exact hw0 ω | succ i ih =>
      simp only [wGradLoc]
      rw [ih (fun j hj ↦ hlt j (Nat.lt_succ_of_lt hj)), hnoise_p k t i n ω (hlt i (by omega))]
  have hproj_comp (a b : ℕ) (hab : a ≤ b) (ω : WΩ) : wProj a (wProj b ω) = wProj a ω := by
    ext j; dsimp [wProj]; split_ifs <;> [rfl; omega; rfl]
  have hwTraj_p (τ : ℕ) (hτ : τ ≤ 2) (t : ℕ) :
      ∀ ω : WΩ, wTraj τ t (wProj (5 * t) ω) = wTraj τ t ω := by
    induction t with
    | zero => intro ω; rfl
    | succ t ih =>
      intro ω
      have hup (ω' : WΩ) : wTraj τ t (wProj (5 * (t + 1)) ω') = wTraj τ t ω' := by
        rw [← ih (wProj (5 * (t + 1)) ω'), hproj_comp _ _ (by omega), ih]
      dsimp only [wTraj]; rw [herr_p t (5 * (t + 1)) ω (by omega)]; congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [localUpdate_wStGradLoc, localUpdate_wStGradLoc,
          hgrad_p k t (5 * (t + 1)) τ (wTraj τ t) hup (fun j hj ↦ by omega)]
  have hδ_eq (τ : ℕ) (k : Fin 2) (t i : ℕ) (ω : WΩ) : stG τ k t i ω -
      gradF (localUpdate (1 / 8) (fun j ↦ stG τ k t j ω) (wTraj τ t ω) i) = wNoise k t i ω := by
    dsimp only [stG, gradF, id_eq]; rw [localUpdate_wStGradLoc]; dsimp [wStGradLoc]; abel
  have hmd (τ : ℕ) (k : Fin 2) (t : ℕ) (ht : t < 2) : IsMartingaleDifference (fun i ω ↦
      stG τ k t i ω - gradF (localUpdate (1 / 8) (fun j ↦ stG τ k t j ω) (wTraj τ t ω) i))
      (𝒢 k t) wMu := by
    simp_rw [hδ_eq]
    refine isMartingaleDifference_iff.mpr ⟨fun i ↦ ?_, fun _ ↦ Integrable.of_finite, fun i ↦ ?_⟩
    · by_cases hi : i < 2
      · exact stronglyMeasurable_of_wProj fun ω ↦ hnoise_p k t i _ ω (by omega)
      · rw [show wNoise k t i = 0 from funext fun ω ↦ by simp [wNoise, ht, hi]]
        exact stronglyMeasurable_zero
    · by_cases hi : i < 2
      · exact condExp_wMu_eq_zero_of_wFlip (j := ⟨5 * t + 2 * i + k.1, by omega⟩) (by simp)
          fun ω ↦ by simp only [wNoise, ht, hi, ↓reduceDIte, wRad_wFlip_self]
      · rw [show wNoise k t i = 0 from funext fun ω ↦ by simp [wNoise, ht, hi], condExp_zero]
  have ho (τ : ℕ) (_ : τ ≤ 2) (t : ℕ) (ht : t < 2) (k₁ k₂ : Fin 2) (hne : k₁ ≠ k₂)
      (i₁ : ℕ) (hi₁ : i₁ < 2) (i₂ : ℕ) (hi₂ : i₂ < 2) :
      ∫ ω, ⟪stG τ k₁ t i₁ ω - gradF (localUpdate (1 / 8) (fun j ↦ stG τ k₁ t j ω)
        (wTraj τ t ω) i₁), stG τ k₂ t i₂ ω - gradF (localUpdate (1 / 8) (fun j ↦ stG τ k₂ t j ω)
        (wTraj τ t ω) i₂)⟫_ℝ ∂wMu = 0 := by
    simp_rw [hδ_eq]
    have hneq : (⟨5 * t + 2 * i₁ + k₁.1, by omega⟩ : Fin 10) ≠ ⟨5 * t + 2 * i₂ + k₂.1, by omega⟩ :=
      fun heq ↦ by have hv := congrArg Fin.val heq; simp at hv; have := Fin.val_ne_of_ne hne; omega
    refine integral_wMu_eq_zero_of_wFlip (j := ⟨5 * t + 2 * i₁ + k₁.1, by omega⟩) fun ω ↦ ?_
    simp only [wNoise, ht, hi₁, hi₂, ↓reduceDIte, wRad_wFlip_self]
    rw [show wRad ⟨5 * t + 2 * i₂ + k₂.1, _⟩ (if k₂.1 = 0 then 2 else 1) (wFlip _ ω) =
        wRad ⟨5 * t + 2 * i₂ + k₂.1, _⟩ (if k₂.1 = 0 then 2 else 1) ω from by
      ext _; simp [wRad, wFlip, hneq.symm], inner_neg_left]
  have hv (τ : ℕ) (_ : τ ≤ 2) (k : Fin 2) (t : ℕ) (ht : t < 2) (i : ℕ) (hi : i < 2) :
      ∫ ω, ‖stG τ k t i ω - gradF (localUpdate (1 / 8) (fun j ↦ stG τ k t j ω) (wTraj τ t ω) i)‖ ^ 2
        ∂wMu ≤ (2 : ℝ) ^ 2 / (B k : ℝ) := by
    simp_rw [hδ_eq]
    refine (integral_mono Integrable.of_finite (integrable_const ((2 : ℝ) ^ 2 / (B k : ℝ)))
      fun ω ↦ ?_).trans_eq (by simp [integral_const])
    simp only [wNoise, ht, hi, ↓reduceDIte, norm_wRad_sq]
    match k with | ⟨0, _⟩ => norm_num [B] | ⟨1, _⟩ => norm_num [B] | ⟨_ + 2, hk⟩ => omega
  have herr_mse (t : ℕ) (ht : t < 2) : ∫ ω, ‖wErr t ω‖ ^ 2 ∂wMu ≤ mse t := by
    simp_rw [show ∀ ω, ‖wErr t ω‖ ^ 2 = 1 / 4 from fun ω ↦ by
      simp only [wErr, ht, ↓reduceDIte, norm_wRad_sq]; norm_num, integral_const]; norm_num [mse]
  have herr_orth (τ : ℕ) (hτ : τ ≤ 2) (t : ℕ) (ht : t < 2) :
      ∫ ω, ⟪gradF (wTraj τ t ω) - ((1 : ℝ) * (1 / 8)) •
        ∑ k : Fin 2, α t k • ∑ i ∈ Finset.range τ, stG τ k t i ω, wErr t ω⟫_ℝ ∂wMu = 0 :=
    have hup (ω' : WΩ) : wTraj τ t (wProj (5 * t + 4) ω') = wTraj τ t ω' := by
      rw [← hwTraj_p τ hτ t (wProj (5 * t + 4) ω'), hproj_comp _ _ (by omega), hwTraj_p τ hτ t]
    integral_inner_grad_sub_smul_err_eq_zero (wSigma_le (5 * t + 4)) hLip (α t)
      (stronglyMeasurable_of_wProj hup) (fun k i hi ↦ stronglyMeasurable_of_wProj fun ω ↦ by
        dsimp only [stG, wStGradLoc]
        rw [hgrad_p k t (5 * t + 4) i (wTraj τ t) hup (fun j hj ↦ by omega),
          hnoise_p k t i (5 * t + 4) ω (by omega)])
      (memLp_wMu _) (fun _ _ _ ↦ memLp_wMu _) (memLp_wMu _) (condExp_wMu_eq_zero_of_wFlip
        (j := ⟨5 * t + 4, by omega⟩) (by simp) fun ω ↦ by
          simp only [wErr, ht, ↓reduceDIte, wRad_wFlip_self])
  have hwGm (τ : ℕ) (hτ : τ ≤ 2) (t : ℕ) (_ : t < 2) : StronglyMeasurable[ℱ t] (wTraj τ t) :=
    stronglyMeasurable_of_wProj (hwTraj_p τ hτ t)
  have hℱ𝒢 (k : Fin 2) (t : ℕ) (_ : t < 2) : ℱ t ≤ 𝒢 k t 0 := wSigma_mono (by omega)
  have hrate₁ := convergenceRate_tau_one (T := 2) hLip (fun _ ↦ by dsimp [F]; positivity)
    (by norm_num) (by norm_num) (fun _ _ ↦ by norm_num [α]) ℱ 𝒢 (wTraj 1) (stG 1) wErr
    (fun _ _ _ ↦ rfl) (hwGm 1 (by norm_num)) hℱ𝒢 (fun _ _ ↦ memLp_wMu _) Integrable.of_finite
    (fun k t ht ↦ hmd 1 k t ht) (fun _ _ _ _ _ ↦ memLp_wMu _)
    (fun t ht k₁ k₂ hne i₁ _ i₂ _ ↦ ho 1 (by norm_num) t ht k₁ k₂ hne i₁ (by omega) i₂ (by omega))
    (fun k t ht i _ ↦ hv 1 (by norm_num) k t ht i (by omega))
    (fun _ _ ↦ memLp_wMu _) herr_mse (herr_orth 1 (by norm_num))
  have hrate₂ := convergenceRate_repaired (τ := 2) (T := 2) Nat.zero_lt_two hLip
    (fun _ ↦ by dsimp [F]; positivity) (by norm_num) (by simp; norm_num)
    (fun _ _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num [α]) ℱ 𝒢 (wTraj 2) (stG 2) wErr
    (fun _ _ _ ↦ rfl) (hwGm 2 le_rfl) hℱ𝒢 (fun _ _ ↦ memLp_wMu _) Integrable.of_finite
    (fun k t ht ↦ hmd 2 k t ht) (fun _ _ _ _ _ ↦ memLp_wMu _) (ho 2 le_rfl) (hv 2 le_rfl)
    (fun _ _ ↦ memLp_wMu _) herr_mse (herr_orth 2 le_rfl)
  have hα_ne : α 0 ≠ batchWeightVec B := fun h ↦ by
    have h0 := congrFun h 0
    simp only [α, batchWeightVec_apply, totalBatch_def, Fin.sum_univ_two, B] at h0; norm_num at h0
  have herr_ne : ∀ t < 2, ∀ ω, wErr t ω ≠ 0 := fun t ht ω h0 ↦ by
    have hnorm : ‖wErr t ω‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow two_ne_zero]
    simp only [wErr, ht, ↓reduceDIte, norm_wRad_sq] at hnorm; norm_num at hnorm
  have hw0_ne : wTraj 1 0 ≠ 0 := fun h0 ↦ by
    have hpt := congrArg (fun f : WΩ → EuclideanSpace ℝ (Fin 1) ↦ f (fun _ ↦ false) 0) h0
    simp [wTraj] at hpt
  exact ⟨WΩ, inferInstance, wMu, isProbabilityMeasure_wMu, F, gradF, 1, 1 / 8, 2, 0, B, α, mse,
    ℱ, 𝒢, wTraj 1, wTraj 2, stG 1, stG 2, wErr, hLip, fun _ ↦ by dsimp [F]; positivity,
    by norm_num, by norm_num, by simp; norm_num, fun _ _ _ ↦ by norm_num,
    fun _ _ ↦ by norm_num [α], hα_ne, herr_ne, hw0_ne, hw0_ne, fun _ _ _ ↦ rfl,
    fun _ _ _ ↦ rfl, fun t ht ↦ ⟨hwGm 1 (by norm_num) t ht, hwGm 2 le_rfl t ht⟩, hℱ𝒢,
    fun _ _ ↦ ⟨memLp_wMu _, memLp_wMu _⟩, Integrable.of_finite, Integrable.of_finite,
    fun k t ht ↦ ⟨hmd 1 k t ht, hmd 2 k t ht⟩, ho 2 le_rfl, hv 2 le_rfl,
    fun t ht ↦ ⟨memLp_wMu _, herr_mse t ht⟩,
    by simpa only [Nat.cast_ofNat, mul_one] using hrate₁,
    by simpa only [Nat.cast_ofNat] using hrate₂⟩

end Witness

end

end Papers.arxiv_2409_07822
