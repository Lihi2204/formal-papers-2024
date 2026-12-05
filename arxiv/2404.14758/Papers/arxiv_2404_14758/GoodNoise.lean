module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Garg, Albert S. Berahas, Michał
   Dereziński, "Second-order Information Promotes Mini-Batch Robustness in Variance-Reduced
   Gradients", arXiv:2404.14758, https://arxiv.org/abs/2404.14758. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14758.Freedman

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Pathwise Good Gradient-Noise Events and One-Step Jump Bounds (`arxiv-2404.14758`)

Defines and bounds the pathwise high-probability gradient-noise event across an epoch:

1. `goodNoiseAt`, `goodNoiseFrom`, `goodNoiseEpoch`: the `k`-th step gradient noise event
   (`‖Δ_k‖_H^2 ≤ e^2 ‖Δ̃‖_H^2 → ‖g_k - \bar{g}_k‖ ≤ lma3Bound`).
2. `measureReal_goodNoiseFrom_compl_cond_le` and `measureReal_goodNoiseEpoch_compl_le`:
   conditional and unconditional `(5 / 8) * δ * (b / n)` failure probability bounds derived via
   `condExp_epochFiltration_step` and `lemma3_grad_noise_tail_five_eighths`.
3. `oneStep_jump_of_goodNoiseAt`, `pathwise_resume_bound_of_lt`, and
   `remark2b_from_T_to_L_high_prob`: deterministic one-step jump control `(1 + 1/160)^2 ≤ 2`
   across `[T_i, L_{i+1}]` on good-noise trajectories and the repaired high-probability version of
   Remark 2(b) (`\eqref{from_T_to_L}`).
-/

@[expose] public section

open Filter Finset InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix MatrixOrder NNReal ENNReal RealInnerProductSpace
open scoped MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2404_14758

section GoodNoiseEvent

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ} [NeZero n]

/-- One-step gradient-noise event at step `k`: if `k < tMax` and
`‖Δ_k‖_H^2 ≤ e^2 ‖Δ̃‖_H^2`, then the mini-batch SVRG gradient noise is bounded by `lma3Bound`. -/
def goodNoiseAt (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι) {b tMax : ℕ}
    (delta : ℝ) (k : ℕ) (ω : EpochSample n b tMax) : Prop :=
  if hk : k < tMax then
    let xk := innerIterate P Hhat eta xtilde ω k
    P.localNorm xStar (xk - xStar) ^ 2 ≤ Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2 →
      ‖P.grad xk - svrgGrad P (ω ⟨k, hk⟩) xtilde xk‖ ≤ lma3Bound P b delta xStar xtilde xk
  else True

/-- Characterization of `goodNoiseAt` as an implication over `k < tMax`. -/
theorem goodNoiseAt_iff (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι) {b tMax : ℕ}
    (delta : ℝ) (k : ℕ) (ω : EpochSample n b tMax) :
    goodNoiseAt P xStar Hhat eta xtilde delta k ω ↔
      ∀ hk : k < tMax,
        P.localNorm xStar (innerIterate P Hhat eta xtilde ω k - xStar) ^ 2 ≤
            Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2 →
          ‖P.grad (innerIterate P Hhat eta xtilde ω k) -
              svrgGrad P (ω ⟨k, hk⟩) xtilde (innerIterate P Hhat eta xtilde ω k)‖ ≤
            lma3Bound P b delta xStar xtilde (innerIterate P Hhat eta xtilde ω k) := by
  dsimp [goodNoiseAt]
  split_ifs with hk
  · exact ⟨fun h _ ↦ h, fun h ↦ h hk⟩
  · exact ⟨fun _ h ↦ absurd h hk, fun _ ↦ trivial⟩

/-- Good gradient-noise event on all remaining steps `j ∈ [k, tMax)` of an epoch. -/
def goodNoiseFrom (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι) {b tMax : ℕ}
    (delta : ℝ) (k : ℕ) : Set (EpochSample n b tMax) :=
  {ω | ∀ j ∈ Finset.Ico k tMax, goodNoiseAt P xStar Hhat eta xtilde delta j ω}

/-- Membership characterization of `goodNoiseFrom`. -/
theorem mem_goodNoiseFrom_iff (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι) {b tMax : ℕ}
    (delta : ℝ) (k : ℕ) (ω : EpochSample n b tMax) :
    ω ∈ goodNoiseFrom P xStar Hhat eta xtilde delta k ↔
      ∀ j ∈ Finset.Ico k tMax, goodNoiseAt P xStar Hhat eta xtilde delta j ω :=
  Iff.rfl

/-- Good gradient-noise event across the entire inner epoch `0 ≤ j < tMax`. -/
def goodNoiseEpoch (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι) {b tMax : ℕ}
    (delta : ℝ) : Set (EpochSample n b tMax) :=
  goodNoiseFrom P xStar Hhat eta xtilde delta 0

/-- Membership characterization of `goodNoiseEpoch`. -/
theorem mem_goodNoiseEpoch_iff (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι) {b tMax : ℕ}
    (delta : ℝ) (ω : EpochSample n b tMax) :
    ω ∈ goodNoiseEpoch P xStar Hhat eta xtilde delta ↔
      ∀ j ∈ Finset.Ico 0 tMax, goodNoiseAt P xStar Hhat eta xtilde delta j ω :=
  Iff.rfl

private lemma continuous_localNorm_sub_point (P : FiniteSumProblem ι n)
    (xStar xtilde : EuclideanSpace ℝ ι) :
    Continuous (fun x : EuclideanSpace ℝ ι ↦ P.localNorm xStar (x - xtilde)) := by
  have hrew : (fun x : EuclideanSpace ℝ ι ↦ P.localNorm xStar (x - xtilde)) =
      fun x ↦ P.localNorm xStar ((x - xtilde + xStar) - xStar) := by
    ext x; rw [add_sub_cancel_right]
  rw [hrew]
  exact (continuous_localNorm_sub P xStar).comp
    ((continuous_id.sub continuous_const).add continuous_const)

private lemma continuous_svrgGrad (P : FiniteSumProblem ι n) {b : ℕ} (β : Batch n b)
    (xtilde : EuclideanSpace ℝ ι) :
    Continuous (fun x : EuclideanSpace ℝ ι ↦ svrgGrad P β xtilde x) := by
  have hrew : (fun x : EuclideanSpace ℝ ι ↦ svrgGrad P β xtilde x) =
      fun x ↦ (b : ℝ)⁻¹ • ∑ m : Fin b, gradient (P.ψ (β m)) x -
        batchGrad P β xtilde + P.grad xtilde := by
    ext x; rw [svrgGrad_def, batchGrad_def]
  rw [hrew]
  have hsum : Continuous (fun x : EuclideanSpace ℝ ι ↦ ∑ m : Fin b, gradient (P.ψ (β m)) x) :=
    continuous_finsetSum Finset.univ fun m _ ↦ (P.ψ_smooth (β m)).continuous_grad
  exact ((hsum.const_smul (b : ℝ)⁻¹).sub continuous_const).add continuous_const

private lemma measureReal_goodNoiseAt_compl_cond_le (P : FiniteSumProblem ι n)
    {xStar xtilde : EuclideanSpace ℝ ι} {b tMax : ℕ} (hb : 0 < b)
    {alpha eps0 eta delta : ℝ} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1 / (4 * Real.sqrt alpha))
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta))
    (hδ0 : 0 < delta) (hδ1 : delta ≤ 1)
    (hlog : 4 ≤ Real.log ((n : ℝ) / ((b : ℝ) * delta)))
    {k j : ℕ} (hkj : k ≤ j) (hj : j < tMax) {A : Set (EpochSample n b tMax)}
    (hA : MeasurableSet[epochFiltration n b tMax k] A)
    (hA_ne : epochMeasure n b tMax A ≠ 0) :
    ((epochMeasure n b tMax)[|A]).real
        {ω : EpochSample n b tMax | ¬ goodNoiseAt P xStar Hhat eta xtilde delta j ω} ≤
      (5 / 8 : ℝ) * delta * ((b : ℝ) / (n : ℝ)) ^ 2 := by
  set μ := epochMeasure n b tMax
  set ℱ := epochFiltration n b tMax
  set B : Set (EpochSample n b tMax) :=
    {ω | ¬ goodNoiseAt P xStar Hhat eta xtilde delta j ω}
  have hA_j : MeasurableSet[ℱ j] A := ℱ.mono hkj A hA
  have hA_amb : MeasurableSet A := ℱ.le j A hA_j
  let Φ : EpochSample n b tMax → Batch n b → ℝ := fun ω β ↦
    if P.localNorm xStar (innerIterate P Hhat eta xtilde ω j - xStar) ^ 2 ≤
        Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2 ∧
      lma3Bound P b delta xStar xtilde (innerIterate P Hhat eta xtilde ω j) <
        ‖P.grad (innerIterate P Hhat eta xtilde ω j) -
          svrgGrad P β xtilde (innerIterate P Hhat eta xtilde ω j)‖ then 1 else 0
  have hΦ_meas : ∀ β : Batch n b, StronglyMeasurable[ℱ j] (fun ω ↦ Φ ω β) := fun β ↦ by
    let _ : MeasurableSpace (EpochSample n b tMax) := ℱ j
    have hxj : StronglyMeasurable[ℱ j]
        (fun ω : EpochSample n b tMax ↦ innerIterate P Hhat eta xtilde ω j) :=
      stronglyMeasurable_innerIterate P Hhat eta xtilde b tMax j
    have hnorm_sq : Measurable
        (fun ω : EpochSample n b tMax ↦
          P.localNorm xStar (innerIterate P Hhat eta xtilde ω j - xStar) ^ 2) :=
      ((continuous_localNorm_sub_sq P xStar).comp_stronglyMeasurable hxj).measurable
    have hlma3_cont : Continuous (fun x : EuclideanSpace ℝ ι ↦
        lma3Bound P b delta xStar xtilde x) := by
      have hrew : (fun x : EuclideanSpace ℝ ι ↦ lma3Bound P b delta xStar xtilde x) =
          fun x ↦ (if (b : ℝ) < (8 / 9 : ℝ) * P.kappa then
              (16 * Real.sqrt (P.kappa * P.lam) / (3 * (b : ℝ))) *
                Real.log ((n : ℝ) / ((b : ℝ) * delta))
            else
              4 * Real.sqrt (P.lam / (b : ℝ)) * Real.log ((n : ℝ) / ((b : ℝ) * delta))) *
            P.localNorm xStar (x - xtilde) := by
        ext x; rw [lma3Bound_def]; split_ifs <;> rfl
      rw [hrew]
      exact continuous_const.mul (continuous_localNorm_sub_point P xStar xtilde)
    have hlma3_meas : Measurable
        (fun ω : EpochSample n b tMax ↦
          lma3Bound P b delta xStar xtilde (innerIterate P Hhat eta xtilde ω j)) :=
      (hlma3_cont.comp_stronglyMeasurable hxj).measurable
    have hdiff_cont : Continuous
        (fun x : EuclideanSpace ℝ ι ↦ ‖P.grad x - svrgGrad P β xtilde x‖) :=
      (P.obj_hasLipschitzGrad.continuous_grad.sub (continuous_svrgGrad P β xtilde)).norm
    have hdiff_meas : Measurable
        (fun ω : EpochSample n b tMax ↦
          ‖P.grad (innerIterate P Hhat eta xtilde ω j) -
            svrgGrad P β xtilde (innerIterate P Hhat eta xtilde ω j)‖) :=
      (hdiff_cont.comp_stronglyMeasurable hxj).measurable
    have hs1 : MeasurableSet
        {ω : EpochSample n b tMax |
          P.localNorm xStar (innerIterate P Hhat eta xtilde ω j - xStar) ^ 2 ≤
            Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2} :=
      hnorm_sq measurableSet_Iic
    have hs2 : MeasurableSet
        {ω : EpochSample n b tMax |
          lma3Bound P b delta xStar xtilde (innerIterate P Hhat eta xtilde ω j) <
            ‖P.grad (innerIterate P Hhat eta xtilde ω j) -
              svrgGrad P β xtilde (innerIterate P Hhat eta xtilde ω j)‖} :=
      measurableSet_lt hlma3_meas hdiff_meas
    have heq : (fun ω ↦ Φ ω β) =
        ({ω : EpochSample n b tMax |
            P.localNorm xStar (innerIterate P Hhat eta xtilde ω j - xStar) ^ 2 ≤
              Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2} ∩
          {ω : EpochSample n b tMax |
            lma3Bound P b delta xStar xtilde (innerIterate P Hhat eta xtilde ω j) <
              ‖P.grad (innerIterate P Hhat eta xtilde ω j) -
                svrgGrad P β xtilde (innerIterate P Hhat eta xtilde ω j)‖}).indicator
          (fun _ ↦ (1 : ℝ)) := by
      ext ω
      dsimp [Φ]
      rw [Set.indicator_apply]
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [heq]
    exact stronglyMeasurable_const.indicator (hs1.inter hs2)
  have hce := condExp_epochFiltration_step hj Φ hΦ_meas
  have hsplit : (fun ω : EpochSample n b tMax ↦ Φ ω (ω ⟨j, hj⟩)) =
      B.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    classical
    have hmem : ω ∈ B ↔
        P.localNorm xStar (innerIterate P Hhat eta xtilde ω j - xStar) ^ 2 ≤
          Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2 ∧
        lma3Bound P b delta xStar xtilde (innerIterate P Hhat eta xtilde ω j) <
          ‖P.grad (innerIterate P Hhat eta xtilde ω j) -
            svrgGrad P (ω ⟨j, hj⟩) xtilde (innerIterate P Hhat eta xtilde ω j)‖ := by
      simp [B, goodNoiseAt_iff, hj]
    dsimp [Φ]
    rw [Set.indicator_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hmem.mpr h1) h2
    · exact absurd (hmem.mp h2) h1
    · rfl
  rw [hsplit] at hce
  have he2 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hbound_ω : ∀ ω : EpochSample n b tMax,
      ∫ β : Batch n b, Φ ω β ∂(uniformBatch n b) ≤
        (5 / 8 : ℝ) * delta * ((b : ℝ) / (n : ℝ)) ^ 2 := fun ω ↦ by
    set xj := innerIterate P Hhat eta xtilde ω j
    by_cases hsq : P.localNorm xStar (xj - xStar) ^ 2 ≤
        Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2
    · have hxj_mem : xj ∈ localNeighborhood P xStar (Real.exp 2 * eps0 * eta) :=
        mem_localNeighborhood_exp_two_of_sq_le P heps0 heta0 hxtilde hsq
      have htail := lemma3_grad_noise_tail_five_eighths P hb hH.1 he2 heps0 heps heta0 heta1
        hxtilde hxj_mem hδ0 hδ1 hlog
      have hΦ_eq : (fun β : Batch n b ↦ Φ ω β) =
          ({β : Batch n b |
            lma3Bound P b delta xStar xtilde xj <
              ‖P.grad xj - svrgGrad P β xtilde xj‖}).indicator (fun _ ↦ (1 : ℝ)) := by
        ext β
        change (if P.localNorm xStar (xj - xStar) ^ 2 ≤
            Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2 ∧
            lma3Bound P b delta xStar xtilde xj < ‖P.grad xj - svrgGrad P β xtilde xj‖
          then (1 : ℝ) else 0) = _
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, hsq, true_and]
      rw [hΦ_eq, integral_indicator (Set.toFinite _).measurableSet, setIntegral_const,
        smul_eq_mul, mul_one]
      have hlma3_eq : (if (b : ℝ) < (8 / 9 : ℝ) * P.kappa then
            16 * Real.sqrt (P.kappa * P.lam) / (3 * (b : ℝ))
          else 4 * Real.sqrt (P.lam / (b : ℝ))) *
          Real.log ((n : ℝ) / ((b : ℝ) * delta)) * P.localNorm xStar (xj - xtilde) =
          lma3Bound P b delta xStar xtilde xj := by
        rw [lma3Bound_def]
        split_ifs <;> rfl
      simpa only [hlma3_eq] using htail
    · have hzero : (fun β : Batch n b ↦ Φ ω β) = fun _ ↦ (0 : ℝ) := by
        ext β; simp [Φ, xj, hsq]
      rw [hzero, integral_zero]
      positivity
  have hcond_eq : (μ[|A]).real B = (μ A).toReal⁻¹ * μ.real (A ∩ B) := by
    rw [Measure.real_def, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
      Measure.restrict_apply' hA_amb, Set.inter_comm, ENNReal.toReal_mul, ENNReal.toReal_inv,
      Measure.real_def]
  have hB_meas : MeasurableSet B := (Set.toFinite B).measurableSet
  have hinter_eq : μ.real (A ∩ B) = ∫ ω in A, B.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
    rw [setIntegral_indicator hB_meas, setIntegral_const, smul_eq_mul, mul_one]
  have hint_le : ∫ ω in A, B.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ ≤
      ((5 / 8 : ℝ) * delta * ((b : ℝ) / (n : ℝ)) ^ 2) * μ.real A := by
    calc
      ∫ ω in A, B.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ
          = ∫ ω in A, μ[B.indicator (fun _ ↦ (1 : ℝ)) | ℱ j] ω ∂μ :=
            (setIntegral_condExp (ℱ.le j) Integrable.of_finite hA_j).symm
      _ = ∫ ω in A, (∫ β : Batch n b, Φ ω β ∂(uniformBatch n b)) ∂μ :=
            setIntegral_congr_ae hA_amb (hce.mono fun ω hω _ ↦ hω)
      _ ≤ ∫ _ in A, ((5 / 8 : ℝ) * delta * ((b : ℝ) / (n : ℝ)) ^ 2) ∂μ :=
            setIntegral_mono_on Integrable.of_finite.integrableOn
              (integrable_const _).integrableOn hA_amb (fun ω _ ↦ hbound_ω ω)
      _ = ((5 / 8 : ℝ) * delta * ((b : ℝ) / (n : ℝ)) ^ 2) * μ.real A := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hA_real_pos : 0 < (μ A).toReal :=
    ENNReal.toReal_pos hA_ne (measure_ne_top μ A)
  rw [hcond_eq, hinter_eq]
  calc
    (μ A).toReal⁻¹ * ∫ ω in A, B.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ
        ≤ (μ A).toReal⁻¹ * (((5 / 8 : ℝ) * delta * ((b : ℝ) / (n : ℝ)) ^ 2) * μ.real A) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hA_real_pos.le)
    _ = (5 / 8 : ℝ) * delta * ((b : ℝ) / (n : ℝ)) ^ 2 := by
          rw [Measure.real_def]
          field_simp [hA_real_pos.ne']

/-- Conditional bound `(μ[|A]).real (goodNoiseFrom k)ᶜ ≤ (5 / 8) * δ * (b / n)` whenever
`A ∈ ℱ k` has positive measure. -/
theorem measureReal_goodNoiseFrom_compl_cond_le (P : FiniteSumProblem ι n)
    {xStar xtilde : EuclideanSpace ℝ ι} {b tMax : ℕ} (hb : 0 < b)
    (htMax : (tMax : ℝ) * (b : ℝ) ≤ (n : ℝ))
    {alpha eps0 eta delta : ℝ} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1 / (4 * Real.sqrt alpha))
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta))
    (hδ0 : 0 < delta) (hδ1 : delta ≤ 1)
    (hlog : 4 ≤ Real.log ((n : ℝ) / ((b : ℝ) * delta)))
    {k : ℕ} {A : Set (EpochSample n b tMax)}
    (hA : MeasurableSet[epochFiltration n b tMax k] A)
    (hA_ne : epochMeasure n b tMax A ≠ 0) :
    ((epochMeasure n b tMax)[|A]).real
        (goodNoiseFrom P xStar Hhat eta xtilde delta (b := b) (tMax := tMax) k)ᶜ ≤
      (5 / 8 : ℝ) * delta * ((b : ℝ) / (n : ℝ)) := by
  set μA := (epochMeasure n b tMax)[|A]
  have hcompl_eq :
      (goodNoiseFrom P xStar Hhat eta xtilde delta (b := b) (tMax := tMax) k)ᶜ =
        ⋃ j ∈ Finset.Ico k tMax,
          {ω : EpochSample n b tMax | ¬ goodNoiseAt P xStar Hhat eta xtilde delta j ω} := by
    ext ω
    simp [goodNoiseFrom, and_assoc]
  rw [hcompl_eq]
  have hunion :
      μA.real (⋃ j ∈ Finset.Ico k tMax,
          {ω : EpochSample n b tMax | ¬ goodNoiseAt P xStar Hhat eta xtilde delta j ω}) ≤
        ∑ j ∈ Finset.Ico k tMax,
          μA.real {ω : EpochSample n b tMax |
            ¬ goodNoiseAt P xStar Hhat eta xtilde delta j ω} := by
    have hmeas := measure_biUnion_finset_le (μ := μA) (Finset.Ico k tMax)
      (fun j ↦ {ω : EpochSample n b tMax | ¬ goodNoiseAt P xStar Hhat eta xtilde delta j ω})
    have hfin : ∑ j ∈ Finset.Ico k tMax,
        μA {ω : EpochSample n b tMax | ¬ goodNoiseAt P xStar Hhat eta xtilde delta j ω} ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun j _ ↦ measure_ne_top μA _
    simp only [Measure.real_def]
    exact ((ENNReal.toReal_le_toReal (measure_ne_top μA _) hfin).mpr hmeas).trans_eq
      (ENNReal.toReal_sum fun j _ ↦ measure_ne_top μA _)
  have hsum_le :
      ∑ j ∈ Finset.Ico k tMax,
          μA.real {ω : EpochSample n b tMax |
            ¬ goodNoiseAt P xStar Hhat eta xtilde delta j ω} ≤
        ∑ _j ∈ Finset.Ico k tMax, (5 / 8 : ℝ) * delta * ((b : ℝ) / (n : ℝ)) ^ 2 := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    exact measureReal_goodNoiseAt_compl_cond_le P hb hH heps0 heps heta0 heta1 hxtilde hδ0 hδ1
      hlog hj.1 hj.2 hA hA_ne
  have hcard_le : ((Finset.Ico k tMax).card : ℝ) ≤ (tMax : ℝ) := by
    rw [Nat.card_Ico]
    exact Nat.cast_le.mpr (Nat.sub_le tMax k)
  have hterm_nn : 0 ≤ (5 / 8 : ℝ) * delta * ((b : ℝ) / (n : ℝ)) ^ 2 := by positivity
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hn_pos : (0 : ℝ) < (n : ℝ) := P.n_pos
  calc
    μA.real (⋃ j ∈ Finset.Ico k tMax,
        {ω : EpochSample n b tMax | ¬ goodNoiseAt P xStar Hhat eta xtilde delta j ω})
        ≤ ∑ _j ∈ Finset.Ico k tMax, (5 / 8 : ℝ) * delta * ((b : ℝ) / (n : ℝ)) ^ 2 :=
          hunion.trans hsum_le
    _ = ((Finset.Ico k tMax).card : ℝ) * ((5 / 8 : ℝ) * delta * ((b : ℝ) / (n : ℝ)) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (tMax : ℝ) * ((5 / 8 : ℝ) * delta * ((b : ℝ) / (n : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_le hterm_nn
    _ = ((tMax : ℝ) * (b : ℝ) / (n : ℝ)) * ((5 / 8 : ℝ) * delta * ((b : ℝ) / (n : ℝ))) := by
          field_simp
    _ ≤ 1 * ((5 / 8 : ℝ) * delta * ((b : ℝ) / (n : ℝ))) :=
          mul_le_mul_of_nonneg_right ((div_le_one hn_pos).mpr htMax) (by positivity)
    _ = (5 / 8 : ℝ) * delta * ((b : ℝ) / (n : ℝ)) := one_mul _

/-- Unconditional bound `(epochMeasure n b tMax).real (goodNoiseEpoch)ᶜ ≤ (5 / 8) * δ * (b / n)`.
-/
theorem measureReal_goodNoiseEpoch_compl_le (P : FiniteSumProblem ι n)
    {xStar xtilde : EuclideanSpace ℝ ι} {b tMax : ℕ} (hb : 0 < b)
    (htMax : (tMax : ℝ) * (b : ℝ) ≤ (n : ℝ))
    {alpha eps0 eta delta : ℝ} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1 / (4 * Real.sqrt alpha))
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta))
    (hδ0 : 0 < delta) (hδ1 : delta ≤ 1)
    (hlog : 4 ≤ Real.log ((n : ℝ) / ((b : ℝ) * delta))) :
    (epochMeasure n b tMax).real
        (goodNoiseEpoch P xStar Hhat eta xtilde delta (b := b) (tMax := tMax))ᶜ ≤
      (5 / 8 : ℝ) * delta * ((b : ℝ) / (n : ℝ)) := by
  have hres := measureReal_goodNoiseFrom_compl_cond_le P hb htMax hH heps0 heps heta0 heta1
    hxtilde hδ0 hδ1 hlog (k := 0) (A := Set.univ)
    (@MeasurableSet.univ _ (epochFiltration n b tMax 0)) (by simp)
  simpa only [cond_univ, goodNoiseEpoch] using hres

end GoodNoiseEvent

section OneStepJump

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ} [NeZero n]

/-- One-step jump control from `< (κ α² γ / n) ‖Δ̃‖_H²`: under `goodNoiseAt k ω` and
`s ≤ 3 / (25 * L)`, one step scales the squared error by at most `(161 / 160)^2 ≤ 2`. -/
theorem oneStep_jump_of_goodNoiseAt (P : FiniteSumProblem ι n)
    {xStar xtilde : EuclideanSpace ℝ ι} (hxStar : IsMinOn P.obj Set.univ xStar)
    {b tMax : ℕ} (hb : 0 < b) (hbn : b ≤ n) (htMax : (tMax : ℝ) * (b : ℝ) ≤ (n : ℝ))
    {alpha beta gamma eps0 eta delta : ℝ} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta1 : eta < 1 / (4 * Real.sqrt alpha))
    (hη_eq : eta = (b : ℝ) * Real.sqrt alpha * beta / (n : ℝ))
    (hbeta : 0 < beta) (hγ : 0 < gamma) (hδ0 : 0 < delta)
    (hlog : 4 ≤ Real.log ((n : ℝ) / ((b : ℝ) * delta)))
    (hγ_lower : 1280 * beta ^ 2 * Real.log ((n : ℝ) / ((b : ℝ) * delta)) ≤ gamma)
    (hn_kap : P.kappa * alpha ^ 2 * gamma / (n : ℝ) ≤ 1)
    (hn_freedman : (800 : ℝ) ^ 2 * beta ^ 2 *
      (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 4 * P.kappa / gamma ≤ (n : ℝ))
    (hb_freedman : (b : ℝ) ≤ gamma * (n : ℝ) /
      ((800 : ℝ) ^ 2 * beta ^ 2 * (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 4))
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta))
    {k : ℕ} {ω : EpochSample n b tMax} (hk : k < tMax)
    (hgood_k : goodNoiseAt P xStar Hhat eta xtilde delta k ω)
    (hk_lt : P.localNorm xStar (innerIterate P Hhat eta xtilde ω k - xStar) ^ 2 <
      (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2) :
    P.localNorm xStar (innerIterate P Hhat eta xtilde ω (k + 1) - xStar) ^ 2 ≤
      (25921 / 25600 : ℝ) * (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) *
        P.localNorm xStar (xtilde - xStar) ^ 2 := by
  set xk := innerIterate P Hhat eta xtilde ω k
  set Δtilde := P.localNorm xStar (xtilde - xStar)
  set c := P.kappa * alpha ^ 2 * gamma / (n : ℝ)
  have hα : 1 ≤ alpha := hH.1
  have hα_pos : 0 < alpha := by linarith
  have hκ_pos : 0 < P.kappa := P.kappa_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := P.n_pos
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have he2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hxt_hi : P.localNorm xStar (xk - xStar) ^ 2 ≤ Real.exp 2 * Δtilde ^ 2 := by
    have h1 : c * Δtilde ^ 2 ≤ 1 * Δtilde ^ 2 :=
      mul_le_mul_of_nonneg_right hn_kap (sq_nonneg _)
    have h2 : 1 * Δtilde ^ 2 ≤ Real.exp 2 * Δtilde ^ 2 :=
      mul_le_mul_of_nonneg_right he2 (sq_nonneg _)
    linarith
  have hxk_mem : xk ∈ localNeighborhood P xStar (Real.exp 2 * eps0 * eta) :=
    mem_localNeighborhood_exp_two_of_sq_le P heps0 heta0 hxtilde hxt_hi
  have hAN := lemma2_approxNewton P hxStar hH he2 heps0 heps heta0 heta1 hxtilde hxk_mem
  have hrate_le : 1 - eta / (8 * Real.sqrt alpha) ≤ 1 := by
    have hnn : 0 ≤ eta / (8 * Real.sqrt alpha) := by positivity
    linarith
  have hAN_le : P.localNorm xStar (approxNewtonStep P Hhat eta xk - xStar) ≤
      P.localNorm xStar (xk - xStar) :=
    hAN.trans (mul_le_of_le_one_left (Optimization.hessianLocalNorm_nonneg _ _ _) hrate_le)
  have hxk_le : P.localNorm xStar (xk - xStar) ≤ Real.sqrt c * Δtilde := by
    have hsq : P.localNorm xStar (xk - xStar) ^ 2 ≤ (Real.sqrt c * Δtilde) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc_pos.le]
      exact hk_lt.le
    exact (sq_le_sq₀ (Optimization.hessianLocalNorm_nonneg _ _ _)
      (mul_nonneg (Real.sqrt_nonneg _) (Optimization.hessianLocalNorm_nonneg _ _ _))).mp hsq
  have hnoise_β := (goodNoiseAt_iff P xStar Hhat eta xtilde delta k ω).mp hgood_k hk hxt_hi
  have h20 := lemma8_noise_step_20 P hb hH heps0 heps heta0 heta1.le hlog hxtilde hxt_hi
    hnoise_β
  set L := Real.log ((n : ℝ) / ((b : ℝ) * delta))
  set ω_bv := Real.sqrt ((n : ℝ) / (P.kappa * alpha ^ 2 * gamma))
  set s := 96 * eta * ω_bv * Real.sqrt alpha * noiseParamM P b * L
  have hs_le : s ≤ 3 / (25 * L) :=
    (predictableQuadVariation_logErrorProcess_le P hxStar hb hbn htMax hH heps0 heps heta0
      heta1.le hη_eq hbeta hγ hδ0 hlog hγ_lower hn_kap hn_freedman hb_freedman hxtilde 0 0 ω).1
  have hs_small : s ≤ 3 / 100 := by
    have hL_pos : 0 < L := by linarith
    have h1 : 3 / (25 * L) ≤ 3 / (25 * 4) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    linarith
  have hω_pos : 0 < ω_bv := by
    dsimp [ω_bv]
    exact Real.sqrt_pos.mpr (div_pos P.n_pos (by positivity))
  have hω_inv : ω_bv⁻¹ = Real.sqrt c := by
    dsimp [ω_bv, c]
    rw [← Real.sqrt_inv, inv_div]
  have hnoise_160 :
      eta * P.localNorm xStar
          (WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xk - svrgGrad P (ω ⟨k, hk⟩) xtilde xk).ofLp)) ≤
        (1 / 160 : ℝ) * Real.sqrt c * Δtilde := by
    have hcoeff_eq : 20 * eta * Real.sqrt alpha * noiseParamM P b * L =
        (5 / 24 : ℝ) * s * ω_bv⁻¹ := by
      dsimp [s]
      have hω0 : ω_bv ≠ 0 := hω_pos.ne'
      field_simp
      ring
    have h524 : (5 / 24 : ℝ) * s ≤ 1 / 160 := by linarith [hs_small]
    have hmul : (5 / 24 : ℝ) * s * Real.sqrt c * Δtilde ≤
        (1 / 160 : ℝ) * Real.sqrt c * Δtilde := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h524 (Real.sqrt_nonneg c))
        (Optimization.hessianLocalNorm_nonneg _ _ _)
    refine h20.trans ?_
    rw [hcoeff_eq, hω_inv]
    exact hmul
  have hsplit : innerIterate P Hhat eta xtilde ω (k + 1) - xStar =
      (approxNewtonStep P Hhat eta xk - xStar) +
        eta • WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xk - svrgGrad P (ω ⟨k, hk⟩) xtilde xk).ofLp) := by
    rw [innerIterate_succ_of_lt _ _ _ _ _ hk]
    ext i
    simp only [svrnStep_def, approxNewtonStep_def, xk, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    have hvec : (Hhat⁻¹ *ᵥ (P.grad xk - svrgGrad P (ω ⟨k, hk⟩) xtilde xk).ofLp) i =
        (Hhat⁻¹ *ᵥ (P.grad xk).ofLp) i -
          (Hhat⁻¹ *ᵥ (svrgGrad P (ω ⟨k, hk⟩) xtilde xk).ofLp) i := by
      rw [WithLp.ofLp_sub, Matrix.mulVec_sub]; rfl
    rw [hvec]; ring
  have hsmul : P.localNorm xStar
      (eta • WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xk - svrgGrad P (ω ⟨k, hk⟩) xtilde xk).ofLp)) =
      eta * P.localNorm xStar
        (WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xk - svrgGrad P (ω ⟨k, hk⟩) xtilde xk).ofLp)) := by
    rw [FiniteSumProblem.localNorm_def, Optimization.hessianLocalNorm_smul, abs_of_nonneg heta0]
    rfl
  have htri : P.localNorm xStar (innerIterate P Hhat eta xtilde ω (k + 1) - xStar) ≤
      (161 / 160 : ℝ) * (Real.sqrt c * Δtilde) := by
    rw [hsplit]
    have h1 := localNorm_triangle P xStar (approxNewtonStep P Hhat eta xk - xStar)
      (eta • WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xk - svrgGrad P (ω ⟨k, hk⟩) xtilde xk).ofLp))
    rw [hsmul] at h1
    linarith [h1, hAN_le, hxk_le, hnoise_160]
  have hsq : P.localNorm xStar (innerIterate P Hhat eta xtilde ω (k + 1) - xStar) ^ 2 ≤
      ((161 / 160 : ℝ) * (Real.sqrt c * Δtilde)) ^ 2 :=
    pow_le_pow_left₀ (Optimization.hessianLocalNorm_nonneg _ _ _) htri 2
  exact hsq.trans_eq (by rw [mul_pow, mul_pow, Real.sq_sqrt hc_pos.le]; ring)

/-- Pathwise bound across `[T_i, L_{i+1}]`: if `T_i < tMax`, `‖Δ_{T_i}‖_H^2 < (κ α² γ / n) ‖Δ̃‖_H²`,
and `goodNoiseAt k ω` holds for `T_i ≤ k < tMax`, then `‖Δ_{L_{i+1}}‖_H^2 ≤ 2 (κ α² γ / n) ‖Δ̃‖_H²`.
-/
theorem pathwise_resume_bound_of_lt (P : FiniteSumProblem ι n)
    {xStar xtilde : EuclideanSpace ℝ ι} (hxStar : IsMinOn P.obj Set.univ xStar)
    {b tMax : ℕ} (hb : 0 < b) (hbn : b ≤ n) (htMax : (tMax : ℝ) * (b : ℝ) ≤ (n : ℝ))
    {alpha beta gamma eps0 eta delta : ℝ} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta1 : eta < 1 / (4 * Real.sqrt alpha))
    (hη_eq : eta = (b : ℝ) * Real.sqrt alpha * beta / (n : ℝ))
    (hbeta : 0 < beta) (hγ : 0 < gamma) (hδ0 : 0 < delta)
    (hlog : 4 ≤ Real.log ((n : ℝ) / ((b : ℝ) * delta)))
    (hγ_lower : 1280 * beta ^ 2 * Real.log ((n : ℝ) / ((b : ℝ) * delta)) ≤ gamma)
    (hn_kap : P.kappa * alpha ^ 2 * gamma / (n : ℝ) ≤ 1)
    (hn_freedman : (800 : ℝ) ^ 2 * beta ^ 2 *
      (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 4 * P.kappa / gamma ≤ (n : ℝ))
    (hb_freedman : (b : ℝ) ≤ gamma * (n : ℝ) /
      ((800 : ℝ) ^ 2 * beta ^ 2 * (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 4))
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta))
    {i : ℕ} {ω : EpochSample n b tMax}
    (hTi_lt : stoppingTime P xStar Hhat eta xtilde alpha gamma ω i < tMax)
    (hTi_lo : P.localNorm xStar
        (innerIterate P Hhat eta xtilde ω
          (stoppingTime P xStar Hhat eta xtilde alpha gamma ω i) - xStar) ^ 2 <
      (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2)
    (hnoise : ∀ k ∈ Finset.Ico (stoppingTime P xStar Hhat eta xtilde alpha gamma ω i) tMax,
      goodNoiseAt P xStar Hhat eta xtilde delta k ω) :
    (∀ t : ℕ, stoppingTime P xStar Hhat eta xtilde alpha gamma ω i ≤ t →
        t < resumeTime P xStar Hhat eta xtilde alpha gamma ω (i + 1) →
        P.localNorm xStar (innerIterate P Hhat eta xtilde ω t - xStar) ^ 2 <
          (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2) ∧
      P.localNorm xStar
          (innerIterate P Hhat eta xtilde ω
            (resumeTime P xStar Hhat eta xtilde alpha gamma ω (i + 1)) - xStar) ^ 2 ≤
        2 * (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2 := by
  set Ti := stoppingTime P xStar Hhat eta xtilde alpha gamma ω i
  set Li1 := resumeTime P xStar Hhat eta xtilde alpha gamma ω (i + 1)
  have hLi1_le : Li1 ≤ tMax := resumeTime_le P xStar Hhat eta xtilde alpha gamma ω (i + 1)
  have hTi_lt_Li1 : Ti < Li1 := by
    dsimp only [Ti, Li1]
    rw [resumeTime_succ]
    exact lt_firstAfter _ hTi_lt
  have h_inv : ∀ t : ℕ, Ti ≤ t → t < Li1 →
      P.localNorm xStar (innerIterate P Hhat eta xtilde ω t - xStar) ^ 2 <
        (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2 := by
    intro t ht1 ht2
    induction t, ht1 using Nat.le_induction with
    | base => exact hTi_lo
    | succ k hk_ge ih =>
      have hk_lt_Li1 : k < Li1 := Nat.lt_of_succ_lt ht2
      have hk_lt_tMax : k < tMax := lt_of_lt_of_le hk_lt_Li1 hLi1_le
      have hk_lo := ih hk_lt_Li1
      have hjump := oneStep_jump_of_goodNoiseAt P hxStar hb hbn htMax hH heps0 heps heta0 heta1
        hη_eq hbeta hγ hδ0 hlog hγ_lower hn_kap hn_freedman hb_freedman hxtilde hk_lt_tMax
        (hnoise k (Finset.mem_Ico.mpr ⟨hk_ge, hk_lt_tMax⟩)) hk_lo
      have hnot_res := not_resumePred_between P xStar Hhat eta xtilde alpha gamma ω i (k + 1)
        (Nat.lt_of_le_of_lt hk_ge (Nat.lt_succ_self k)) ht2
      rw [resumePred_iff] at hnot_res
      push Not at hnot_res
      have he1_gt : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
      have he2_gt : (7 : ℝ) < Real.exp 2 := by
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith
      have hc_nn : 0 ≤ P.kappa * alpha ^ 2 * gamma / (n : ℝ) := by
        have hκ_nn : 0 ≤ P.kappa := P.kappa_pos.le
        have hα : 1 ≤ alpha := hH.1
        positivity
      have hsq_nn : 0 ≤ P.localNorm xStar (xtilde - xStar) ^ 2 := sq_nonneg _
      have h2_le_e2 : (25921 / 25600 : ℝ) * (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) *
          P.localNorm xStar (xtilde - xStar) ^ 2 ≤
          Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2 := by
        nlinarith [hn_kap]
      have hle_e2 : P.localNorm xStar (innerIterate P Hhat eta xtilde ω (k + 1) - xStar) ^ 2 ≤
          Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2 := hjump.trans h2_le_e2
      by_contra hge
      have hge' : (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2 ≤
          P.localNorm xStar (innerIterate P Hhat eta xtilde ω (k + 1) - xStar) ^ 2 :=
        not_lt.mp hge
      exact absurd hle_e2 (not_le_of_gt (hnot_res hge'))
  refine ⟨h_inv, ?_⟩
  have hprev_ge : Ti ≤ Li1 - 1 := Nat.le_pred_of_lt hTi_lt_Li1
  have hprev_lt : Li1 - 1 < Li1 := Nat.sub_lt (Nat.zero_lt_of_lt hTi_lt_Li1) zero_lt_one
  have hprev_tMax : Li1 - 1 < tMax := lt_of_lt_of_le hprev_lt hLi1_le
  have hprev_eq : (Li1 - 1) + 1 = Li1 :=
    Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.zero_lt_of_lt hTi_lt_Li1))
  have hjump := oneStep_jump_of_goodNoiseAt P hxStar hb hbn htMax hH heps0 heps heta0 heta1
    hη_eq hbeta hγ hδ0 hlog hγ_lower hn_kap hn_freedman hb_freedman hxtilde hprev_tMax
    (hnoise (Li1 - 1) (Finset.mem_Ico.mpr ⟨hprev_ge, hprev_tMax⟩))
    (h_inv (Li1 - 1) hprev_ge hprev_lt)
  rw [hprev_eq] at hjump
  have hc_nn : 0 ≤ P.kappa * alpha ^ 2 * gamma / (n : ℝ) := by
    have hκ_nn : 0 ≤ P.kappa := P.kappa_pos.le
    have hα : 1 ≤ alpha := hH.1
    positivity
  exact hjump.trans (by nlinarith [sq_nonneg (P.localNorm xStar (xtilde - xStar))])

/-- High-probability invariance across `[T_i, L_{i+1})`: with probability at least
`1 - δ (b / n)`, simultaneously for all `i` and all `T_i ≤ t < L_{i+1}`, if
`‖Δ_{T_i}‖_H^2 < (κ α² γ / n) ‖Δ̃‖_H^2` then `‖Δ_t‖_H^2 < (κ α² γ / n) ‖Δ̃‖_H^2`. -/
theorem remark2b_from_T_to_L_high_prob (P : FiniteSumProblem ι n)
    {xStar xtilde : EuclideanSpace ℝ ι} (hxStar : IsMinOn P.obj Set.univ xStar)
    {b tMax : ℕ} (hb : 0 < b) (hbn : b ≤ n) (htMax : (tMax : ℝ) * (b : ℝ) ≤ (n : ℝ))
    {alpha beta gamma eps0 eta delta : ℝ} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta1 : eta < 1 / (4 * Real.sqrt alpha))
    (hη_eq : eta = (b : ℝ) * Real.sqrt alpha * beta / (n : ℝ))
    (hbeta : 0 < beta) (hγ : 0 < gamma) (hδ0 : 0 < delta) (hδ1 : delta ≤ 1)
    (hlog : 4 ≤ Real.log ((n : ℝ) / ((b : ℝ) * delta)))
    (hγ_lower : 1280 * beta ^ 2 * Real.log ((n : ℝ) / ((b : ℝ) * delta)) ≤ gamma)
    (hn_kap : P.kappa * alpha ^ 2 * gamma / (n : ℝ) ≤ 1)
    (hn_freedman : (800 : ℝ) ^ 2 * beta ^ 2 *
      (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 4 * P.kappa / gamma ≤ (n : ℝ))
    (hb_freedman : (b : ℝ) ≤ gamma * (n : ℝ) /
      ((800 : ℝ) ^ 2 * beta ^ 2 * (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 4))
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta)) :
    1 - delta * ((b : ℝ) / (n : ℝ)) ≤
      (epochMeasure n b tMax).real
        {ω : EpochSample n b tMax |
          ∀ i t : ℕ,
            stoppingTime P xStar Hhat eta xtilde alpha gamma ω i ≤ t →
            t < resumeTime P xStar Hhat eta xtilde alpha gamma ω (i + 1) →
            P.localNorm xStar
                (innerIterate P Hhat eta xtilde ω
                  (stoppingTime P xStar Hhat eta xtilde alpha gamma ω i) - xStar) ^ 2 <
              (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2 →
            P.localNorm xStar (innerIterate P Hhat eta xtilde ω t - xStar) ^ 2 <
              (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) *
                P.localNorm xStar (xtilde - xStar) ^ 2} := by
  set G := goodNoiseEpoch P xStar Hhat eta xtilde delta (b := b) (tMax := tMax)
  have hcompl := measureReal_goodNoiseEpoch_compl_le P hb htMax hH heps0 heps heta0 heta1.le
    hxtilde hδ0 hδ1 hlog
  have hc := measureReal_compl (μ := epochMeasure n b tMax) (Set.toFinite G).measurableSet
  rw [probReal_univ] at hc
  have hprob_G : 1 - delta * ((b : ℝ) / (n : ℝ)) ≤ (epochMeasure n b tMax).real G := by
    have hnn : 0 ≤ delta * ((b : ℝ) / (n : ℝ)) := by positivity
    linarith
  refine hprob_G.trans (measureReal_mono fun ω hω i t ht1 ht2 hTi_lo ↦ ?_)
  have hTi_lt : stoppingTime P xStar Hhat eta xtilde alpha gamma ω i < tMax :=
    lt_of_le_of_lt ht1 (lt_of_lt_of_le ht2 (resumeTime_le P xStar Hhat eta xtilde alpha gamma ω
      (i + 1)))
  have hnoise : ∀ k ∈ Finset.Ico (stoppingTime P xStar Hhat eta xtilde alpha gamma ω i) tMax,
      goodNoiseAt P xStar Hhat eta xtilde delta k ω := fun k hk ↦
    (mem_goodNoiseEpoch_iff P xStar Hhat eta xtilde delta ω).mp hω k
      (Finset.mem_Ico.mpr ⟨Nat.zero_le k, (Finset.mem_Ico.mp hk).2⟩)
  exact (pathwise_resume_bound_of_lt P hxStar hb hbn htMax hH heps0 heps heta0 heta1 hη_eq hbeta
    hγ hδ0 hlog hγ_lower hn_kap hn_freedman hb_freedman hxtilde hTi_lt hTi_lo hnoise).1 t ht1 ht2

end OneStepJump

end Papers.arxiv_2404_14758
