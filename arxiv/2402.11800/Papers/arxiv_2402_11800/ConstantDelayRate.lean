module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Adibi, Nicolo Dal Fabbro, Luca
   Schenato, Sanjeev Kulkarni, H. Vincent Poor, George J. Pappas, Hamed Hassani, Aritra Mitra,
   "Stochastic Approximation with Delayed Updates: Finite-Time Rates under Markovian Sampling",
   arXiv:2402.11800 (v1), https://arxiv.org/abs/2402.11800v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11800.ConstantDelay

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Constant-Delay Stochastic Approximation: Finite-Time Convergence Rates

Complete finite-time convergence theorem (`thm1`, `eqn:Constbnd`) for stochastic approximation
with constant delay `τ` under Markovian sampling (`arXiv:2402.11800v1`, Section 3 and
Appendix B.1):

1. `constDelay_virtual_step_le`: one-step recursion for the virtual iterate error
   `𝔼[‖θ̃_{t+1} - θStar‖²]` combining `th:thm1_l4` (i)–(iii).
2. `constDelay_weighted_rate` (`thm1` / `eq:thm1main`): exponentially weighted average MSE bound
   with `C₁ = 240`, `τ̄ = max τ τMix`, and explicit convergence constants.
3. `constDelay_half_step_lt_one`, `constDelayOutPMF`, `constDelay_randomOut_rate`: explicit
   randomized output iterate `θ_out` distributed over `{0, ..., T}` with weights `w_t / W_T` and
   its MSE bound under `Nontrivial E`.
4. `constDelay_rate_at_stepsize`, `constDelay_randomOut_rate_at_stepsize` (`eqn:Constbnd`):
   corollaries at the maximal constant step size `α = μ / (240 * L² * τ̄)`.

## Source correspondence

* `main.tex` (`arXiv:2402.11800v1`):
  * `\label{thm1}`, `\label{eq:thm1main}`: `constDelay_weighted_rate`, `constDelay_randomOut_rate`.
  * `\label{eqn:Constbnd}`: `constDelay_rate_at_stepsize`.
  * Appendix B.1:
    `constDelay_virtual_step_le`, `constDelay_weighted_rate`.

## Formalization Notes

Appendix B.1 drops the `L²` factor in the transient constant `B = 111 σ²` (vs. `111 L² σ²` in
Lemma 4(iii)) and omits `μ ≤ L` / `μ ≤ 1` side conditions in the step-size reduction; the proofs
here keep exact `L²` factors and derive `μ ≤ L` directly from `mu_le_L` without requiring
`μ < 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Set TauCeti TauCeti.Probability
open scoped BigOperators NNReal ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2402_11800

section Helpers

variable {E Ω O : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {mΩ : MeasurableSpace Ω} [MeasurableSpace O]

private lemma integrable_inner_of_sq_cd {P : Measure Ω} {A B : Ω → E}
    (hAm : StronglyMeasurable A) (hBm : StronglyMeasurable B)
    (hA : Integrable (fun ω => ‖A ω‖ ^ 2) P) (hB : Integrable (fun ω => ‖B ω‖ ^ 2) P) :
    Integrable (fun ω => ⟪A ω, B ω⟫_ℝ) P := by
  refine Integrable.mono' ((hA.add hB).div_const 2)
    (StronglyMeasurable.inner hAm hBm).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]; simp only [Pi.add_apply]
  nlinarith [abs_real_inner_le_norm (A ω) (B ω), sq_nonneg (‖A ω‖ - ‖B ω‖)]

private lemma integrable_meanOp_cd {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} (ho : Adapted ℱ o)
    {g : E → O → E} {L σ : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hg_meas : ∀ θ : E, StronglyMeasurable (g θ)) {π : Measure O} [IsProbabilityMeasure π]
    (α : ℝ) (θ₀ : E) (τ t : ℕ) :
    Integrable (fun ω => ‖meanOp g π (virtualIterate α g θ₀ τ (fun k => o k ω) t)‖ ^ 2) P := by
  have hsm := (stronglyMeasurable_comp_meanOp hg hg_meas (π := π)
    (stronglyMeasurable_virtualIterate ho hg hg_meas α θ₀ τ t)).mono (ℱ.le t)
  refine Integrable.mono'
    (((integrable_virtualIterate_norm_sq (P := P) ho hg hg_meas α θ₀ τ t).const_mul
      (2 * L ^ 2)).add (integrable_const (2 * L ^ 2 * σ ^ 2)))
    (hsm.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; simp only [Pi.add_apply]
  have h1 := norm_meanOp_le hg (π := π) (virtualIterate α g θ₀ τ (fun k => o k ω) t)
  nlinarith [norm_nonneg (meanOp g π (virtualIterate α g θ₀ τ (fun k => o k ω) t)),
    sq_nonneg (‖virtualIterate α g θ₀ τ (fun k => o k ω) t‖ - σ), sq_nonneg L]

private lemma sum_weightSeq_telescope {μ α : ℝ} (h : 0.5 * α * μ ≠ 1) (A : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), (weightSeq μ α t * (1 - 0.5 * α * μ) * A t -
      weightSeq μ α t * A (t + 1)) = A 0 - weightSeq μ α T * A (T + 1) := by
  have hne : 1 - 0.5 * α * μ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  induction T with
  | zero =>
      have h0 : weightSeq μ α 0 * (1 - 0.5 * α * μ) = 1 := by
        rw [weightSeq_def, pow_one, inv_mul_cancel₀ hne]
      rw [Finset.sum_range_one, h0, one_mul]
  | succ T ih =>
      rw [Finset.sum_range_succ, ih]
      have hrec : weightSeq μ α (T + 1) * (1 - 0.5 * α * μ) = weightSeq μ α T := by
        rw [weightSeq_succ, mul_assoc, mul_comm (weightSeq μ α T), ← mul_assoc,
          inv_mul_cancel₀ hne, one_mul]
      rw [hrec]; ring

end Helpers

section VirtualStep

variable {E Ω O : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} [MeasurableSpace O]

/-- Combined one-step expected recursion for `virtualIterate` (`eq: mainbound` / `eq:rewriteMe`),
retaining exact `L²` constants and valid for all `τ : ℕ` with `τBar = max τ τMix`. -/
theorem constDelay_virtual_step_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} {κ : Kernel O O} [IsMarkovKernel κ]
    (hMC : IsMarkovChain ℱ o κ P) {g : E → O → E} {L σ μ α : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    {π : Measure O} [IsProbabilityMeasure π] {τMix : ℕ} (hMix : IsMixingTime g κ π α τMix)
    {θ₀ θStar : E} (hroot : IsSARoot g π θStar) (hmono : IsStronglyMonotone g π θStar μ)
    (hL : 1 ≤ L) (hσ : 1 ≤ σ) (hθ₀ : ‖θ₀‖ ≤ σ) (hstar : ‖θStar‖ ≤ σ)
    (hα : 0 ≤ α) (hτMix : 1 ≤ τMix) (hstep : α ≤ 1 / (36 * L * (τMix : ℝ)))
    (τ t : ℕ) :
    let τBar := max τ τMix
    ∫ ω, ‖virtualIterate α g θ₀ τ (fun k => o k ω) (t + 1) - θStar‖ ^ 2 ∂P ≤
      (1 - 2 * α * μ + 38 * α ^ 2 * (τBar : ℝ) * L ^ 2) *
          ∫ ω, ‖virtualIterate α g θ₀ τ (fun k => o k ω) t - θStar‖ ^ 2 ∂P +
        86 * α ^ 2 * (τBar : ℝ) * L ^ 2 * σ ^ 2 +
        4 * α ^ 2 * L ^ 2 *
          ∫ ω, ‖constDelayGap α g θ₀ τ (fun k => o k ω) t‖ ^ 2 ∂P +
        20 * α ^ 2 * L ^ 2 * ∑ l ∈ Finset.Ico (t - τBar) t,
          (∫ ω, ‖constDelayGap α g θ₀ τ (fun k => o k ω) l‖ ^ 2 ∂P +
            2 * ∫ ω, ‖virtualIterate α g θ₀ τ (fun k => o k ω) l - θStar‖ ^ 2 ∂P) +
        (if t < τMix then 222 * α * L ^ 2 * σ ^ 2 else 0) := by
  intro τBar
  let th := fun l ω => constDelaySeq α g θ₀ τ (fun k => o k ω) l
  let thT := fun l ω => virtualIterate α g θ₀ τ (fun k => o k ω) l
  let e := fun l ω => constDelayGap α g θ₀ τ (fun k => o k ω) l
  have hθ_sm := fun l => (stronglyMeasurable_constDelaySeq hMC.adapted hg hg_meas α θ₀ τ l).mono
    (ℱ.le l)
  have hv_sm := fun l => (stronglyMeasurable_virtualIterate hMC.adapted hg hg_meas α θ₀ τ l).mono
    (ℱ.le l)
  have hop_sm := fun l => (stronglyMeasurable_comp_op hMC.adapted hg hg_meas (s := l) (t := l)
    (stronglyMeasurable_constDelaySeq hMC.adapted hg hg_meas α θ₀ τ l)).mono (ℱ.le (max l l))
  have hopv_sm := fun l => (stronglyMeasurable_comp_op hMC.adapted hg hg_meas (s := l) (t := l)
    (stronglyMeasurable_virtualIterate hMC.adapted hg hg_meas α θ₀ τ l)).mono (ℱ.le (max l l))
  have hm_sm := fun l => (stronglyMeasurable_comp_meanOp hg hg_meas (π := π)
    (stronglyMeasurable_virtualIterate hMC.adapted hg hg_meas α θ₀ τ l)).mono (ℱ.le l)
  have hv_sq := fun l => integrable_virtualIterate_norm_sq (P := P) hMC.adapted hg hg_meas α θ₀ τ l
  have hθ_sq := fun l => integrable_constDelaySeq_norm_sq (P := P) hMC.adapted hg hg_meas α θ₀ τ l
  have hr_sq := fun l =>
    integrable_virtualIterate_dist_sq (P := P) hMC.adapted hg hg_meas α θ₀ θStar τ l
  have he_sq := fun l => integrable_constDelayGap_norm_sq (P := P) hMC.adapted hg hg_meas α θ₀ τ l
  have hop_sq : Integrable (fun ω => ‖g (th t ω) (o t ω)‖ ^ 2) P :=
    integrable_op_norm_sq hMC.adapted hg hg_meas
      (stronglyMeasurable_constDelaySeq hMC.adapted hg hg_meas α θ₀ τ t) (hθ_sq t)
  have hopv_sq : Integrable (fun ω => ‖g (thT t ω) (o t ω)‖ ^ 2) P :=
    integrable_op_norm_sq hMC.adapted hg hg_meas
      (stronglyMeasurable_virtualIterate hMC.adapted hg hg_meas α θ₀ τ t) (hv_sq t)
  have hm_sq := integrable_meanOp_cd (P := P) hMC.adapted hg hg_meas (π := π) α θ₀ τ t
  have h1_int : Integrable (fun ω => ⟪meanOp g π (thT t ω), thT t ω - θStar⟫_ℝ) P :=
    integrable_inner_of_sq_cd (hm_sm t) ((hv_sm t).sub stronglyMeasurable_const) hm_sq (hr_sq t)
  have hop_sub_sq : Integrable (fun ω => ‖g (th t ω) (o t ω) - g (thT t ω) (o t ω)‖ ^ 2) P :=
    (integrable_add_smul_norm_sq (α := (-1 : ℝ)) (hop_sm t) (hopv_sm t) hop_sq hopv_sq).congr
      (Eventually.of_forall fun ω => by
        dsimp only [th, thT]
        rw [neg_one_smul, ← sub_eq_add_neg])
  have hm_int : Integrable (fun ω =>
      ⟪g (th t ω) (o t ω) - g (thT t ω) (o t ω), thT t ω - θStar⟫_ℝ) P :=
    integrable_inner_of_sq_cd ((hop_sm t).sub (hopv_sm t))
      ((hv_sm t).sub stronglyMeasurable_const) hop_sub_sq (hr_sq t)
  have hh_int := integrable_inner_mixing_virtualIterate (P := P) hMC.adapted hg hg_meas (π := π)
    α θ₀ θStar τ t
  have hpt : ∀ ω, ‖thT (t + 1) ω - θStar‖ ^ 2 ≤
      (1 - 2 * α * μ) * ‖thT t ω - θStar‖ ^ 2 +
        2 * α * ⟪thT t ω - θStar, g (thT t ω) (o t ω) - meanOp g π (thT t ω)⟫_ℝ +
        2 * α * ⟪g (th t ω) (o t ω) - g (thT t ω) (o t ω), thT t ω - θStar⟫_ℝ +
        α ^ 2 * ‖g (th t ω) (o t ω)‖ ^ 2 := fun ω => by
    have hexp : ‖thT (t + 1) ω - θStar‖ ^ 2 = ‖thT t ω - θStar‖ ^ 2 +
        2 * α * ⟪g (th t ω) (o t ω), thT t ω - θStar⟫_ℝ + α ^ 2 * ‖g (th t ω) (o t ω)‖ ^ 2 := by
      have hv : thT (t + 1) ω - θStar = (thT t ω - θStar) + α • g (th t ω) (o t ω) := by
        dsimp [thT, th]; rw [virtualIterate_succ]; abel
      rw [hv, norm_add_sq_real, inner_smul_right, real_inner_comm (thT t ω - θStar),
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    have hmono_ω : ⟪meanOp g π (thT t ω), thT t ω - θStar⟫_ℝ ≤ -μ * ‖thT t ω - θStar‖ ^ 2 := by
      have h0 := inner_sub_meanOp_ge hroot hmono (thT t ω)
      rw [norm_sub_rev θStar (thT t ω), ← neg_sub (thT t ω) θStar, inner_neg_left,
        real_inner_comm] at h0
      linarith
    have hsplit : ⟪g (th t ω) (o t ω), thT t ω - θStar⟫_ℝ =
        ⟪meanOp g π (thT t ω), thT t ω - θStar⟫_ℝ +
          ⟪thT t ω - θStar, g (thT t ω) (o t ω) - meanOp g π (thT t ω)⟫_ℝ +
          ⟪g (th t ω) (o t ω) - g (thT t ω) (o t ω), thT t ω - θStar⟫_ℝ := by
      have hcomm :
          ⟪thT t ω - θStar, g (thT t ω) (o t ω) - meanOp g π (thT t ω)⟫_ℝ =
            ⟪g (thT t ω) (o t ω) - meanOp g π (thT t ω), thT t ω - θStar⟫_ℝ :=
        real_inner_comm _ _
      rw [hcomm, ← inner_add_left, ← inner_add_left]
      congr 1; abel
    rw [hexp, hsplit]; nlinarith
  have hR12 : Integrable (fun ω =>
      (1 - 2 * α * μ) * ‖thT t ω - θStar‖ ^ 2 +
        2 * α * ⟪thT t ω - θStar, g (thT t ω) (o t ω) - meanOp g π (thT t ω)⟫_ℝ) P :=
    ((hr_sq t).const_mul _).add (hh_int.const_mul _)
  have hR123 : Integrable (fun ω =>
      (1 - 2 * α * μ) * ‖thT t ω - θStar‖ ^ 2 +
        2 * α * ⟪thT t ω - θStar, g (thT t ω) (o t ω) - meanOp g π (thT t ω)⟫_ℝ +
        2 * α * ⟪g (th t ω) (o t ω) - g (thT t ω) (o t ω), thT t ω - θStar⟫_ℝ) P :=
    hR12.add (hm_int.const_mul _)
  have hR_int : Integrable (fun ω =>
      (1 - 2 * α * μ) * ‖thT t ω - θStar‖ ^ 2 +
        2 * α * ⟪thT t ω - θStar, g (thT t ω) (o t ω) - meanOp g π (thT t ω)⟫_ℝ +
        2 * α * ⟪g (th t ω) (o t ω) - g (thT t ω) (o t ω), thT t ω - θStar⟫_ℝ +
        α ^ 2 * ‖g (th t ω) (o t ω)‖ ^ 2) P :=
    hR123.add (hop_sq.const_mul _)
  have hm_int_all := (integral_mono (hr_sq (t + 1)) hR_int hpt).trans_eq (by
    rw [integral_add hR123 (hop_sq.const_mul _), integral_add hR12 (hm_int.const_mul _),
      integral_add ((hr_sq t).const_mul _) (hh_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul])
  have hmix_bd := expect_inner_mixing_virtualIterate_le hMC hg hg_meas hMix hL hσ hθ₀ hstar
    hα hτMix hstep τ t
  have hop_bd : ∫ ω, ‖g (th t ω) (o t ω)‖ ^ 2 ∂P ≤
      4 * L ^ 2 * ∫ ω, ‖e t ω‖ ^ 2 ∂P + 8 * L ^ 2 * ∫ ω, ‖thT t ω - θStar‖ ^ 2 ∂P +
        10 * L ^ 2 * σ ^ 2 := by
    have hi12 : Integrable (fun ω =>
        4 * L ^ 2 * ‖e t ω‖ ^ 2 + 8 * L ^ 2 * ‖thT t ω - θStar‖ ^ 2) P :=
      ((he_sq t).const_mul _).add ((hr_sq t).const_mul _)
    have hi : Integrable (fun ω =>
        4 * L ^ 2 * ‖e t ω‖ ^ 2 + 8 * L ^ 2 * ‖thT t ω - θStar‖ ^ 2 + 10 * L ^ 2 * σ ^ 2) P :=
      hi12.add (integrable_const _)
    exact (integral_mono hop_sq hi fun ω =>
      norm_op_sq_le_virtualIterate hg hstar α θ₀ τ (fun k => o k ω) t).trans_eq (by
        rw [integral_add hi12 (integrable_const _),
          integral_add ((he_sq t).const_mul _) ((hr_sq t).const_mul _),
          integral_const_mul, integral_const_mul, integral_const, smul_eq_mul, Measure.real_def,
          measure_univ, ENNReal.toReal_one, one_mul])
  have hm_bd : ∫ ω, ⟪g (th t ω) (o t ω) - g (thT t ω) (o t ω), thT t ω - θStar⟫_ℝ ∂P ≤
      6 * α * (τ : ℝ) * L ^ 2 * σ ^ 2 +
        3 * α * (τ : ℝ) * L ^ 2 * ∫ ω, ‖thT t ω - θStar‖ ^ 2 ∂P +
        2 * α * L ^ 2 * ∑ l ∈ Finset.Ico (t - τ) t,
          (∫ ω, ‖e l ω‖ ^ 2 ∂P + 2 * ∫ ω, ‖thT l ω - θStar‖ ^ 2 ∂P) := by
    let F : Ω → ℝ := fun ω => 6 * α * (τ : ℝ) * L ^ 2 * σ ^ 2 +
      3 * α * (τ : ℝ) * L ^ 2 * ‖thT t ω - θStar‖ ^ 2 +
      2 * α * L ^ 2 * ∑ l ∈ Finset.Ico (t - τ) t, (‖e l ω‖ ^ 2 + 2 * ‖thT l ω - θStar‖ ^ 2)
    have hF_term : ∀ l, Integrable (fun ω => ‖e l ω‖ ^ 2 + 2 * ‖thT l ω - θStar‖ ^ 2) P :=
      fun l => (he_sq l).add ((hr_sq l).const_mul 2)
    have hF_sum : Integrable (fun ω => ∑ l ∈ Finset.Ico (t - τ) t,
        (‖e l ω‖ ^ 2 + 2 * ‖thT l ω - θStar‖ ^ 2)) P :=
      integrable_finsetSum _ fun l _ => hF_term l
    have hF12 : Integrable (fun ω => 6 * α * (τ : ℝ) * L ^ 2 * σ ^ 2 +
        3 * α * (τ : ℝ) * L ^ 2 * ‖thT t ω - θStar‖ ^ 2) P :=
      (integrable_const _).add ((hr_sq t).const_mul _)
    have hF_int : Integrable F P :=
      hF12.add (hF_sum.const_mul _)
    refine (integral_mono hm_int hF_int fun ω =>
      inner_sub_op_virtualIterate_le hg hα hstar θ₀ τ (fun k => o k ω) t).trans_eq ?_
    dsimp only [F]
    rw [integral_add hF12 (hF_sum.const_mul _),
      integral_add (integrable_const _) ((hr_sq t).const_mul _),
      integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
      integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun l _ => hF_term l]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun l _ => by
      rw [integral_add (he_sq l) ((hr_sq l).const_mul 2), integral_const_mul]
  have hsub_mix : ∑ l ∈ Finset.Ico (t - τMix) t,
        (∫ ω, ‖e l ω‖ ^ 2 ∂P + 2 * ∫ ω, ‖thT l ω - θStar‖ ^ 2 ∂P) ≤
      ∑ l ∈ Finset.Ico (t - τBar) t,
        (∫ ω, ‖e l ω‖ ^ 2 ∂P + 2 * ∫ ω, ‖thT l ω - θStar‖ ^ 2 ∂P) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico_left (Nat.sub_le_sub_left (le_max_right τ τMix) t))
      fun _ _ _ => add_nonneg (integral_nonneg fun _ => sq_nonneg _)
        (mul_nonneg zero_le_two (integral_nonneg fun _ => sq_nonneg _))
  have hsub_tau : ∑ l ∈ Finset.Ico (t - τ) t,
        (∫ ω, ‖e l ω‖ ^ 2 ∂P + 2 * ∫ ω, ‖thT l ω - θStar‖ ^ 2 ∂P) ≤
      ∑ l ∈ Finset.Ico (t - τBar) t,
        (∫ ω, ‖e l ω‖ ^ 2 ∂P + 2 * ∫ ω, ‖thT l ω - θStar‖ ^ 2 ∂P) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico_left (Nat.sub_le_sub_left (le_max_left τ τMix) t))
      fun _ _ _ => add_nonneg (integral_nonneg fun _ => sq_nonneg _)
        (mul_nonneg zero_le_two (integral_nonneg fun _ => sq_nonneg _))
  have hτ_le : (τ : ℝ) ≤ (τBar : ℝ) := Nat.cast_le.mpr (le_max_left τ τMix)
  have hτMix_le : (τMix : ℝ) ≤ (τBar : ℝ) := Nat.cast_le.mpr (le_max_right τ τMix)
  have h1τBar : (1 : ℝ) ≤ (τBar : ℝ) :=
    Nat.one_le_cast.mpr (hτMix.trans (le_max_right τ τMix))
  have hm_tot : 2 * α * ∫ ω, ⟪thT t ω - θStar, g (thT t ω) (o t ω) - meanOp g π (thT t ω)⟫_ℝ ∂P ≤
      2 * α * (4 * α * (τMix : ℝ) * L ^ 2 * (8 * σ ^ 2 + 3 * ∫ ω, ‖thT t ω - θStar‖ ^ 2 ∂P) +
        8 * α * L ^ 2 * ∑ l ∈ Finset.Ico (t - τMix) t,
          (∫ ω, ‖e l ω‖ ^ 2 ∂P + 2 * ∫ ω, ‖thT l ω - θStar‖ ^ 2 ∂P) +
        (if t < τMix then 111 * L ^ 2 * σ ^ 2 else 0)) :=
    mul_le_mul_of_nonneg_left hmix_bd (by linarith)
  have hd_tot := mul_le_mul_of_nonneg_left hm_bd (show 0 ≤ 2 * α by linarith)
  have hop_tot := mul_le_mul_of_nonneg_left hop_bd (sq_nonneg α)
  have hr_nn : 0 ≤ ∫ ω, ‖thT t ω - θStar‖ ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hR1 : 24 * α ^ 2 * (τMix : ℝ) * L ^ 2 * ∫ ω, ‖thT t ω - θStar‖ ^ 2 ∂P ≤
      24 * α ^ 2 * (τBar : ℝ) * L ^ 2 * ∫ ω, ‖thT t ω - θStar‖ ^ 2 ∂P := by gcongr
  have hR2 : 6 * α ^ 2 * (τ : ℝ) * L ^ 2 * ∫ ω, ‖thT t ω - θStar‖ ^ 2 ∂P ≤
      6 * α ^ 2 * (τBar : ℝ) * L ^ 2 * ∫ ω, ‖thT t ω - θStar‖ ^ 2 ∂P := by gcongr
  have hR3 : 8 * α ^ 2 * L ^ 2 * ∫ ω, ‖thT t ω - θStar‖ ^ 2 ∂P ≤
      8 * α ^ 2 * (τBar : ℝ) * L ^ 2 * ∫ ω, ‖thT t ω - θStar‖ ^ 2 ∂P := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1τBar
      (show 0 ≤ 8 * α ^ 2 * L ^ 2 by positivity)) hr_nn
    linarith
  have hS1 : 64 * α ^ 2 * (τMix : ℝ) * L ^ 2 * σ ^ 2 ≤
      64 * α ^ 2 * (τBar : ℝ) * L ^ 2 * σ ^ 2 := by gcongr
  have hS2 : 12 * α ^ 2 * (τ : ℝ) * L ^ 2 * σ ^ 2 ≤
      12 * α ^ 2 * (τBar : ℝ) * L ^ 2 * σ ^ 2 := by gcongr
  have hS3 : 10 * α ^ 2 * L ^ 2 * σ ^ 2 ≤ 10 * α ^ 2 * (τBar : ℝ) * L ^ 2 * σ ^ 2 := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1τBar
      (show 0 ≤ 10 * α ^ 2 * L ^ 2 by positivity)) (sq_nonneg σ)
    linarith
  have hS_sum1 := mul_le_mul_of_nonneg_left hsub_mix (show 0 ≤ 16 * α ^ 2 * L ^ 2 by positivity)
  have hS_sum2 := mul_le_mul_of_nonneg_left hsub_tau (show 0 ≤ 4 * α ^ 2 * L ^ 2 by positivity)
  have h_ite : 2 * α * (if t < τMix then 111 * L ^ 2 * σ ^ 2 else 0) =
      if t < τMix then 222 * α * L ^ 2 * σ ^ 2 else 0 := by split_ifs <;> ring
  dsimp only [th, thT, e] at *
  linarith

end VirtualStep

private lemma constDelay_weighted_rate_algebra {μ L σ α r0 : ℝ} {τ τMix T : ℕ}
    {R_t Rt_t E_t Th_t : ℕ → ℝ}
    (hμ_pos : 0 < μ) (hL_pos : 0 < L) (hμL : μ ≤ L) (_hσ : 0 ≤ σ)
    (hα : 0 < α) (hτMix : 1 ≤ τMix)
    (hstep : α ≤ μ / (240 * L ^ 2 * (max τ τMix : ℝ)))
    (_hR_nn : ∀ t, 0 ≤ R_t t) (hRt_nn : ∀ t, 0 ≤ Rt_t t) (hE_nn : ∀ t, 0 ≤ E_t t)
    (hR_le_Rt : ∀ t, R_t t ≤ 2 * Rt_t t + 2 * E_t t)
    (hRt0 : Rt_t 0 = r0) (hr0 : 0 ≤ r0)
    (hp1_path : ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * E_t t ≤
      4 * weightSum μ α T * α ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 * σ ^ 2 +
        16 * α ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 *
          ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Th_t t)
    (hTh_le_Rt : ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Th_t t ≤
      2 * ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t + 2 * weightSum μ α T * σ ^ 2)
    (hstep_v : ∀ t, Rt_t (t + 1) ≤
      (1 - 2 * α * μ + 38 * α ^ 2 * ((max τ τMix : ℕ) : ℝ) * L ^ 2) * Rt_t t +
        86 * α ^ 2 * ((max τ τMix : ℕ) : ℝ) * L ^ 2 * σ ^ 2 +
        4 * α ^ 2 * L ^ 2 * E_t t +
        20 * α ^ 2 * L ^ 2 * ∑ l ∈ Finset.Ico (t - max τ τMix) t, (E_t l + 2 * Rt_t l) +
        (if t < τMix then 222 * α * L ^ 2 * σ ^ 2 else 0)) :
    let τBar := max τ τMix
    let W := weightSum μ α T
    ∑ t ∈ Finset.range (T + 1), (weightSeq μ α t / W) * R_t t ≤
      Real.exp (-0.5 * α * μ * (T : ℝ)) *
          (2 * r0 / (α * μ) + 888 * (τBar : ℝ) * L ^ 2 * σ ^ 2 / μ) +
        180 * α * (τBar : ℝ) * L ^ 2 * σ ^ 2 / μ := by
  intro τBar W
  have hτBar_ge1 : 1 ≤ τBar := hτMix.trans (le_max_right τ τMix)
  have hτBar_pos : (0 : ℝ) < τBar := Nat.cast_pos.mpr hτBar_ge1
  have h1τBar : (1 : ℝ) ≤ τBar := Nat.one_le_cast.mpr hτBar_ge1
  have hτle : τ ≤ τBar := le_max_left τ τMix
  have hτBar_cast : (τBar : ℝ) = max (τ : ℝ) (τMix : ℝ) := Nat.cast_max τ τMix
  have hstep' : α ≤ μ / (240 * L ^ 2 * (τBar : ℝ)) := by rwa [hτBar_cast]
  have hL0 := hL_pos.ne'; have hT0 := hτBar_pos.ne'
  have hαLτ : α * (τBar : ℝ) * L ≤ 1 / 240 := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hstep' hτBar_pos.le)
      hL_pos.le
    have h2 : μ / (240 * L ^ 2 * (τBar : ℝ)) * (τBar : ℝ) * L = μ / (240 * L) := by field_simp
    rw [h2] at h1
    exact h1.trans (by rw [div_le_iff₀ (by positivity : 0 < 240 * L)]; linarith only [hμL])
  have hαμ : α * μ ≤ 1 / (2 * (τBar : ℝ)) := by
    calc α * μ ≤ (μ / (240 * L ^ 2 * (τBar : ℝ))) * μ :=
          mul_le_mul_of_nonneg_right hstep' hμ_pos.le
      _ = (μ / L) ^ 2 / (240 * (τBar : ℝ)) := by field_simp
      _ ≤ 1 ^ 2 / (240 * (τBar : ℝ)) := by gcongr; exact (div_le_one hL_pos).mpr hμL
      _ ≤ 1 / (2 * (τBar : ℝ)) :=
          div_le_div₀ (by positivity) (by simp) (by positivity) (by linarith only [hτBar_pos])
  have hhalf_lt : 0.5 * α * μ < 1 := by
    have : 1 / (2 * (τBar : ℝ)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [h1τBar])
    linarith only [hαμ, this]
  have hw_pos : ∀ t, 0 < weightSeq μ α t := fun t => weightSeq_pos hhalf_lt t
  have hW_pos : 0 < W := weightSum_pos hhalf_lt T
  have hp1 : ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * E_t t ≤
      36 * W * α ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 * σ ^ 2 +
        32 * α ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 *
          ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t := by
    have h16 := mul_le_mul_of_nonneg_left hTh_le_Rt (show 0 ≤ 16 * α ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 by
      positivity)
    have hdist : 16 * α ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 *
          (2 * ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t + 2 * W * σ ^ 2) =
        32 * W * α ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 * σ ^ 2 +
          32 * α ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 * ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t :=
      by ring
    linarith only [hp1_path, h16, hdist]
  have hp2 : ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * ∑ l ∈ Finset.Ico (t - τBar) t,
        (E_t l + 2 * Rt_t l) ≤
      2 * (τBar : ℝ) * ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * E_t t +
        4 * (τBar : ℝ) * ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t := by
    calc ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * ∑ l ∈ Finset.Ico (t - τBar) t,
            (E_t l + 2 * Rt_t l)
        ≤ ∑ t ∈ Finset.range (T + 1), ∑ l ∈ Finset.Ico (t - τBar) t,
            2 * (weightSeq μ α l * (E_t l + 2 * Rt_t l)) := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun l hl => ?_
          rw [Finset.mem_Ico] at hl
          have hw := weightSeq_le_two_mul hμ_pos hα.le hτBar_ge1 hαμ
            (by omega : t - l ≤ 2 * τBar) t
          rw [show t - (t - l) = l by omega] at hw
          exact (mul_le_mul_of_nonneg_right hw (add_nonneg (hE_nn l) (mul_nonneg zero_le_two
            (hRt_nn l)))).trans_eq (by ring)
      _ = 2 * ∑ t ∈ Finset.range (T + 1), ∑ l ∈ Finset.Ico (t - τBar) t,
            weightSeq μ α l * (E_t l + 2 * Rt_t l) := by simp only [← Finset.mul_sum]
      _ ≤ 2 * ((τBar : ℝ) * ∑ t ∈ Finset.range (T + 1),
            weightSeq μ α t * (E_t t + 2 * Rt_t t)) := by
          gcongr
          exact sum_range_sum_Ico_sub_le (fun l => mul_nonneg (hw_pos l).le
            (add_nonneg (hE_nn l) (mul_nonneg zero_le_two (hRt_nn l)))) T τBar
      _ = _ := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          rw [show ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * (2 * Rt_t t) =
              2 * ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring]
          ring
  have hstep_all : ∀ t, Rt_t (t + 1) ≤
      (1 - α * μ + 38 * α ^ 2 * (τBar : ℝ) * L ^ 2) * Rt_t t - (α * μ / 2) * R_t t +
        86 * α ^ 2 * (τBar : ℝ) * L ^ 2 * σ ^ 2 +
        α * (μ + 4 * α * L ^ 2) * E_t t +
        20 * α ^ 2 * L ^ 2 * ∑ l ∈ Finset.Ico (t - τBar) t, (E_t l + 2 * Rt_t l) +
        (if t < τMix then 222 * α * L ^ 2 * σ ^ 2 else 0) := fun t => by
    have hv := hstep_v t
    have hαμ2 : (α * μ / 2) * R_t t ≤ α * μ * Rt_t t + α * μ * E_t t := by
      have h0 := mul_le_mul_of_nonneg_left (hR_le_Rt t) (show 0 ≤ α * μ / 2 by positivity)
      linarith only [h0]
    have hsplit1 : (1 - 2 * α * μ + 38 * α ^ 2 * (τBar : ℝ) * L ^ 2) * Rt_t t =
        (1 - α * μ + 38 * α ^ 2 * (τBar : ℝ) * L ^ 2) * Rt_t t - α * μ * Rt_t t := by ring
    have hsplit2 : 4 * α ^ 2 * L ^ 2 * E_t t + α * μ * E_t t =
        α * (μ + 4 * α * L ^ 2) * E_t t := by ring
    linarith only [hv, hαμ2, hsplit1, hsplit2]
  have hsum_w : ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t (t + 1) ≤
      (1 - α * μ + 38 * α ^ 2 * (τBar : ℝ) * L ^ 2) *
          ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t -
        (α * μ / 2) * ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * R_t t +
        86 * W * α ^ 2 * (τBar : ℝ) * L ^ 2 * σ ^ 2 +
        α * (μ + 4 * α * L ^ 2) * ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * E_t t +
        20 * α ^ 2 * L ^ 2 * ∑ t ∈ Finset.range (T + 1),
          weightSeq μ α t * ∑ l ∈ Finset.Ico (t - τBar) t, (E_t l + 2 * Rt_t l) +
        ∑ t ∈ Finset.range (T + 1),
          weightSeq μ α t * (if t < τMix then 222 * α * L ^ 2 * σ ^ 2 else 0) := by
    let S_t : ℕ → ℝ := fun t => ∑ l ∈ Finset.Ico (t - τBar) t, (E_t l + 2 * Rt_t l)
    have h1 : ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t (t + 1) ≤
        ∑ t ∈ Finset.range (T + 1),
          (weightSeq μ α t * ((1 - α * μ + 38 * α ^ 2 * (τBar : ℝ) * L ^ 2) * Rt_t t) -
            weightSeq μ α t * ((α * μ / 2) * R_t t) +
            weightSeq μ α t * (86 * α ^ 2 * (τBar : ℝ) * L ^ 2 * σ ^ 2) +
            weightSeq μ α t * (α * (μ + 4 * α * L ^ 2) * E_t t) +
            weightSeq μ α t * (20 * α ^ 2 * L ^ 2 * S_t t) +
            weightSeq μ α t * (if t < τMix then 222 * α * L ^ 2 * σ ^ 2 else 0)) :=
      Finset.sum_le_sum fun t _ => by
        have hs := mul_le_mul_of_nonneg_left (hstep_all t) (hw_pos t).le
        exact hs.trans_eq (by dsimp only [S_t]; ring)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1
    have h86 : ∑ t ∈ Finset.range (T + 1),
          weightSeq μ α t * (86 * α ^ 2 * (τBar : ℝ) * L ^ 2 * σ ^ 2) =
        86 * W * α ^ 2 * (τBar : ℝ) * L ^ 2 * σ ^ 2 := by
      rw [← Finset.sum_mul, ← weightSum_def]; ring
    have hmul1 : ∑ t ∈ Finset.range (T + 1), weightSeq μ α t *
          ((1 - α * μ + 38 * α ^ 2 * (τBar : ℝ) * L ^ 2) * Rt_t t) =
        (1 - α * μ + 38 * α ^ 2 * (τBar : ℝ) * L ^ 2) *
          ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
    have hmul2 : ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * ((α * μ / 2) * R_t t) =
        (α * μ / 2) * ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * R_t t := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
    have hmul3 : ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * (α * (μ + 4 * α * L ^ 2) * E_t t) =
        α * (μ + 4 * α * L ^ 2) * ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * E_t t := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
    have hmul4 : ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * (20 * α ^ 2 * L ^ 2 * S_t t) =
        20 * α ^ 2 * L ^ 2 * ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * S_t t := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
    rw [h86, hmul1, hmul2, hmul3, hmul4] at h1
    dsimp only [S_t] at h1; exact h1
  have hτ_le_r : (τ : ℝ) ≤ (τBar : ℝ) := Nat.cast_le.mpr hτle
  have hατL_le : α * (τ : ℝ) * L ≤ 1 / 240 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_le_r hα.le) hL_pos.le).trans hαLτ
  have hα_mul_L : α * (μ + 4 * α * L ^ 2) ≤ 2 * α * L := by
    have hαL : α * L ≤ 1 / 240 := by
      have h1 : α * L * 1 ≤ α * L * (τBar : ℝ) :=
        mul_le_mul_of_nonneg_left h1τBar (mul_nonneg hα.le hL_pos.le)
      nlinarith only [h1, hαLτ]
    have h4 : 4 * (α * L) ≤ 1 := by linarith only [hαL]
    have h4L : 4 * α * L ^ 2 ≤ L := by
      calc 4 * α * L ^ 2 = 4 * (α * L) * L := by ring
        _ ≤ 1 * L := mul_le_mul_of_nonneg_right h4 hL_pos.le
        _ = L := one_mul L
    calc α * (μ + 4 * α * L ^ 2) ≤ α * (L + L) := by gcongr
      _ = 2 * α * L := by ring
  have hp1_scaled : α * (μ + 4 * α * L ^ 2) *
        ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * E_t t ≤
      W * α ^ 2 * (τBar : ℝ) * L ^ 2 * σ ^ 2 +
        α ^ 2 * (τBar : ℝ) * L ^ 2 * ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t := by
    have hp1_nn : 0 ≤ ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * E_t t :=
      Finset.sum_nonneg fun t _ => mul_nonneg (hw_pos t).le (hE_nn t)
    have h1 := (mul_le_mul_of_nonneg_right hα_mul_L hp1_nn).trans
      (mul_le_mul_of_nonneg_left hp1 (by positivity : 0 ≤ 2 * α * L))
    have hRt_sum_nn : 0 ≤ ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t :=
      Finset.sum_nonneg fun t _ => mul_nonneg (hw_pos t).le (hRt_nn t)
    have hA : 2 * α * L * (36 * W * α ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 * σ ^ 2) ≤
        W * α ^ 2 * (τBar : ℝ) * L ^ 2 * σ ^ 2 := by
      calc 2 * α * L * (36 * W * α ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 * σ ^ 2)
          = 72 * (α * (τ : ℝ) * L) * (W * α ^ 2 * (τ : ℝ) * L ^ 2 * σ ^ 2) := by ring
        _ ≤ 72 * (1 / 240) * (W * α ^ 2 * (τBar : ℝ) * L ^ 2 * σ ^ 2) := by gcongr
        _ ≤ 1 * (W * α ^ 2 * (τBar : ℝ) * L ^ 2 * σ ^ 2) := by gcongr; norm_num
        _ = W * α ^ 2 * (τBar : ℝ) * L ^ 2 * σ ^ 2 := one_mul _
    have hB : 2 * α * L * (32 * α ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 *
          ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t) ≤
        α ^ 2 * (τBar : ℝ) * L ^ 2 * ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t := by
      calc 2 * α * L * (32 * α ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 *
            ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t)
          = 64 * (α * (τ : ℝ) * L) * (α ^ 2 * (τ : ℝ) * L ^ 2 *
              ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t) := by ring
        _ ≤ 64 * (1 / 240) * (α ^ 2 * (τBar : ℝ) * L ^ 2 *
              ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t) := by gcongr
        _ ≤ 1 * (α ^ 2 * (τBar : ℝ) * L ^ 2 *
              ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t) := by gcongr; norm_num
        _ = α ^ 2 * (τBar : ℝ) * L ^ 2 *
              ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t := one_mul _
    have hdist : 2 * α * L * (36 * W * α ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 * σ ^ 2 +
          32 * α ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 *
            ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t) =
        2 * α * L * (36 * W * α ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 * σ ^ 2) +
          2 * α * L * (32 * α ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 *
            ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t) := by ring
    linarith only [h1, hdist, hA, hB]
  have hp2_scaled : 20 * α ^ 2 * L ^ 2 * ∑ t ∈ Finset.range (T + 1), weightSeq μ α t *
        ∑ l ∈ Finset.Ico (t - τBar) t, (E_t l + 2 * Rt_t l) ≤
      W * α ^ 2 * (τBar : ℝ) * L ^ 2 * σ ^ 2 +
        81 * α ^ 2 * (τBar : ℝ) * L ^ 2 *
          ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t := by
    have hRt_sum_nn : 0 ≤ ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t :=
      Finset.sum_nonneg fun t _ => mul_nonneg (hw_pos t).le (hRt_nn t)
    have h1 := mul_le_mul_of_nonneg_left hp2 (show 0 ≤ 20 * α ^ 2 * L ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hp1
      (show 0 ≤ 40 * α ^ 2 * (τBar : ℝ) * L ^ 2 by positivity)
    have hA : 40 * α ^ 2 * (τBar : ℝ) * L ^ 2 * (36 * W * α ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 * σ ^ 2) ≤
        W * α ^ 2 * (τBar : ℝ) * L ^ 2 * σ ^ 2 := by
      calc 40 * α ^ 2 * (τBar : ℝ) * L ^ 2 * (36 * W * α ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 * σ ^ 2)
          = 1440 * (α * (τ : ℝ) * L) ^ 2 * (W * α ^ 2 * (τBar : ℝ) * L ^ 2 * σ ^ 2) := by ring
        _ ≤ 1440 * (1 / 240) ^ 2 * (W * α ^ 2 * (τBar : ℝ) * L ^ 2 * σ ^ 2) := by gcongr
        _ ≤ 1 * (W * α ^ 2 * (τBar : ℝ) * L ^ 2 * σ ^ 2) := by gcongr; norm_num
        _ = W * α ^ 2 * (τBar : ℝ) * L ^ 2 * σ ^ 2 := one_mul _
    have hB : 40 * α ^ 2 * (τBar : ℝ) * L ^ 2 * (32 * α ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 *
          ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t) ≤
        α ^ 2 * (τBar : ℝ) * L ^ 2 * ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t := by
      calc 40 * α ^ 2 * (τBar : ℝ) * L ^ 2 * (32 * α ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 *
            ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t)
          = 1280 * (α * (τ : ℝ) * L) ^ 2 * (α ^ 2 * (τBar : ℝ) * L ^ 2 *
              ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t) := by ring
        _ ≤ 1280 * (1 / 240) ^ 2 * (α ^ 2 * (τBar : ℝ) * L ^ 2 *
              ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t) := by gcongr
        _ ≤ 1 * (α ^ 2 * (τBar : ℝ) * L ^ 2 *
              ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t) := by gcongr; norm_num
        _ = α ^ 2 * (τBar : ℝ) * L ^ 2 *
              ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t := one_mul _
    have hd1 : 20 * α ^ 2 * L ^ 2 * (2 * (τBar : ℝ) *
            ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * E_t t +
          4 * (τBar : ℝ) * ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t) =
        40 * α ^ 2 * (τBar : ℝ) * L ^ 2 * ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * E_t t +
          80 * α ^ 2 * (τBar : ℝ) * L ^ 2 *
            ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t := by ring
    have hd2 : 40 * α ^ 2 * (τBar : ℝ) * L ^ 2 * (36 * W * α ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 * σ ^ 2 +
          32 * α ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 *
            ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t) =
        40 * α ^ 2 * (τBar : ℝ) * L ^ 2 * (36 * W * α ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 * σ ^ 2) +
          40 * α ^ 2 * (τBar : ℝ) * L ^ 2 * (32 * α ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 *
            ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t) := by ring
    linarith only [h1, hd1, h2, hd2, hA, hB]
  have hinit_sum : ∑ t ∈ Finset.range (T + 1), weightSeq μ α t *
        (if t < τMix then 222 * α * L ^ 2 * σ ^ 2 else 0) ≤
      444 * α * (τBar : ℝ) * L ^ 2 * σ ^ 2 := by
    have heq : ∑ t ∈ Finset.range (T + 1), weightSeq μ α t *
          (if t < τMix then 222 * α * L ^ 2 * σ ^ 2 else 0) =
        (∑ t ∈ (Finset.range (T + 1)).filter (· < τMix), weightSeq μ α t) *
          (222 * α * L ^ 2 * σ ^ 2) := by
      rw [Finset.sum_mul, Finset.sum_filter]
      exact Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
    have hsub_sum : ∑ t ∈ (Finset.range (T + 1)).filter (· < τMix), weightSeq μ α t ≤
        2 * (τMix : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => Finset.mem_range.mpr
        (Finset.mem_filter.mp ht).2) fun t _ _ => (hw_pos t).le).trans
        (sum_range_weightSeq_le_two_mul hμ_pos hα.le hτBar_ge1 hαμ
          (le_trans (le_max_right τ τMix) (by omega)))
    calc ∑ t ∈ Finset.range (T + 1), weightSeq μ α t *
          (if t < τMix then 222 * α * L ^ 2 * σ ^ 2 else 0)
        ≤ (2 * (τMix : ℝ)) * (222 * α * L ^ 2 * σ ^ 2) := by
          rw [heq]; exact mul_le_mul_of_nonneg_right hsub_sum (by positivity)
      _ ≤ (2 * (τBar : ℝ)) * (222 * α * L ^ 2 * σ ^ 2) := by gcongr; exact le_max_right _ _
      _ = 444 * α * (τBar : ℝ) * L ^ 2 * σ ^ 2 := by ring
  have hstep_α : 120 * α ^ 2 * (τBar : ℝ) * L ^ 2 ≤ 0.5 * α * μ := by
    calc 120 * α ^ 2 * (τBar : ℝ) * L ^ 2 = 120 * α * (α * ((τBar : ℝ) * L ^ 2)) := by ring
      _ ≤ 120 * α * (μ / 240) := by
          gcongr
          have := mul_le_mul_of_nonneg_right hstep' (by positivity : 0 ≤ (τBar : ℝ) * L ^ 2)
          rwa [show μ / (240 * L ^ 2 * (τBar : ℝ)) * ((τBar : ℝ) * L ^ 2) = μ / 240 by
            field_simp] at this
      _ = 0.5 * α * μ := by ring
  have hRt_sum_nn : 0 ≤ ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t :=
    Finset.sum_nonneg fun t _ => mul_nonneg (hw_pos t).le (hRt_nn t)
  have hcoef : (1 - α * μ + 120 * α ^ 2 * (τBar : ℝ) * L ^ 2) *
        ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t ≤
      (1 - 0.5 * α * μ) * ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t :=
    mul_le_mul_of_nonneg_right (by linarith only [hstep_α]) hRt_sum_nn
  have htele : (1 - 0.5 * α * μ) * ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t -
        ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t (t + 1) =
      Rt_t 0 - weightSeq μ α T * Rt_t (T + 1) := by
    rw [← sum_weightSeq_telescope hhalf_lt.ne Rt_t T, Finset.sum_sub_distrib, Finset.mul_sum]
    exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun t _ => by ring) rfl
  have hcomb_sum : (α * μ / 2) * ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * R_t t ≤
      r0 + 444 * α * (τBar : ℝ) * L ^ 2 * σ ^ 2 +
        90 * W * α ^ 2 * (τBar : ℝ) * L ^ 2 * σ ^ 2 := by
    have hRt_last : 0 ≤ weightSeq μ α T * Rt_t (T + 1) :=
      mul_nonneg (hw_pos T).le (hRt_nn (T + 1))
    have h_rt_sum :
        (1 - α * μ + 38 * α ^ 2 * (τBar : ℝ) * L ^ 2) *
            ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t +
          α ^ 2 * (τBar : ℝ) * L ^ 2 *
            ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t +
          81 * α ^ 2 * (τBar : ℝ) * L ^ 2 *
            ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t =
        (1 - α * μ + 120 * α ^ 2 * (τBar : ℝ) * L ^ 2) *
          ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t := by ring
    have h_w_err :
        86 * W * α ^ 2 * (τBar : ℝ) * L ^ 2 * σ ^ 2 +
          W * α ^ 2 * (τBar : ℝ) * L ^ 2 * σ ^ 2 +
          W * α ^ 2 * (τBar : ℝ) * L ^ 2 * σ ^ 2 ≤
        90 * W * α ^ 2 * (τBar : ℝ) * L ^ 2 * σ ^ 2 := by
      have hw0 : 0 ≤ W * α ^ 2 * (τBar : ℝ) * L ^ 2 * σ ^ 2 := by positivity
      linarith only [hw0]
    have hsum_w2 : ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t (t + 1) ≤
        (1 - α * μ + 120 * α ^ 2 * (τBar : ℝ) * L ^ 2) *
            ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t -
          (α * μ / 2) * ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * R_t t +
          444 * α * (τBar : ℝ) * L ^ 2 * σ ^ 2 +
          90 * W * α ^ 2 * (τBar : ℝ) * L ^ 2 * σ ^ 2 := by
      linarith only [hsum_w, hp1_scaled, hp2_scaled, hinit_sum, h_rt_sum, h_w_err]
    linarith only [hsum_w2, hcoef, htele, hRt0, hRt_last]
  have hdivW := mul_le_mul_of_nonneg_left hcomb_sum (inv_nonneg.mpr hW_pos.le)
  have hW_inv_exp : W⁻¹ ≤ Real.exp (-0.5 * α * μ * (T : ℝ)) := by
    have hwT_le : weightSeq μ α T ≤ W :=
      Finset.single_le_sum (fun t _ => (hw_pos t).le) (Finset.mem_range.mpr (Nat.lt_succ_self T))
    calc W⁻¹ ≤ (weightSeq μ α T)⁻¹ := inv_anti₀ (hw_pos T) hwT_le
      _ = (1 - 0.5 * α * μ) ^ (T + 1) := by rw [weightSeq_def, inv_pow, inv_inv]
      _ ≤ (1 - 0.5 * α * μ) ^ T := by
          rw [pow_succ]
          exact mul_le_of_le_one_right (pow_nonneg (by linarith only [hhalf_lt]) T)
            (by linarith only [mul_pos hα hμ_pos])
      _ ≤ Real.exp (-0.5 * α * μ * (T : ℝ)) := by
          simpa [sub_eq_add_neg, neg_mul] using
            one_add_pow_le_exp (x := -(0.5 * α * μ)) (by linarith only [hhalf_lt]) T
  have hLHS_eq : W⁻¹ * ((α * μ / 2) * ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * R_t t) =
      (α * μ / 2) * ∑ t ∈ Finset.range (T + 1), (weightSeq μ α t / W) * R_t t := by
    rw [← mul_assoc, mul_comm W⁻¹ (α * μ / 2), mul_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by
      rw [← mul_assoc, div_eq_mul_inv, mul_comm W⁻¹ (weightSeq μ α t)]
  have hRHS_eq : W⁻¹ * (r0 + 444 * α * (τBar : ℝ) * L ^ 2 * σ ^ 2 +
        90 * W * α ^ 2 * (τBar : ℝ) * L ^ 2 * σ ^ 2) =
      W⁻¹ * (r0 + 444 * α * (τBar : ℝ) * L ^ 2 * σ ^ 2) +
        90 * α ^ 2 * (τBar : ℝ) * L ^ 2 * σ ^ 2 := by
    calc W⁻¹ * (r0 + 444 * α * (τBar : ℝ) * L ^ 2 * σ ^ 2 +
          90 * W * α ^ 2 * (τBar : ℝ) * L ^ 2 * σ ^ 2)
        = W⁻¹ * (r0 + 444 * α * (τBar : ℝ) * L ^ 2 * σ ^ 2) +
            (W⁻¹ * W) * (90 * α ^ 2 * (τBar : ℝ) * L ^ 2 * σ ^ 2) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hW_pos.ne', one_mul]
  have hdiv_final : (α * μ / 2) * ∑ t ∈ Finset.range (T + 1), (weightSeq μ α t / W) * R_t t ≤
      (α * μ / 2) * (Real.exp (-0.5 * α * μ * (T : ℝ)) *
          (2 * r0 / (α * μ) + 888 * (τBar : ℝ) * L ^ 2 * σ ^ 2 / μ) +
        180 * α * (τBar : ℝ) * L ^ 2 * σ ^ 2 / μ) := by
    have h1 : W⁻¹ * (r0 + 444 * α * (τBar : ℝ) * L ^ 2 * σ ^ 2) ≤
        Real.exp (-0.5 * α * μ * (T : ℝ)) * (r0 + 444 * α * (τBar : ℝ) * L ^ 2 * σ ^ 2) :=
      mul_le_mul_of_nonneg_right hW_inv_exp (by positivity)
    have h2 : Real.exp (-0.5 * α * μ * (T : ℝ)) * (r0 + 444 * α * (τBar : ℝ) * L ^ 2 * σ ^ 2) +
        90 * α ^ 2 * (τBar : ℝ) * L ^ 2 * σ ^ 2 =
        (α * μ / 2) * (Real.exp (-0.5 * α * μ * (T : ℝ)) *
            (2 * r0 / (α * μ) + 888 * (τBar : ℝ) * L ^ 2 * σ ^ 2 / μ) +
          180 * α * (τBar : ℝ) * L ^ 2 * σ ^ 2 / μ) := by
      have hα0 := hα.ne'; have hμ0 := hμ_pos.ne'
      have hc1 : (α * μ / 2) * (2 * r0 / (α * μ)) = r0 := by field_simp
      have hc2 : (α * μ / 2) * (888 * (τBar : ℝ) * L ^ 2 * σ ^ 2 / μ) =
          444 * α * (τBar : ℝ) * L ^ 2 * σ ^ 2 := by field_simp; ring
      have hc3 : (α * μ / 2) * (180 * α * (τBar : ℝ) * L ^ 2 * σ ^ 2 / μ) =
          90 * α ^ 2 * (τBar : ℝ) * L ^ 2 * σ ^ 2 := by field_simp; ring
      calc Real.exp (-0.5 * α * μ * (T : ℝ)) * (r0 + 444 * α * (τBar : ℝ) * L ^ 2 * σ ^ 2) +
            90 * α ^ 2 * (τBar : ℝ) * L ^ 2 * σ ^ 2
          = Real.exp (-0.5 * α * μ * (T : ℝ)) * ((α * μ / 2) * (2 * r0 / (α * μ)) +
              (α * μ / 2) * (888 * (τBar : ℝ) * L ^ 2 * σ ^ 2 / μ)) +
            (α * μ / 2) * (180 * α * (τBar : ℝ) * L ^ 2 * σ ^ 2 / μ) := by rw [hc1, hc2, hc3]
        _ = (α * μ / 2) * (Real.exp (-0.5 * α * μ * (T : ℝ)) *
              (2 * r0 / (α * μ) + 888 * (τBar : ℝ) * L ^ 2 * σ ^ 2 / μ) +
            180 * α * (τBar : ℝ) * L ^ 2 * σ ^ 2 / μ) := by ring
    rw [hLHS_eq, hRHS_eq] at hdivW
    linarith only [hdivW, h1, h2]
  exact le_of_mul_le_mul_left hdiv_final (by positivity)

section Rate

variable {E Ω O : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} [MeasurableSpace O]

/-- Weighted MSE convergence rate (`thm1`, `eq:thm1main`) for constant-delay SA with explicit
step-size constant `C₁ = 240`, `τ̄ = max τ τMix`, and exponential weights `w_t / W_T`. -/
theorem constDelay_weighted_rate {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} {κ : Kernel O O} [IsMarkovKernel κ]
    (hMC : IsMarkovChain ℱ o κ P) {g : E → O → E} {L σ μ α : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    {π : Measure O} [IsProbabilityMeasure π] {τMix : ℕ} (hMix : IsMixingTime g κ π α τMix)
    {θ₀ θStar : E} (hroot : IsSARoot g π θStar) (hmono : IsStronglyMonotone g π θStar μ)
    (hL : 1 ≤ L) (hσ : 1 ≤ σ) (hθ₀ : ‖θ₀‖ ≤ σ) (hstar : ‖θStar‖ ≤ σ)
    (hα : 0 < α) (hτMix : 1 ≤ τMix) (τ : ℕ)
    (hstep : α ≤ μ / (240 * L ^ 2 * (max τ τMix : ℝ))) (T : ℕ) :
    let τBar := max τ τMix
    let W := weightSum μ α T
    ∑ t ∈ Finset.range (T + 1), (weightSeq μ α t / W) *
        ∫ ω, ‖constDelaySeq α g θ₀ τ (fun k => o k ω) t - θStar‖ ^ 2 ∂P ≤
      Real.exp (-0.5 * α * μ * (T : ℝ)) *
          (2 * ‖θ₀ - θStar‖ ^ 2 / (α * μ) + 888 * (τBar : ℝ) * L ^ 2 * σ ^ 2 / μ) +
        180 * α * (τBar : ℝ) * L ^ 2 * σ ^ 2 / μ := by
  intro τBar W
  have hμ_pos : 0 < μ := hmono.1
  have hτBar_ge1 : 1 ≤ τBar := hτMix.trans (le_max_right τ τMix)
  have hτBar_pos : (0 : ℝ) < τBar := Nat.cast_pos.mpr hτBar_ge1
  have h1τBar : (1 : ℝ) ≤ τBar := Nat.one_le_cast.mpr hτBar_ge1
  have h1τMix : (1 : ℝ) ≤ τMix := Nat.one_le_cast.mpr hτMix
  have hτle : τ ≤ τBar := le_max_left τ τMix
  have hτMix_le : τMix ≤ τBar := le_max_right τ τMix
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hzero : ∀ t ω, ‖constDelaySeq α g θ₀ τ (fun k => o k ω) t - θStar‖ ^ 2 = 0 := fun t ω =>
      by rw [Subsingleton.elim (constDelaySeq α g θ₀ τ (fun k => o k ω) t) θStar, sub_self,
        norm_zero, zero_pow two_ne_zero]
    simp_rw [hzero, integral_zero, mul_zero, Finset.sum_const_zero]; positivity
  · have hμL : μ ≤ L := mu_le_L hmono hg hg_meas
    have hτBar_cast : (τBar : ℝ) = max (τ : ℝ) (τMix : ℝ) := Nat.cast_max τ τMix
    have hstep' : α ≤ μ / (240 * L ^ 2 * (τBar : ℝ)) := by rwa [hτBar_cast]
    have hαμ : α * μ ≤ 1 / (2 * (τBar : ℝ)) := by
      have hL0 := hg.1.ne'; have hT0 := hτBar_pos.ne'
      calc α * μ ≤ (μ / (240 * L ^ 2 * (τBar : ℝ))) * μ :=
            mul_le_mul_of_nonneg_right hstep' hμ_pos.le
        _ = (μ / L) ^ 2 / (240 * (τBar : ℝ)) := by field_simp
        _ ≤ 1 ^ 2 / (240 * (τBar : ℝ)) := by gcongr; exact (div_le_one hg.1).mpr hμL
        _ ≤ 1 / (2 * (τBar : ℝ)) :=
            div_le_div₀ (by positivity) (by simp) (by positivity) (by linarith only [hτBar_pos])
    have hstep_mix : α ≤ 1 / (36 * L * (τMix : ℝ)) := by
      have hL0 := hg.1.ne'; have hT0 := hτBar_pos.ne'; have hM0 : (τMix : ℝ) ≠ 0 := by positivity
      have h1 : α ≤ 1 / (240 * L * (τBar : ℝ)) := by
        calc α ≤ μ / (240 * L ^ 2 * (τBar : ℝ)) := hstep'
          _ ≤ L / (240 * L ^ 2 * (τBar : ℝ)) := by gcongr
          _ = 1 / (240 * L * (τBar : ℝ)) := by field_simp
      refine h1.trans (one_div_le_one_div_of_le (by positivity) ?_)
      have hle : (τMix : ℝ) ≤ (τBar : ℝ) := Nat.cast_le.mpr hτMix_le
      nlinarith [hg.1]
    have hstep_gap : α * (τ : ℝ) * L ≤ 1 / 4 := by
      have hL0 := hg.1.ne'; have hT0 := hτBar_pos.ne'
      have hαLτ : α * (τBar : ℝ) * L ≤ 1 / 240 := by
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hstep' hτBar_pos.le)
          hg.1.le
        have h2 : μ / (240 * L ^ 2 * (τBar : ℝ)) * (τBar : ℝ) * L = μ / (240 * L) := by field_simp
        rw [h2] at h1
        exact h1.trans (by rw [div_le_iff₀ (by positivity : 0 < 240 * L)]; linarith only [hμL])
      have hle : (τ : ℝ) ≤ (τBar : ℝ) := Nat.cast_le.mpr hτle
      nlinarith [mul_nonneg hα.le hg.1.le]
    have hhalf_lt : 0.5 * α * μ < 1 := by
      have : 1 / (2 * (τBar : ℝ)) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith only [h1τBar])
      linarith only [hαμ, this]
    have hw_pos : ∀ t, 0 < weightSeq μ α t := fun t => weightSeq_pos hhalf_lt t
    let R_t : ℕ → ℝ := fun t => ∫ ω, ‖constDelaySeq α g θ₀ τ (fun k => o k ω) t - θStar‖ ^ 2 ∂P
    let Rt_t : ℕ → ℝ := fun t => ∫ ω, ‖virtualIterate α g θ₀ τ (fun k => o k ω) t - θStar‖ ^ 2 ∂P
    let E_t : ℕ → ℝ := fun t => ∫ ω, ‖constDelayGap α g θ₀ τ (fun k => o k ω) t‖ ^ 2 ∂P
    let Th_t : ℕ → ℝ := fun t => ∫ ω, ‖virtualIterate α g θ₀ τ (fun k => o k ω) t‖ ^ 2 ∂P
    have hR_le_Rt : ∀ t, R_t t ≤ 2 * Rt_t t + 2 * E_t t := fun t => by
      have hr := integrable_constDelaySeq_dist_sq (P := P) hMC.adapted hg hg_meas α θ₀ θStar τ t
      have hrt := integrable_virtualIterate_dist_sq (P := P) hMC.adapted hg hg_meas α θ₀ θStar τ t
      have he := integrable_constDelayGap_norm_sq (P := P) hMC.adapted hg hg_meas α θ₀ τ t
      refine (integral_mono hr ((hrt.const_mul 2).add (he.const_mul 2)) fun ω => by
        simp only [Pi.add_apply]
        have hs : constDelaySeq α g θ₀ τ (fun k => o k ω) t - θStar =
            (virtualIterate α g θ₀ τ (fun k => o k ω) t - θStar) -
              constDelayGap α g θ₀ τ (fun k => o k ω) t := by
          rw [constDelayGap_def]; abel
        rw [hs]
        have htri := norm_sub_le (virtualIterate α g θ₀ τ (fun k => o k ω) t - θStar)
          (constDelayGap α g θ₀ τ (fun k => o k ω) t)
        nlinarith [norm_nonneg ((virtualIterate α g θ₀ τ (fun k => o k ω) t - θStar) -
          constDelayGap α g θ₀ τ (fun k => o k ω) t),
          sq_nonneg (‖virtualIterate α g θ₀ τ (fun k => o k ω) t - θStar‖ -
            ‖constDelayGap α g θ₀ τ (fun k => o k ω) t‖)]).trans_eq ?_
      rw [integral_add' (hrt.const_mul 2) (he.const_mul 2), integral_const_mul, integral_const_mul]
    have hp1_path : ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * E_t t ≤
        4 * W * α ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 * σ ^ 2 +
          16 * α ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 *
            ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Th_t t := by
      have he := fun t =>
        (integrable_constDelayGap_norm_sq (P := P) hMC.adapted hg hg_meas α θ₀ τ t).const_mul
          (weightSeq μ α t)
      have hth := fun t =>
        (integrable_virtualIterate_norm_sq (P := P) hMC.adapted hg hg_meas α θ₀ τ t).const_mul
          (weightSeq μ α t)
      have hL_int : Integrable (fun ω => ∑ t ∈ Finset.range (T + 1),
          weightSeq μ α t * ‖constDelayGap α g θ₀ τ (fun k => o k ω) t‖ ^ 2) P :=
        integrable_finsetSum _ fun t _ => he t
      have hR_sum_int : Integrable (fun ω => ∑ t ∈ Finset.range (T + 1),
          weightSeq μ α t * ‖virtualIterate α g θ₀ τ (fun k => o k ω) t‖ ^ 2) P :=
        integrable_finsetSum _ fun t _ => hth t
      have hR_int : Integrable (fun ω => 4 * W * α ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 * σ ^ 2 +
          16 * α ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 * ∑ t ∈ Finset.range (T + 1),
            weightSeq μ α t * ‖virtualIterate α g θ₀ τ (fun k => o k ω) t‖ ^ 2) P :=
        (integrable_const _).add (hR_sum_int.const_mul _)
      have hm := integral_mono hL_int hR_int fun ω =>
        weighted_constDelayGap_norm_sq_sum_le hg hμ_pos hα.le hτBar_ge1 (by omega) hαμ hstep_gap
          θ₀ (fun k => o k ω) T
      rw [integral_finsetSum _ fun t _ => he t,
        integral_add (integrable_const _) (hR_sum_int.const_mul _),
        integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
        integral_const_mul, integral_finsetSum _ fun t _ => hth t] at hm
      simpa only [E_t, Th_t, integral_const_mul] using hm
    have hTh_le_Rt : ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Th_t t ≤
        2 * ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t + 2 * W * σ ^ 2 := by
      calc ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Th_t t
          ≤ ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * (2 * Rt_t t + 2 * σ ^ 2) :=
            Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (by
              have hv := integrable_virtualIterate_norm_sq (P := P) hMC.adapted hg hg_meas α θ₀ τ t
              have hr := integrable_virtualIterate_dist_sq (P := P) hMC.adapted hg hg_meas α θ₀
                θStar τ t
              refine (integral_mono hv ((hr.const_mul 2).add (integrable_const (2 * σ ^ 2)))
                fun ω => by
                simp only [Pi.add_apply]
                have h2 := norm_sq_le_two_sub_sq_add (θ := virtualIterate α g θ₀ τ
                  (fun k => o k ω) t) (θStar := θStar)
                have hθs2 : ‖θStar‖ ^ 2 ≤ σ ^ 2 := by nlinarith [norm_nonneg θStar]
                nlinarith).trans_eq (by
                  rw [integral_add' (hr.const_mul 2) (integrable_const _), integral_const_mul,
                    integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
                    one_mul])) (hw_pos t).le
        _ = 2 * ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t + 2 * W * σ ^ 2 := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            rw [show ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * (2 * Rt_t t) =
                2 * ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * Rt_t t by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring,
              show ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * (2 * σ ^ 2) = 2 * W * σ ^ 2 by
                rw [← Finset.sum_mul, ← weightSum_def]; ring]
    have hRt0 : Rt_t 0 = ‖θ₀ - θStar‖ ^ 2 := by
      simp only [Rt_t, virtualIterate_zero, integral_const, smul_eq_mul, Measure.real_def,
        measure_univ, ENNReal.toReal_one, one_mul]
    have hstep_v : ∀ t, Rt_t (t + 1) ≤
        (1 - 2 * α * μ + 38 * α ^ 2 * (τBar : ℝ) * L ^ 2) * Rt_t t +
          86 * α ^ 2 * (τBar : ℝ) * L ^ 2 * σ ^ 2 +
          4 * α ^ 2 * L ^ 2 * E_t t +
          20 * α ^ 2 * L ^ 2 * ∑ l ∈ Finset.Ico (t - τBar) t, (E_t l + 2 * Rt_t l) +
          (if t < τMix then 222 * α * L ^ 2 * σ ^ 2 else 0) := fun t =>
      constDelay_virtual_step_le hMC hg hg_meas hMix hroot hmono hL hσ hθ₀ hstar hα.le hτMix
        hstep_mix τ t
    exact constDelay_weighted_rate_algebra hμ_pos hg.1 hμL hg.2.1.le hα hτMix hstep
      (fun t => integral_nonneg fun _ => sq_nonneg _)
      (fun t => integral_nonneg fun _ => sq_nonneg _)
      (fun t => integral_nonneg fun _ => sq_nonneg _)
      hR_le_Rt hRt0 (sq_nonneg _) hp1_path hTh_le_Rt hstep_v

/-- Canonical discrete output probability distribution on `Fin (T + 1)` with weights `w_t / W_T`
(`thm1`). -/
noncomputable def constDelayOutPMF (μ α : ℝ) (T : ℕ) (h : 0.5 * α * μ < 1) :
    PMF (Fin (T + 1)) :=
  PMF.ofFintype (fun t : Fin (T + 1) =>
      ENNReal.ofReal (weightSeq μ α t / weightSum μ α T)) (by
    have hW := weightSum_pos h T
    have hnn : ∀ t : Fin (T + 1), 0 ≤ weightSeq μ α t / weightSum μ α T := fun t =>
      div_nonneg (weightSeq_pos h t).le hW.le
    rw [← ENNReal.ofReal_sum_of_nonneg
      (f := fun t : Fin (T + 1) => weightSeq μ α t / weightSum μ α T) fun t _ => hnn t,
      Fin.sum_univ_eq_sum_range (fun t => weightSeq μ α t / weightSum μ α T) (T + 1),
      ← Finset.sum_div, ← weightSum_def, div_self hW.ne', ENNReal.ofReal_one])

omit [CompleteSpace E] in
/-- Under `Nontrivial E` and the Theorem 1 step-size condition, `0.5 * α * μ < 1`. -/
theorem constDelay_half_step_lt_one [Nontrivial E] {g : E → O → E} {L σ μ α : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    {π : Measure O} [IsProbabilityMeasure π] {θStar : E}
    (hmono : IsStronglyMonotone g π θStar μ) {τ τMix : ℕ} (hτMix : 1 ≤ τMix)
    (hstep : α ≤ μ / (240 * L ^ 2 * (max τ τMix : ℝ))) :
    0.5 * α * μ < 1 := by
  have hμL : μ ≤ L := mu_le_L hmono hg hg_meas
  rw [← Nat.cast_max] at hstep
  have h1τ : (1 : ℝ) ≤ ((max τ τMix : ℕ) : ℝ) :=
    Nat.one_le_cast.mpr (hτMix.trans (le_max_right τ τMix))
  have hL0 := hg.1.ne'; have hT0 : ((max τ τMix : ℕ) : ℝ) ≠ 0 := by positivity
  have hαμ : α * μ ≤ 1 / 240 := by
    calc α * μ ≤ (μ / (240 * L ^ 2 * ((max τ τMix : ℕ) : ℝ))) * μ :=
          mul_le_mul_of_nonneg_right hstep hmono.1.le
      _ = (μ / L) ^ 2 / (240 * ((max τ τMix : ℕ) : ℝ)) := by field_simp
      _ ≤ 1 ^ 2 / (240 * 1) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) (by linarith only [h1τ])
          rw [one_pow]
          exact pow_le_one₀ (div_nonneg hmono.1.le hg.1.le) ((div_le_one hg.1).mpr hμL)
      _ = 1 / 240 := by norm_num
  linarith

/-- Randomized iterate `θ_out` MSE bound (`thm1`, `eq:thm1main`): selecting `θ_out = θ_t` with
probability `w_t / W_T` satisfies the exponential finite-time MSE bound on `Nontrivial E`. -/
theorem constDelay_randomOut_rate [Nontrivial E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} {κ : Kernel O O} [IsMarkovKernel κ]
    (hMC : IsMarkovChain ℱ o κ P) {g : E → O → E} {L σ μ α : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    {π : Measure O} [IsProbabilityMeasure π] {τMix : ℕ} (hMix : IsMixingTime g κ π α τMix)
    {θ₀ θStar : E} (hroot : IsSARoot g π θStar) (hmono : IsStronglyMonotone g π θStar μ)
    (hL : 1 ≤ L) (hσ : 1 ≤ σ) (hθ₀ : ‖θ₀‖ ≤ σ) (hstar : ‖θStar‖ ≤ σ)
    (hα : 0 < α) (hτMix : 1 ≤ τMix) (τ : ℕ)
    (hstep : α ≤ μ / (240 * L ^ 2 * (max τ τMix : ℝ))) (T : ℕ) :
    let τBar := max τ τMix
    let ν := (constDelayOutPMF μ α T
      (constDelay_half_step_lt_one hg hg_meas hmono hτMix hstep)).toMeasure
    ∫ z : Ω × Fin (T + 1),
        ‖constDelaySeq α g θ₀ τ (fun k => o k z.1) z.2 - θStar‖ ^ 2 ∂(P.prod ν) ≤
      Real.exp (-0.5 * α * μ * (T : ℝ)) *
          (2 * ‖θ₀ - θStar‖ ^ 2 / (α * μ) + 888 * (τBar : ℝ) * L ^ 2 * σ ^ 2 / μ) +
        180 * α * (τBar : ℝ) * L ^ 2 * σ ^ 2 / μ := by
  intro τBar ν
  have hhalf := constDelay_half_step_lt_one hg hg_meas hmono hτMix hstep
  have hν_prob : IsProbabilityMeasure ν := PMF.toMeasure.isProbabilityMeasure _
  let f : ℕ → Ω → ℝ := fun t ω =>
    ‖constDelaySeq α g θ₀ τ (fun k => o k ω) t - θStar‖ ^ 2
  have hf_int : ∀ t, Integrable (f t) P := fun t =>
    integrable_constDelaySeq_dist_sq (P := P) hMC.adapted hg hg_meas α θ₀ θStar τ t
  have hfst : MeasurePreserving Prod.fst (P.prod ν) P := measurePreserving_fst
  have hind_int : ∀ k : Fin (T + 1),
      Integrable ((Prod.snd ⁻¹' ({k} : Set (Fin (T + 1)))).indicator
        (fun z : Ω × Fin (T + 1) => f k z.1)) (P.prod ν) := fun k =>
    (hfst.integrable_comp_of_integrable (hf_int k)).indicator
      ((measurableSet_singleton k).preimage measurable_snd)
  have hF_eq : (fun z : Ω × Fin (T + 1) => f z.2 z.1) =
      fun z => ∑ k : Fin (T + 1),
        (Prod.snd ⁻¹' ({k} : Set (Fin (T + 1)))).indicator
          (fun z : Ω × Fin (T + 1) => f k z.1) z := by
    ext z
    rw [Finset.sum_eq_single z.2]
    · simp
    · intro k _ hk
      simp [Set.mem_preimage, hk.symm]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  have hF_int : Integrable (fun z : Ω × Fin (T + 1) => f z.2 z.1) (P.prod ν) := by
    rw [hF_eq]
    exact integrable_finsetSum Finset.univ fun k _ => hind_int k
  have hprod : ∫ z : Ω × Fin (T + 1), f z.2 z.1 ∂(P.prod ν) =
      ∑ t ∈ Finset.range (T + 1), (weightSeq μ α t / weightSum μ α T) * ∫ ω, f t ω ∂P := by
    rw [integral_prod_symm _ hF_int, integral_fintype Integrable.of_finite]
    have hpt : ∀ k : Fin (T + 1),
        (ν.real {k}) • (∫ ω, f k ω ∂P) =
          (weightSeq μ α k / weightSum μ α T) * ∫ ω, f k ω ∂P := fun k => by
      have hnn : 0 ≤ weightSeq μ α k / weightSum μ α T :=
        div_nonneg (weightSeq_pos hhalf k).le (weightSum_pos hhalf T).le
      rw [smul_eq_mul, Measure.real_def]
      congr 1
      dsimp only [ν]
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k),
        constDelayOutPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal hnn]
    simp_rw [hpt]
    exact Fin.sum_univ_eq_sum_range
      (fun t => (weightSeq μ α t / weightSum μ α T) * ∫ ω, f t ω ∂P) (T + 1)
  calc ∫ z : Ω × Fin (T + 1), f z.2 z.1 ∂(P.prod ν)
      = ∑ t ∈ Finset.range (T + 1),
          (weightSeq μ α t / weightSum μ α T) * ∫ ω, f t ω ∂P := hprod
    _ ≤ _ := constDelay_weighted_rate hMC hg hg_meas hMix hroot hmono hL hσ hθ₀ hstar
        hα hτMix τ hstep T

/-- Corollary at the maximal constant step size `α = μ / (240 * L² * τ̄)` (`eqn:Constbnd`) in
weighted-expectation form. -/
theorem constDelay_rate_at_stepsize {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} {κ : Kernel O O} [IsMarkovKernel κ]
    (hMC : IsMarkovChain ℱ o κ P) {g : E → O → E} {L σ μ : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    {π : Measure O} [IsProbabilityMeasure π] {τMix : ℕ} (τ : ℕ)
    (hMix : IsMixingTime g κ π (μ / (240 * L ^ 2 * (max τ τMix : ℝ))) τMix)
    {θ₀ θStar : E} (hroot : IsSARoot g π θStar) (hmono : IsStronglyMonotone g π θStar μ)
    (hL : 1 ≤ L) (hσ : 1 ≤ σ) (hθ₀ : ‖θ₀‖ ≤ σ) (hstar : ‖θStar‖ ≤ σ)
    (hτMix : 1 ≤ τMix) (T : ℕ) :
    let τBar := max τ τMix
    let α := μ / (240 * L ^ 2 * (τBar : ℝ))
    let W := weightSum μ α T
    ∑ t ∈ Finset.range (T + 1), (weightSeq μ α t / W) *
        ∫ ω, ‖constDelaySeq α g θ₀ τ (fun k => o k ω) t - θStar‖ ^ 2 ∂P ≤
      Real.exp (-0.5 * μ ^ 2 * (T : ℝ) / (240 * L ^ 2 * (τBar : ℝ))) *
          (480 * (τBar : ℝ) * L ^ 2 * ‖θ₀ - θStar‖ ^ 2 / μ ^ 2 +
            888 * (τBar : ℝ) * L ^ 2 * σ ^ 2 / μ) +
        (3 / 4) * σ ^ 2 := by
  intro τBar α W
  have h1τ : (1 : ℝ) ≤ τBar := Nat.one_le_cast.mpr (hτMix.trans (le_max_right τ τMix))
  have hμ0 : μ ≠ 0 := hmono.1.ne'; have hL0 : L ≠ 0 := hg.1.ne'
  have hT0 : (τBar : ℝ) ≠ 0 := by linarith
  have hα : 0 < α := by dsimp [α]; positivity [hmono.1, hg.1]
  have hcast : max (τ : ℝ) (τMix : ℝ) = (τBar : ℝ) := (Nat.cast_max τ τMix).symm
  have hMix' : IsMixingTime g κ π α τMix := by dsimp [α]; rwa [← hcast]
  have hstep : α ≤ μ / (240 * L ^ 2 * max (τ : ℝ) (τMix : ℝ)) := by
    dsimp [α]; rw [hcast]
  have hr := constDelay_weighted_rate hMC hg hg_meas hMix' hroot hmono hL hσ hθ₀ hstar
    hα hτMix τ hstep T
  have hexp : -0.5 * α * μ * (T : ℝ) = -0.5 * μ ^ 2 * (T : ℝ) / (240 * L ^ 2 * (τBar : ℝ)) := by
    dsimp [α]; ring
  have hfirst : 2 * ‖θ₀ - θStar‖ ^ 2 / (α * μ) =
      480 * (τBar : ℝ) * L ^ 2 * ‖θ₀ - θStar‖ ^ 2 / μ ^ 2 := by
    dsimp [α]; field_simp; ring
  have hlast : 180 * α * (τBar : ℝ) * L ^ 2 * σ ^ 2 / μ = (3 / 4) * σ ^ 2 := by
    dsimp [α]; field_simp; ring
  dsimp only at hr
  dsimp only [τBar, W] at hr hexp hfirst hlast ⊢
  rw [hexp, hfirst, hlast] at hr
  exact hr

/-- Randomized iterate `θ_out` MSE bound at `α = μ / (240 * L² * τ̄)` (`eqn:Constbnd`) on
`Nontrivial E`. -/
theorem constDelay_randomOut_rate_at_stepsize [Nontrivial E] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} {κ : Kernel O O}
    [IsMarkovKernel κ] (hMC : IsMarkovChain ℱ o κ P) {g : E → O → E} {L σ μ : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    {π : Measure O} [IsProbabilityMeasure π] {τMix : ℕ} (τ : ℕ)
    (hMix : IsMixingTime g κ π (μ / (240 * L ^ 2 * (max τ τMix : ℝ))) τMix)
    {θ₀ θStar : E} (hroot : IsSARoot g π θStar) (hmono : IsStronglyMonotone g π θStar μ)
    (hL : 1 ≤ L) (hσ : 1 ≤ σ) (hθ₀ : ‖θ₀‖ ≤ σ) (hstar : ‖θStar‖ ≤ σ)
    (hτMix : 1 ≤ τMix) (T : ℕ) :
    let τBar := max τ τMix
    let α := μ / (240 * L ^ 2 * (τBar : ℝ))
    let ν := (constDelayOutPMF μ α T
      (constDelay_half_step_lt_one (τ := τ) hg hg_meas hmono hτMix
        (show α ≤ μ / (240 * L ^ 2 * (max τ τMix : ℝ)) from
          le_of_eq (by dsimp [α, τBar]; rw [Nat.cast_max])))).toMeasure
    ∫ z : Ω × Fin (T + 1),
        ‖constDelaySeq α g θ₀ τ (fun k => o k z.1) z.2 - θStar‖ ^ 2 ∂(P.prod ν) ≤
      Real.exp (-0.5 * μ ^ 2 * (T : ℝ) / (240 * L ^ 2 * (τBar : ℝ))) *
          (480 * (τBar : ℝ) * L ^ 2 * ‖θ₀ - θStar‖ ^ 2 / μ ^ 2 +
            888 * (τBar : ℝ) * L ^ 2 * σ ^ 2 / μ) +
        (3 / 4) * σ ^ 2 := by
  intro τBar α ν
  have h1τ : (1 : ℝ) ≤ τBar := Nat.one_le_cast.mpr (hτMix.trans (le_max_right τ τMix))
  have hμ0 : μ ≠ 0 := hmono.1.ne'; have hL0 : L ≠ 0 := hg.1.ne'
  have hT0 : (τBar : ℝ) ≠ 0 := by linarith
  have hα : 0 < α := by dsimp [α]; positivity [hmono.1, hg.1]
  have hcast : max (τ : ℝ) (τMix : ℝ) = (τBar : ℝ) := (Nat.cast_max τ τMix).symm
  have hMix' : IsMixingTime g κ π α τMix := by dsimp [α]; rwa [← hcast]
  have hstep : α ≤ μ / (240 * L ^ 2 * max (τ : ℝ) (τMix : ℝ)) := by
    dsimp [α]; rw [hcast]
  have hr := constDelay_randomOut_rate hMC hg hg_meas hMix' hroot hmono hL hσ hθ₀ hstar
    hα hτMix τ hstep T
  have hexp : -0.5 * α * μ * (T : ℝ) = -0.5 * μ ^ 2 * (T : ℝ) / (240 * L ^ 2 * (τBar : ℝ)) := by
    dsimp [α]; ring
  have hfirst : 2 * ‖θ₀ - θStar‖ ^ 2 / (α * μ) =
      480 * (τBar : ℝ) * L ^ 2 * ‖θ₀ - θStar‖ ^ 2 / μ ^ 2 := by
    dsimp [α]; field_simp; ring
  have hlast : 180 * α * (τBar : ℝ) * L ^ 2 * σ ^ 2 / μ = (3 / 4) * σ ^ 2 := by
    dsimp [α]; field_simp; ring
  dsimp only at hr
  dsimp only [τBar] at hr hexp hfirst hlast ⊢
  rw [hexp, hfirst, hlast] at hr
  exact hr

/-- Unnormalized weighted MSE rate (`thm1`, `eq:thm1main`) without Appendix A side conditions
`1 ≤ L`, `1 ≤ σ`, `‖θ₀‖ ≤ σ`, `‖θStar‖ ≤ σ`, or `1 ≤ τMix`, stated via
`L₀ = max L 1`, `σ₀ = max σ (max 1 (max ‖θ₀‖ ‖θStar‖))`, and `τMix₀ = max τMix 1`. -/
theorem constDelay_weighted_rate_unnormalized {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} {κ : Kernel O O} [IsMarkovKernel κ]
    (hMC : IsMarkovChain ℱ o κ P) {g : E → O → E} {L σ μ α : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    {π : Measure O} [IsProbabilityMeasure π] {τMix : ℕ} (hMix : IsMixingTime g κ π α τMix)
    (θ₀ θStar : E) (hroot : IsSARoot g π θStar) (hmono : IsStronglyMonotone g π θStar μ)
    (hα : 0 < α) (τ : ℕ)
    (hstep : α ≤ μ / (240 * (max L 1) ^ 2 * (max (τ : ℝ) ((max τMix 1 : ℕ) : ℝ)))) (T : ℕ) :
    let L₀ := max L 1
    let σ₀ := max σ (max 1 (max ‖θ₀‖ ‖θStar‖))
    let τBar₀ := max τ (max τMix 1)
    let W := weightSum μ α T
    ∑ t ∈ Finset.range (T + 1), (weightSeq μ α t / W) *
        ∫ ω, ‖constDelaySeq α g θ₀ τ (fun k => o k ω) t - θStar‖ ^ 2 ∂P ≤
      Real.exp (-0.5 * α * μ * (T : ℝ)) *
          (2 * ‖θ₀ - θStar‖ ^ 2 / (α * μ) + 888 * (τBar₀ : ℝ) * L₀ ^ 2 * σ₀ ^ 2 / μ) +
        180 * α * (τBar₀ : ℝ) * L₀ ^ 2 * σ₀ ^ 2 / μ :=
  constDelay_weighted_rate hMC (hg.mono (le_max_left L 1) (le_max_left σ _)) hg_meas
    (hMix.mono (le_max_left τMix 1)) hroot hmono (le_max_right L 1)
    ((le_max_left 1 _).trans (le_max_right σ _))
    ((le_max_left _ _).trans ((le_max_right 1 _).trans (le_max_right σ _)))
    ((le_max_right _ _).trans ((le_max_right 1 _).trans (le_max_right σ _)))
    hα (le_max_right τMix 1) τ hstep T

/-- Unnormalized randomized iterate `θ_out` MSE bound (`thm1`, `eq:thm1main`) on `Nontrivial E`. -/
theorem constDelay_randomOut_rate_unnormalized [Nontrivial E] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} {κ : Kernel O O}
    [IsMarkovKernel κ] (hMC : IsMarkovChain ℱ o κ P) {g : E → O → E} {L σ μ α : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    {π : Measure O} [IsProbabilityMeasure π] {τMix : ℕ} (hMix : IsMixingTime g κ π α τMix)
    (θ₀ θStar : E) (hroot : IsSARoot g π θStar) (hmono : IsStronglyMonotone g π θStar μ)
    (hα : 0 < α) (τ : ℕ)
    (hstep : α ≤ μ / (240 * (max L 1) ^ 2 * (max (τ : ℝ) ((max τMix 1 : ℕ) : ℝ)))) (T : ℕ) :
    let L₀ := max L 1
    let σ₀ := max σ (max 1 (max ‖θ₀‖ ‖θStar‖))
    let τMix₀ := max τMix 1
    let τBar₀ := max τ τMix₀
    let ν := (constDelayOutPMF μ α T
      (constDelay_half_step_lt_one (τ := τ)
        (hg.mono (le_max_left L 1) (le_max_left σ (max 1 (max ‖θ₀‖ ‖θStar‖)))) hg_meas hmono
        (le_max_right τMix 1) hstep)).toMeasure
    ∫ z : Ω × Fin (T + 1),
        ‖constDelaySeq α g θ₀ τ (fun k => o k z.1) z.2 - θStar‖ ^ 2 ∂(P.prod ν) ≤
      Real.exp (-0.5 * α * μ * (T : ℝ)) *
          (2 * ‖θ₀ - θStar‖ ^ 2 / (α * μ) + 888 * (τBar₀ : ℝ) * L₀ ^ 2 * σ₀ ^ 2 / μ) +
        180 * α * (τBar₀ : ℝ) * L₀ ^ 2 * σ₀ ^ 2 / μ :=
  constDelay_randomOut_rate hMC (hg.mono (le_max_left L 1) (le_max_left σ _)) hg_meas
    (hMix.mono (le_max_left τMix 1)) hroot hmono (le_max_right L 1)
    ((le_max_left 1 _).trans (le_max_right σ _))
    ((le_max_left _ _).trans ((le_max_right 1 _).trans (le_max_right σ _)))
    ((le_max_right _ _).trans ((le_max_right 1 _).trans (le_max_right σ _)))
    hα (le_max_right τMix 1) τ hstep T

/-- Unnormalized randomized iterate `θ_out` MSE bound at `α = μ / (240 L₀² τ̄₀)` (`eqn:Constbnd`)
on `Nontrivial E`. -/
theorem constDelay_randomOut_rate_at_stepsize_unnormalized [Nontrivial E] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} {κ : Kernel O O}
    [IsMarkovKernel κ] (hMC : IsMarkovChain ℱ o κ P) {g : E → O → E} {L σ μ : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    {π : Measure O} [IsProbabilityMeasure π] {τMix : ℕ} (τ : ℕ) (θ₀ θStar : E)
    (hMix : IsMixingTime g κ π
      (μ / (240 * (max L 1) ^ 2 * (max (τ : ℝ) ((max τMix 1 : ℕ) : ℝ)))) τMix)
    (hroot : IsSARoot g π θStar) (hmono : IsStronglyMonotone g π θStar μ) (T : ℕ) :
    let L₀ := max L 1
    let σ₀ := max σ (max 1 (max ‖θ₀‖ ‖θStar‖))
    let τMix₀ := max τMix 1
    let τBar₀ := max τ τMix₀
    let α := μ / (240 * L₀ ^ 2 * (τBar₀ : ℝ))
    let ν := (constDelayOutPMF μ α T
      (constDelay_half_step_lt_one (τ := τ)
        (hg.mono (le_max_left L 1) (le_max_left σ (max 1 (max ‖θ₀‖ ‖θStar‖)))) hg_meas hmono
        (le_max_right τMix 1)
        (show α ≤ μ / (240 * L₀ ^ 2 * (max (τ : ℝ) (τMix₀ : ℝ))) from
          le_of_eq (by dsimp [α, τBar₀]; rw [Nat.cast_max])))).toMeasure
    ∫ z : Ω × Fin (T + 1),
        ‖constDelaySeq α g θ₀ τ (fun k => o k z.1) z.2 - θStar‖ ^ 2 ∂(P.prod ν) ≤
      Real.exp (-0.5 * μ ^ 2 * (T : ℝ) / (240 * L₀ ^ 2 * (τBar₀ : ℝ))) *
          (480 * (τBar₀ : ℝ) * L₀ ^ 2 * ‖θ₀ - θStar‖ ^ 2 / μ ^ 2 +
            888 * (τBar₀ : ℝ) * L₀ ^ 2 * σ₀ ^ 2 / μ) +
        (3 / 4) * σ₀ ^ 2 :=
  constDelay_randomOut_rate_at_stepsize hMC (hg.mono (le_max_left L 1) (le_max_left σ _)) hg_meas
    τ (hMix.mono (le_max_left τMix 1)) hroot hmono (le_max_right L 1)
    ((le_max_left 1 _).trans (le_max_right σ _))
    ((le_max_left _ _).trans ((le_max_right 1 _).trans (le_max_right σ _)))
    ((le_max_right _ _).trans ((le_max_right 1 _).trans (le_max_right σ _)))
    (le_max_right τMix 1) T

end Rate

end Papers.arxiv_2402_11800
