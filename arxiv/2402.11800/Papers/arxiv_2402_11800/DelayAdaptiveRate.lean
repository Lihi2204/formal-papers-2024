module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Adibi, Nicolo Dal Fabbro, Luca
   Schenato, Sanjeev Kulkarni, H. Vincent Poor, George J. Pappas, Hamed Hassani, Aritra Mitra,
   "Stochastic Approximation with Delayed Updates: Finite-Time Rates under Markovian Sampling",
   arXiv:2402.11800 (v3), https://arxiv.org/abs/2402.11800v3. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11800.DelayAdaptiveMixing
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Delay-Adaptive SA: Repaired Theorem 3 Convergence Regimes

Valid finite-time convergence guarantees replacing the unconditioned Markovian claim of Theorem 3
(`thm:picky`) in `arXiv:2402.11800v3` (Section 5 and Appendix B.3):

1. `delayAdaptive_deterministic_rate`: deterministic-operator (`g θ y = ḡ θ`) exponential rate in
   `avgDelay` to `2 L^2 ε^2 / μ^2`.
2. `delayAdaptive_boundedNoise_rate`: worst-case bounded-noise exponential rate in `avgDelay` to
   `2 (L ε + σ₀)^2 / μ^2`.
3. `delayGatedSeq`, `delayGatedCount`, `delayGated_markov_rate`: exogenous delay-gated Markovian
   SA (`τ t ≤ τThresh`) with exponential decay in `delayGatedCount` to `O(α L^2 (τMix + τThresh)
   σ^2 / μ)`.

## Formalization Notes

Under `Definition 1` and `Assumptions 1–4`, the unconditioned Markovian convergence statement in
`thm:picky` admits a sample-selection bias counterexample even for i.i.d. observations and bounded
delays; see `README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Set TauCeti TauCeti.Probability
open scoped BigOperators NNReal ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2402_11800

section RepairedTheorem3

variable {E O : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma delayAdaptive_pathwise_rate [MeasurableSpace O] {g : E → O → E} {L σ μ σ₀ α ε : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    {π : Measure O} [IsProbabilityMeasure π]
    {θStar : E} (hroot : IsSARoot g π θStar) (hmono : IsStronglyMonotone g π θStar μ)
    (hα0 : 0 ≤ α) (hα : α ≤ μ / (2 * L ^ 2)) (hε : 0 ≤ ε) (_hσ₀ : 0 ≤ σ₀)
    (hnoise : ∀ θ y, ‖g θ y - meanOp g π θ‖ ≤ σ₀)
    (θ₀ : E) (τ : ℕ → ℕ) (hτ : ∀ t, τ t ≤ t) (o : ℕ → O) {T : ℕ} (hT : 1 ≤ T) :
    ‖delayAdaptiveSeq α ε g θ₀ τ o T - θStar‖ ^ 2 ≤
      Real.exp (-α * μ * T / (4 * avgDelay τ T + 4)) * ‖θ₀ - θStar‖ ^ 2 +
        2 * (L * ε + σ₀) ^ 2 / μ ^ 2 := by
  have hμ_pos : 0 < μ := hmono.1; have hL_pos : 0 < L := hg.1
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · rw [Subsingleton.elim (delayAdaptiveSeq α ε g θ₀ τ o T) θStar, sub_self, norm_zero,
      zero_pow two_ne_zero]; positivity
  · by_cases hα0' : α = 0
    · subst hα0'
      have hθ_eq : ∀ t, delayAdaptiveSeq 0 ε g θ₀ τ o t = θ₀ := fun t => by
        induction t with
        | zero => simp
        | succ t ih => simp only [delayAdaptiveSeq_succ, zero_smul, add_zero, ih]; split_ifs <;> rfl
      rw [hθ_eq T]
      simp only [neg_zero, zero_mul, zero_div, Real.exp_zero, one_mul]
      have hC0 : 0 ≤ 2 * (L * ε + σ₀) ^ 2 / μ ^ 2 := by positivity
      linarith
    · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα0')
      have hμL : μ ≤ L := mu_le_L hmono hg hg_meas
      have hαμ : α * μ ≤ 1 / 2 := by
        have h1 : α * μ ≤ μ ^ 2 / (2 * L ^ 2) := by
          have := mul_le_mul_of_nonneg_right hα hμ_pos.le; rwa [div_mul_eq_mul_div, ← sq] at this
        have h2 : μ ^ 2 ≤ L ^ 2 := by nlinarith
        exact h1.trans ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith))
      let C : ℝ := 2 * (L * ε + σ₀) ^ 2 / μ ^ 2; let ρ : ℝ := 1 - α * μ
      have hC_nn : 0 ≤ C := by positivity
      have hρ_nn : 0 ≤ ρ := by linarith
      let θ := delayAdaptiveSeq α ε g θ₀ τ o
      have hind : ∀ t : ℕ, ‖θ t - θStar‖ ^ 2 ≤
          ρ ^ (updateCount α ε g θ₀ τ o t) * ‖θ₀ - θStar‖ ^ 2 + C := by
        intro t; induction t with
        | zero => simp [θ, hC_nn]
        | succ t ih =>
            by_cases hgate : updateGate α ε g θ₀ τ o t
            · rw [updateCount_succ_of_gate hgate, pow_succ]
              have hg_cond := (updateGate_iff ..).mp hgate
              have hθ_eq : θ (t + 1) - θStar =
                  (θ t - θStar + α • meanOp g π (θ t)) -
                    α • (meanOp g π (θ t) - g (θ (t - τ t)) (o (t - τ t))) := by
                dsimp only [θ]; rw [delayAdaptiveSeq_succ]
                simp only [hg_cond, ↓reduceIte, smul_sub]; abel
              set v := θ t - θStar + α • meanOp g π (θ t)
              set e := meanOp g π (θ t) - g (θ (t - τ t)) (o (t - τ t))
              have hmono_t : ⟪θ t - θStar, meanOp g π (θ t)⟫_ℝ ≤ -μ * ‖θ t - θStar‖ ^ 2 := by
                have := inner_sub_meanOp_ge hroot hmono (θ t)
                rw [norm_sub_rev θStar (θ t), ← neg_sub (θ t) θStar, inner_neg_left] at this
                linarith
              have hlip_t : ‖meanOp g π (θ t)‖ ≤ L * ‖θ t - θStar‖ := by
                have := norm_meanOp_sub_le hg hg_meas (π := π) (θ t) θStar
                rwa [(isSARoot_iff ..).mp hroot, sub_zero] at this
              have hv_sq : ‖v‖ ^ 2 ≤ (1 - (3 / 2 : ℝ) * α * μ) * ‖θ t - θStar‖ ^ 2 := by
                have hexp : ‖v‖ ^ 2 = ‖θ t - θStar‖ ^ 2 +
                    2 * α * ⟪θ t - θStar, meanOp g π (θ t)⟫_ℝ + α ^ 2 * ‖meanOp g π (θ t)‖ ^ 2 := by
                  simp only [v, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
                    mul_pow, sq_abs]; ring
                have hαL : α ^ 2 * L ^ 2 ≤ (1 / 2 : ℝ) * α * μ := calc
                  α ^ 2 * L ^ 2 = α * (α * L ^ 2) := by ring
                  _ ≤ (μ / (2 * L ^ 2)) * (α * L ^ 2) :=
                      mul_le_mul_of_nonneg_right hα (by positivity)
                  _ = (1 / 2 : ℝ) * α * μ := by field_simp
                have hmean_sq : ‖meanOp g π (θ t)‖ ^ 2 ≤ L ^ 2 * ‖θ t - θStar‖ ^ 2 := by
                  nlinarith [norm_nonneg (meanOp g π (θ t))]
                have hαm_sq : α ^ 2 * ‖meanOp g π (θ t)‖ ^ 2 ≤
                    (1 / 2 : ℝ) * α * μ * ‖θ t - θStar‖ ^ 2 := by
                  calc α ^ 2 * ‖meanOp g π (θ t)‖ ^ 2
                      ≤ α ^ 2 * (L ^ 2 * ‖θ t - θStar‖ ^ 2) :=
                        mul_le_mul_of_nonneg_left hmean_sq (sq_nonneg α)
                    _ = (α ^ 2 * L ^ 2) * ‖θ t - θStar‖ ^ 2 := by ring
                    _ ≤ ((1 / 2 : ℝ) * α * μ) * ‖θ t - θStar‖ ^ 2 :=
                        mul_le_mul_of_nonneg_right hαL (sq_nonneg _)
                    _ = (1 / 2 : ℝ) * α * μ * ‖θ t - θStar‖ ^ 2 := by ring
                have h2m : 2 * α * ⟪θ t - θStar, meanOp g π (θ t)⟫_ℝ ≤
                    -(2 * α * μ) * ‖θ t - θStar‖ ^ 2 :=
                  (mul_le_mul_of_nonneg_left hmono_t (by linarith)).trans_eq (by ring)
                linarith
              have he_norm : ‖e‖ ≤ L * ε + σ₀ := calc
                ‖e‖ ≤ ‖meanOp g π (θ t) - meanOp g π (θ (t - τ t))‖ +
                      ‖meanOp g π (θ (t - τ t)) - g (θ (t - τ t)) (o (t - τ t))‖ :=
                    norm_sub_le_norm_sub_add_norm_sub (meanOp g π (θ t))
                      (meanOp g π (θ (t - τ t))) (g (θ (t - τ t)) (o (t - τ t)))
                _ ≤ L * ‖θ t - θ (t - τ t)‖ + σ₀ := by
                    rw [norm_sub_rev (meanOp g π (θ (t - τ t))) (g (θ (t - τ t)) (o (t - τ t)))]
                    exact add_le_add (norm_meanOp_sub_le hg hg_meas (π := π) _ _) (hnoise _ _)
                _ ≤ L * ε + σ₀ := by gcongr
              set A := 1 - (3 / 2 : ℝ) * α * μ
              have hA_pos : 0 < A := by dsimp [A]; linarith
              set δ := (α * μ / 2) / A
              have hy := young_weighted (a := ‖v‖) (b := α * ‖e‖) (c := δ)
                (div_pos (by positivity) hA_pos)
              have hv_sq' : ‖v - α • e‖ ^ 2 ≤ (1 + δ) * ‖v‖ ^ 2 + (1 + 1 / δ) * (α * ‖e‖) ^ 2 := by
                have hexp := norm_sub_sq_real v (α • e)
                have hcs := neg_le_of_abs_le (abs_real_inner_le_norm v (α • e))
                have hnorm : ‖α • e‖ = α * ‖e‖ := by
                  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα0]
                rw [hnorm] at hexp hcs
                rw [show (α * ‖e‖) ^ 2 / δ = (1 / δ) * (α * ‖e‖) ^ 2 by ring] at hy
                linarith
              have h1δA : (1 + δ) * A = ρ := by
                rw [show (1 + δ) * A = A + δ * A by ring]
                dsimp only [δ]
                rw [div_mul_cancel₀ _ hA_pos.ne']
                dsimp [A, ρ]; ring
              have h1invδ : 1 + 1 / δ ≤ 2 / (α * μ) := by
                have heq : 1 + 1 / δ = (1 - α * μ) / (α * μ / 2) := by
                  dsimp [δ, A]; field_simp [hA_pos.ne']; ring
                rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
                nlinarith [mul_pos hα_pos hμ_pos]
              have hterm1 : (1 + δ) * ‖v‖ ^ 2 ≤ ρ * ‖θ t - θStar‖ ^ 2 :=
                (mul_le_mul_of_nonneg_left hv_sq (by positivity)).trans_eq
                  (by rw [← mul_assoc, h1δA])
              have hterm2 : (1 + 1 / δ) * (α * ‖e‖) ^ 2 ≤ (α * μ) * C := calc
                (1 + 1 / δ) * (α * ‖e‖) ^ 2 ≤ (2 / (α * μ)) * (α * (L * ε + σ₀)) ^ 2 := by gcongr
                _ = (α * μ) * C := by dsimp [C]; field_simp
              have hstep_1 : ‖θ (t + 1) - θStar‖ ^ 2 ≤ ρ * ‖θ t - θStar‖ ^ 2 + (1 - ρ) * C := by
                rw [hθ_eq]; have : 1 - ρ = α * μ := by dsimp [ρ]; ring
                linarith
              calc ‖θ (t + 1) - θStar‖ ^ 2
                  ≤ ρ * (ρ ^ updateCount α ε g θ₀ τ o t * ‖θ₀ - θStar‖ ^ 2 + C) +
                      (1 - ρ) * C :=
                    hstep_1.trans
                      (add_le_add (mul_le_mul_of_nonneg_left ih hρ_nn) le_rfl)
                _ = ρ ^ updateCount α ε g θ₀ τ o t * ρ * ‖θ₀ - θStar‖ ^ 2 + C := by ring
            · rw [updateCount_succ_of_not_gate hgate,
                delayAdaptive_dist_sq_succ_idle _ _ _ _ _ _ _ hgate]
              exact ih
      have hexp_k : ρ ^ (updateCount α ε g θ₀ τ o T) ≤
          Real.exp (-α * μ * (updateCount α ε g θ₀ τ o T : ℝ)) := by
        simpa [ρ, sub_eq_add_neg, neg_mul] using
          one_add_pow_le_exp (x := -(α * μ)) (by linarith) (updateCount α ε g θ₀ τ o T)
      have hexp_T : Real.exp (-α * μ * (updateCount α ε g θ₀ τ o T : ℝ)) ≤
          Real.exp (-α * μ * T / (4 * avgDelay τ T + 4)) := by
        refine Real.exp_le_exp.mpr ?_
        have hcnt := delayAdaptive_updateCount_ge α ε g θ₀ τ o hτ hε hT
        have hmul := mul_le_mul_of_nonneg_left hcnt (mul_nonneg hα0 hμ_pos.le)
        have heq : -α * μ * (T : ℝ) / (4 * avgDelay τ T + 4) =
            -(α * μ * ((T : ℝ) / (4 * avgDelay τ T + 4))) := by ring
        rw [heq]
        linarith
      calc ‖θ T - θStar‖ ^ 2 ≤ ρ ^ (updateCount α ε g θ₀ τ o T) * ‖θ₀ - θStar‖ ^ 2 + C := hind T
        _ ≤ Real.exp (-α * μ * T / (4 * avgDelay τ T + 4)) * ‖θ₀ - θStar‖ ^ 2 + C := by
            gcongr; exact hexp_k.trans hexp_T

/-- Repaired Theorem 3(A) (`thm:picky`, deterministic-operator delay-adaptive SA):
when `g θ o = meanOp g π θ` everywhere, `‖θ_T - θStar‖²` converges exponentially at the
average-delay rate to `2 * L^2 * ε^2 / μ^2`. -/
theorem delayAdaptive_deterministic_rate [MeasurableSpace O] {g : E → O → E} {L σ μ α ε : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    {π : Measure O} [IsProbabilityMeasure π]
    {θStar : E} (hroot : IsSARoot g π θStar) (hmono : IsStronglyMonotone g π θStar μ)
    (hdet : ∀ θ y, g θ y = meanOp g π θ)
    (hα0 : 0 ≤ α) (hα : α ≤ μ / (2 * L ^ 2)) (hε : 0 ≤ ε)
    (θ₀ : E) (τ : ℕ → ℕ) (hτ : ∀ t, τ t ≤ t) (o : ℕ → O) {T : ℕ} (hT : 1 ≤ T) :
    ‖delayAdaptiveSeq α ε g θ₀ τ o T - θStar‖ ^ 2 ≤
      Real.exp (-α * μ * T / (4 * avgDelay τ T + 4)) * ‖θ₀ - θStar‖ ^ 2 +
        2 * L ^ 2 * ε ^ 2 / μ ^ 2 := by
  have hnoise : ∀ θ y, ‖g θ y - meanOp g π θ‖ ≤ 0 := fun θ y => by
    rw [hdet θ y, sub_self, norm_zero]
  simpa only [add_zero, mul_pow, mul_assoc] using
    delayAdaptive_pathwise_rate hg hg_meas hroot hmono hα0 hα hε le_rfl hnoise θ₀ τ hτ o hT

/-- Repaired Theorem 3(B) (`thm:picky`, worst-case bounded-noise delay-adaptive SA):
under uniform noise bound `‖g θ y - ḡ θ‖ ≤ σ₀`, `𝔼[‖θ_T - θStar‖²]` converges exponentially at
the average-delay rate to `2 * (L * ε + σ₀)^2 / μ^2`. -/
theorem delayAdaptive_boundedNoise_rate {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace O] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : E → O → E} {L σ μ σ₀ α ε : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    {π : Measure O} [IsProbabilityMeasure π]
    {θStar : E} (hroot : IsSARoot g π θStar) (hmono : IsStronglyMonotone g π θStar μ)
    (hnoise : ∀ θ y, ‖g θ y - meanOp g π θ‖ ≤ σ₀)
    (hα0 : 0 ≤ α) (hα : α ≤ μ / (2 * L ^ 2)) (hε : 0 ≤ ε) (hσ₀ : 0 ≤ σ₀)
    (θ₀ : E) (τ : ℕ → ℕ) (hτ : ∀ t, τ t ≤ t) {o : ℕ → Ω → O}
    (ho_meas : ∀ t, Measurable (o t)) {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, ‖delayAdaptiveSeq α ε g θ₀ τ (fun s => o s ω) T - θStar‖ ^ 2 ∂P ≤
      Real.exp (-α * μ * T / (4 * avgDelay τ T + 4)) * ∫ _ : Ω, ‖θ₀ - θStar‖ ^ 2 ∂P +
        2 * (L * ε + σ₀) ^ 2 / μ ^ 2 := by
  let ℱ := Filtration.const (ι := ℕ) mΩ le_rfl
  have hm := ((stronglyMeasurable_delayAdaptiveSeq (fun t => ho_meas t) hg hg_meas α ε θ₀ τ T).mono
    (ℱ.le T)).sub (stronglyMeasurable_const : StronglyMeasurable (fun _ : Ω => θStar))
  let B := Real.exp (-α * μ * T / (4 * avgDelay τ T + 4)) * ‖θ₀ - θStar‖ ^ 2 +
    2 * (L * ε + σ₀) ^ 2 / μ ^ 2
  have hint : Integrable
      (fun ω => ‖delayAdaptiveSeq α ε g θ₀ τ (fun s => o s ω) T - θStar‖ ^ 2) P :=
    Integrable.mono' (integrable_const B) (hm.norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact delayAdaptive_pathwise_rate hg hg_meas hroot hmono hα0 hα hε hσ₀ hnoise θ₀ τ hτ
          (fun s => o s ω) hT)
  calc ∫ ω, ‖delayAdaptiveSeq α ε g θ₀ τ (fun s => o s ω) T - θStar‖ ^ 2 ∂P
      ≤ ∫ _ : Ω, B ∂P := integral_mono hint (integrable_const B) fun ω =>
          delayAdaptive_pathwise_rate hg hg_meas hroot hmono hα0 hα hε hσ₀ hnoise θ₀ τ hτ
            (fun s => o s ω) hT
    _ = Real.exp (-α * μ * T / (4 * avgDelay τ T + 4)) * ∫ _ : Ω, ‖θ₀ - θStar‖ ^ 2 ∂P +
          2 * (L * ε + σ₀) ^ 2 / μ ^ 2 := by simp [B]

end RepairedTheorem3

section DelayGatedDef

variable {E O : Type*} [NormedAddCommGroup E] [SMul ℝ E]

/-- Exogenous delay-gated SA sequence: updates along `g(θ_{t - τ t}, o_{t - τ t})` iff
`τ t ≤ τThresh` (a deterministic gate free of observation-selection bias). -/
noncomputable def delayGatedSeq
    (α : ℝ) (τThresh : ℕ) (g : E → O → E) (θ₀ : E) (τ : ℕ → ℕ) (o : ℕ → O) : ℕ → E
  | 0 => θ₀
  | t + 1 =>
      let θt := delayGatedSeq α τThresh g θ₀ τ o t
      if τ t ≤ τThresh then
        θt + α • g (delayGatedSeq α τThresh g θ₀ τ o (t - τ t)) (o (t - τ t))
      else θt

@[simp] theorem delayGatedSeq_zero
    (α : ℝ) (τThresh : ℕ) (g : E → O → E) (θ₀ : E) (τ : ℕ → ℕ) (o : ℕ → O) :
    delayGatedSeq α τThresh g θ₀ τ o 0 = θ₀ := by rw [delayGatedSeq]

theorem delayGatedSeq_succ
    (α : ℝ) (τThresh : ℕ) (g : E → O → E) (θ₀ : E) (τ : ℕ → ℕ) (o : ℕ → O) (t : ℕ) :
    delayGatedSeq α τThresh g θ₀ τ o (t + 1) =
      if τ t ≤ τThresh then
        delayGatedSeq α τThresh g θ₀ τ o t +
          α • g (delayGatedSeq α τThresh g θ₀ τ o (t - τ t)) (o (t - τ t))
      else delayGatedSeq α τThresh g θ₀ τ o t := by rw [delayGatedSeq]

end DelayGatedDef

section RepairedTheorem3

variable {E O : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Number of active steps `t ∈ {0, ..., T - 1}` satisfying `τ t ≤ τThresh`. -/
def delayGatedCount (τ : ℕ → ℕ) (τThresh T : ℕ) : ℕ := #{t ∈ Finset.range T | τ t ≤ τThresh}

theorem delayGatedCount_def (τ : ℕ → ℕ) (τThresh T : ℕ) :
    delayGatedCount τ τThresh T = #{t ∈ Finset.range T | τ t ≤ τThresh} := rfl

@[simp] theorem delayGatedCount_zero (τ : ℕ → ℕ) (τThresh : ℕ) :
    delayGatedCount τ τThresh 0 = 0 := by simp [delayGatedCount_def]

theorem delayGatedCount_succ {τ : ℕ → ℕ} {τThresh t : ℕ} :
    delayGatedCount τ τThresh (t + 1) =
      delayGatedCount τ τThresh t + if τ t ≤ τThresh then 1 else 0 := by
  simp only [delayGatedCount_def, Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · exact Finset.card_insert_of_notMem (by simp)
  · rfl

theorem delayGatedCount_le (τ : ℕ → ℕ) (τThresh T : ℕ) : delayGatedCount τ τThresh T ≤ T := by
  rw [delayGatedCount_def]; exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range T)

private lemma stronglyMeasurable_delayGatedSeq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace O] {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} (ho : Adapted ℱ o)
    {g : E → O → E} {L σ : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hg_meas : ∀ θ : E, StronglyMeasurable (g θ)) (α : ℝ) (τThresh : ℕ) (θ₀ : E) (τ : ℕ → ℕ) :
    ∀ t : ℕ, StronglyMeasurable[ℱ t] (fun ω => delayGatedSeq α τThresh g θ₀ τ (fun s => o s ω) t)
  | 0 => by simp only [delayGatedSeq_zero]; exact stronglyMeasurable_const
  | t + 1 => by
      have hθt := (stronglyMeasurable_delayGatedSeq ho hg hg_meas α τThresh θ₀ τ t).mono
        (ℱ.mono le_rfl)
      have hop : StronglyMeasurable[ℱ t]
          (fun ω => g (delayGatedSeq α τThresh g θ₀ τ (fun s => o s ω) (t - τ t))
            (o (t - τ t) ω)) :=
        (stronglyMeasurable_comp_op (t := t - τ t) ho hg hg_meas
          (stronglyMeasurable_delayGatedSeq ho hg hg_meas α τThresh θ₀ τ (t - τ t))).mono
          (ℱ.mono (max_le (Nat.sub_le t (τ t)) (Nat.sub_le t (τ t))))
      have hupd : StronglyMeasurable[ℱ t]
          (fun ω => delayGatedSeq α τThresh g θ₀ τ (fun s => o s ω) (t + 1)) := by
        by_cases hτ : τ t ≤ τThresh
        · have heq : (fun ω => delayGatedSeq α τThresh g θ₀ τ (fun s => o s ω) (t + 1)) =
              fun ω => delayGatedSeq α τThresh g θ₀ τ (fun s => o s ω) t +
                α • g (delayGatedSeq α τThresh g θ₀ τ (fun s => o s ω) (t - τ t))
                  (o (t - τ t) ω) :=
            funext fun ω => by simp [delayGatedSeq_succ, hτ]
          exact heq ▸ hθt.add (hop.const_smul α)
        · have heq : (fun ω => delayGatedSeq α τThresh g θ₀ τ (fun s => o s ω) (t + 1)) =
              fun ω => delayGatedSeq α τThresh g θ₀ τ (fun s => o s ω) t :=
            funext fun ω => by simp [delayGatedSeq_succ, hτ]
          exact heq ▸ hθt
      exact hupd.mono (ℱ.mono (Nat.le_succ t))

private lemma integrable_delayGatedSeq_norm_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace O] {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {o : ℕ → Ω → O} (ho : Adapted ℱ o) {g : E → O → E} {L σ : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    (α : ℝ) (τThresh : ℕ) (θ₀ : E) (τ : ℕ → ℕ) :
    ∀ t : ℕ, Integrable (fun ω => ‖delayGatedSeq α τThresh g θ₀ τ (fun s => o s ω) t‖ ^ 2) P := by
  intro t; induction t using Nat.strong_induction_on with | ind t ih =>
    rcases t with _ | t
    · simp [delayGatedSeq_zero]
    · by_cases hτ : τ t ≤ τThresh
      · have hθt := ih t (Nat.lt_succ_self t)
        have hm_t := (stronglyMeasurable_delayGatedSeq ho hg hg_meas α τThresh θ₀ τ t).mono (ℱ.le t)
        have hm_op := (stronglyMeasurable_comp_op (t := t - τ t) ho hg hg_meas
          (stronglyMeasurable_delayGatedSeq ho hg hg_meas α τThresh θ₀ τ (t - τ t))).mono (ℱ.le _)
        have hop_sq := integrable_op_norm_sq (P := P) (t := t - τ t) ho hg hg_meas
          (stronglyMeasurable_delayGatedSeq ho hg hg_meas α τThresh θ₀ τ (t - τ t))
          (ih (t - τ t) (Nat.lt_succ_of_le (Nat.sub_le t (τ t))))
        simpa only [delayGatedSeq_succ, hτ, ↓reduceIte] using
          integrable_add_smul_norm_sq hm_t hm_op hθt hop_sq (α := α)
      · simpa only [delayGatedSeq_succ, hτ, ↓reduceIte] using ih t (Nat.lt_succ_self t)

private def delayGatedAuxF (α L σ : ℝ) : ℕ → ℝ
  | 0 => 4 * σ ^ 2
  | m + 1 => (1 + 9 * α * L ^ 2) * delayGatedAuxF α L σ m + 12 * α * L ^ 2 * σ ^ 2

private lemma delayGated_base_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (o : ℕ → Ω → O)
    {g : E → O → E} {L σ α : ℝ} (hg : IsLipschitzGrowth g L σ) (hL : 1 ≤ L)
    {θ₀ θStar : E} (hθ₀ : ‖θ₀‖ ≤ σ) (hstar : ‖θStar‖ ≤ σ)
    (τ : ℕ → ℕ) {τMix τThresh : ℕ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1 / (160 * L ^ 2 * (τMix + τThresh))) (hτMix : 1 ≤ τMix)
    (hdist_int : ∀ m, Integrable
      (fun ω => ‖delayGatedSeq α τThresh g θ₀ τ (fun s => o s ω) m - θStar‖ ^ 2) P) :
    ∀ t ≤ 2 * τThresh + τMix,
      ∫ ω, ‖delayGatedSeq α τThresh g θ₀ τ (fun s => o s ω) t - θStar‖ ^ 2 ∂P ≤ 9 * σ ^ 2 := by
  let Θ : ℕ → Ω → E := fun m ω => delayGatedSeq α τThresh g θ₀ τ (fun s => o s ω) m
  let τ' := 2 * τThresh + τMix; let Tsum : ℝ := τMix + τThresh
  have h1τ : (1 : ℝ) ≤ τMix := Nat.one_le_cast.mpr hτMix
  have hTsum_pos : 0 < Tsum := by dsimp [Tsum]; linarith [Nat.cast_nonneg (α := ℝ) τThresh]
  have hα_lt1 : α ≤ 1 := hα1.trans (div_le_one_of_le₀
    (by have : (1 : ℝ) ≤ Tsum := by dsimp [Tsum]; linarith
        nlinarith [sq_nonneg L]) (by positivity))
  let F := delayGatedAuxF α L σ
  have hF_nn : ∀ m, 0 ≤ F m := fun m => by
    induction m with
    | zero => simp only [F, delayGatedAuxF]; positivity
    | succ m ih => change 0 ≤ (1 + 9 * α * L ^ 2) * F m + 12 * α * L ^ 2 * σ ^ 2; positivity
  have hF_mono : Monotone F := monotone_nat_of_le_succ fun m => by
    change F m ≤ (1 + 9 * α * L ^ 2) * F m + 12 * α * L ^ 2 * σ ^ 2
    nlinarith [show 0 ≤ α * L ^ 2 by positivity, sq_nonneg σ, hF_nn m]
  have hF_ind : ∀ m s, s ≤ m → ∫ ω, ‖Θ s ω - θStar‖ ^ 2 ∂P ≤ F m := by
    intro m; induction m with
    | zero =>
        intro s hs; obtain rfl : s = 0 := Nat.le_zero.mp hs
        simp only [Θ, delayGatedSeq_zero, integral_const, smul_eq_mul, Measure.real_def,
          measure_univ, ENNReal.toReal_one, one_mul, F, delayGatedAuxF]
        have := norm_sub_le θ₀ θStar
        nlinarith [norm_nonneg (θ₀ - θStar), norm_nonneg θ₀, norm_nonneg θStar]
    | succ m ih =>
        intro s hs; rcases Nat.eq_or_lt_of_le hs with rfl | hlt
        · by_cases hτ : τ m ≤ τThresh
          · have hpt : ∀ ω, ‖Θ (m + 1) ω - θStar‖ ^ 2 ≤
                (1 + α) * ‖Θ m ω - θStar‖ ^ 2 + 8 * α * L ^ 2 * ‖Θ (m - τ m) ω - θStar‖ ^ 2 +
                  12 * α * L ^ 2 * σ ^ 2 := fun ω => by
              dsimp only [Θ]; rw [delayGatedSeq_succ]; simp only [hτ, ↓reduceIte]
              set u := g (Θ (m - τ m) ω) (o (m - τ m) ω)
              have hexp : ‖Θ m ω + α • u - θStar‖ ^ 2 =
                  ‖Θ m ω - θStar‖ ^ 2 + 2 * α * ⟪Θ m ω - θStar, u⟫_ℝ + α ^ 2 * ‖u‖ ^ 2 := by
                rw [show Θ m ω + α • u - θStar = (Θ m ω - θStar) + α • u by abel,
                  norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
                  mul_pow, sq_abs]; ring
              have hy : 2 * ⟪Θ m ω - θStar, u⟫_ℝ ≤ ‖Θ m ω - θStar‖ ^ 2 + ‖u‖ ^ 2 :=
                (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) zero_le_two).trans
                  (by nlinarith [sq_nonneg (‖Θ m ω - θStar‖ - ‖u‖)])
              have hα2 : α ^ 2 * ‖u‖ ^ 2 ≤ α * ‖u‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
              nlinarith [norm_op_sq_le_sub hg hstar (Θ (m - τ m) ω) (o (m - τ m) ω),
                sq_nonneg ‖Θ m ω - θStar‖, sq_nonneg ‖u‖]
            have hr1 := (hdist_int m).const_mul (1 + α)
            have hr2 := (hdist_int (m - τ m)).const_mul (8 * α * L ^ 2)
            have hInt := integral_mono (hdist_int (m + 1)) ((hr1.add hr2).add (integrable_const _))
              fun ω => by simp only [Pi.add_apply]; exact hpt ω
            rw [integral_add' (hr1.add hr2) (integrable_const _), integral_add' hr1 hr2,
              integral_const_mul, integral_const_mul, integral_const, smul_eq_mul,
              Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul] at hInt
            have hL2 : α ≤ α * L ^ 2 := by nlinarith [sq_nonneg (L - 1)]
            have hm1 := ih m le_rfl; have hm2 := ih (m - τ m) (Nat.sub_le m (τ m))
            change _ ≤ (1 + 9 * α * L ^ 2) * F m + 12 * α * L ^ 2 * σ ^ 2
            nlinarith [sq_nonneg L, hF_nn m]
          · have heq : Θ (m + 1) = Θ m := by
              ext ω; dsimp only [Θ]; rw [delayGatedSeq_succ]; simp only [hτ, ↓reduceIte]
            rw [heq]; exact (ih m le_rfl).trans (hF_mono (Nat.le_succ m))
        · exact (ih s (Nat.lt_succ_iff.mp hlt)).trans (hF_mono (Nat.le_succ m))
  intro t ht
  have hαL2T : α * L ^ 2 * Tsum ≤ 1 / 160 := by
    have hpos : 0 < L ^ 2 * Tsum := by positivity
    have h1 := mul_le_mul_of_nonneg_right hα1 hpos.le
    have hL0 : L ≠ 0 := hg.1.ne'; have hT0 : Tsum ≠ 0 := hTsum_pos.ne'
    rw [show 1 / (160 * L ^ 2 * Tsum) * (L ^ 2 * Tsum) = 1 / 160 by field_simp] at h1
    linarith
  have h9 : 9 * α * L ^ 2 * (τ' : ℝ) ≤ 1 / 4 := by
    have hτ' : (τ' : ℝ) ≤ 2 * Tsum := by dsimp [τ', Tsum]; push_cast; linarith
    nlinarith [show 0 ≤ 9 * α * L ^ 2 by positivity]
  have hrec := delayAdaptive_exp_rec_bound (show 0 ≤ 9 * α * L ^ 2 by positivity)
    (show 0 ≤ 12 * α * L ^ 2 * σ ^ 2 by positivity) h9 (hF_nn 0) (fun m => le_rfl) ht
  have ht_le : (t : ℝ) ≤ 2 * Tsum := by
    have : (t : ℝ) ≤ τ' := Nat.cast_le.mpr ht; dsimp [τ', Tsum] at *; push_cast at *; linarith
  have h32 : (4 / 3 : ℝ) * (12 * α * L ^ 2 * σ ^ 2) * (t : ℝ) ≤ (1 / 5 : ℝ) * σ ^ 2 := by
    have ht_bnd : α * L ^ 2 * (t : ℝ) ≤ 1 / 80 := by
      calc α * L ^ 2 * (t : ℝ) ≤ α * L ^ 2 * (2 * Tsum) :=
            mul_le_mul_of_nonneg_left ht_le (by positivity)
        _ = 2 * (α * L ^ 2 * Tsum) := by ring
        _ ≤ 2 * (1 / 160) := by gcongr
        _ = 1 / 80 := by norm_num
    calc (4 / 3 : ℝ) * (12 * α * L ^ 2 * σ ^ 2) * (t : ℝ)
        = 16 * (α * L ^ 2 * (t : ℝ)) * σ ^ 2 := by ring
      _ ≤ 16 * (1 / 80) * σ ^ 2 := by gcongr
      _ = (1 / 5 : ℝ) * σ ^ 2 := by norm_num
  have hF0 : F 0 = 4 * σ ^ 2 := rfl
  exact (hF_ind t t le_rfl).trans (hrec.trans (by rw [hF0]; linarith [sq_nonneg σ]))

private lemma delayGated_drift_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O}
    {g : E → O → E} {L σ α : ℝ} (hg : IsLipschitzGrowth g L σ)
    {θ₀ θStar : E} (hstar : ‖θStar‖ ≤ σ) (τ : ℕ → ℕ) (τThresh : ℕ)
    (hΘ_adapt : ∀ m, StronglyMeasurable[ℱ m]
      (fun ω => delayGatedSeq α τThresh g θ₀ τ (fun s => o s ω) m))
    (hΘ_sq : ∀ m, Integrable (fun ω => ‖delayGatedSeq α τThresh g θ₀ τ (fun s => o s ω) m‖ ^ 2) P)
    (hdist_int : ∀ m, Integrable
      (fun ω => ‖delayGatedSeq α τThresh g θ₀ τ (fun s => o s ω) m - θStar‖ ^ 2) P)
    {a b k a₀ t : ℕ} (hab : a ≤ b) (hbk : b - a ≤ k)
    (hwin : ∀ l ∈ Finset.Ico a b, τ l ≤ τThresh → a₀ ≤ l - τ l ∧ l - τ l ≤ t)
    (hbd : ∀ j, a₀ ≤ j → j ≤ t → ∫ ω,
      ‖delayGatedSeq α τThresh g θ₀ τ (fun s => o s ω) j - θStar‖ ^ 2 ∂P ≤ 9 * σ ^ 2) :
    ∫ ω, ‖delayGatedSeq α τThresh g θ₀ τ (fun s => o s ω) b -
        delayGatedSeq α τThresh g θ₀ τ (fun s => o s ω) a‖ ^ 2 ∂P ≤
      42 * (k : ℝ) ^ 2 * α ^ 2 * L ^ 2 * σ ^ 2 := by
  let Θ : ℕ → Ω → E := fun m ω => delayGatedSeq α τThresh g θ₀ τ (fun s => o s ω) m
  have hdiff : ∀ ω, Θ b ω - Θ a ω = ∑ l ∈ Finset.Ico a b, (Θ (l + 1) ω - Θ l ω) := fun ω => by
    rw [Finset.sum_Ico_eq_sub _ hab]
    have htele : ∀ n, ∑ l ∈ Finset.range n, (Θ (l + 1) ω - Θ l ω) = Θ n ω - Θ 0 ω := fun n => by
      induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih]; abel
    rw [htele b, htele a]; abel
  let term : ℕ → Ω → ℝ := fun l ω =>
    if τ l ≤ τThresh then α ^ 2 * (4 * L ^ 2 * ‖Θ (l - τ l) ω - θStar‖ ^ 2 + 6 * L ^ 2 * σ ^ 2)
    else 0
  have hterm_int : ∀ l, Integrable (term l) P := fun l => by
    dsimp [term]; split_ifs
    · exact (((hdist_int (l - τ l)).const_mul _).add (integrable_const _)).const_mul _
    · exact integrable_const 0
  have hdiff_int := delayAdaptive_integrable_sub_sq ((hΘ_adapt b).mono (ℱ.le b))
    ((hΘ_adapt a).mono (ℱ.le a)) (hΘ_sq b) (hΘ_sq a)
  have hpt : ∀ ω, ‖Θ b ω - Θ a ω‖ ^ 2 ≤ (k : ℝ) * ∑ l ∈ Finset.Ico a b, term l ω := fun ω => by
    rw [hdiff ω]
    have h1 := norm_sum_sq_le (Finset.Ico a b) (fun l => Θ (l + 1) ω - Θ l ω)
    have hcard : ((Finset.Ico a b).card : ℝ) ≤ (k : ℝ) := by rw [Nat.card_Ico]; exact_mod_cast hbk
    have hsum_nn : 0 ≤ ∑ l ∈ Finset.Ico a b, ‖Θ (l + 1) ω - Θ l ω‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : ∑ l ∈ Finset.Ico a b, ‖Θ (l + 1) ω - Θ l ω‖ ^ 2 ≤
        ∑ l ∈ Finset.Ico a b, term l ω := Finset.sum_le_sum fun l _ => by
      dsimp [term, Θ]; rw [delayGatedSeq_succ]; split_ifs
      · simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        exact mul_le_mul_of_nonneg_left (norm_op_sq_le_sub hg hstar _ _) (sq_nonneg α)
      · simp
    exact h1.trans ((mul_le_mul_of_nonneg_right hcard hsum_nn).trans
      (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)))
  have hsum_int := (integrable_finsetSum (Finset.Ico a b) fun l _ => hterm_int l).const_mul (k : ℝ)
  calc ∫ ω, ‖Θ b ω - Θ a ω‖ ^ 2 ∂P
      ≤ ∫ ω, (k : ℝ) * ∑ l ∈ Finset.Ico a b, term l ω ∂P := integral_mono hdiff_int hsum_int hpt
    _ = (k : ℝ) * ∑ l ∈ Finset.Ico a b, ∫ ω, term l ω ∂P := by
        rw [integral_const_mul, integral_finsetSum _ fun l _ => hterm_int l]
    _ ≤ (k : ℝ) * ∑ _l ∈ Finset.Ico a b, α ^ 2 * L ^ 2 * (42 * σ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l hl => ?_) (Nat.cast_nonneg k)
        dsimp [term]; split_ifs with hτ
        · rw [integral_const_mul, integral_add ((hdist_int _).const_mul _) (integrable_const _),
            integral_const_mul, integral_const, smul_eq_mul, Measure.real_def, measure_univ,
            ENNReal.toReal_one, one_mul]
          have hw := hwin l hl hτ; have hrb := hbd (l - τ l) hw.1 hw.2
          calc α ^ 2 * (4 * L ^ 2 * ∫ ω, ‖Θ (l - τ l) ω - θStar‖ ^ 2 ∂P + 6 * L ^ 2 * σ ^ 2)
              ≤ α ^ 2 * (4 * L ^ 2 * (9 * σ ^ 2) + 6 * L ^ 2 * σ ^ 2) := by gcongr
            _ = α ^ 2 * L ^ 2 * (42 * σ ^ 2) := by ring
        · simp only [integral_zero]; positivity
    _ ≤ 42 * (k : ℝ) ^ 2 * α ^ 2 * L ^ 2 * σ ^ 2 := by
        simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        have hba : ((b - a : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hbk
        calc (k : ℝ) * (((b - a : ℕ) : ℝ) * (α ^ 2 * L ^ 2 * (42 * σ ^ 2)))
            ≤ (k : ℝ) * ((k : ℝ) * (α ^ 2 * L ^ 2 * (42 * σ ^ 2))) := by gcongr
          _ = 42 * (k : ℝ) ^ 2 * α ^ 2 * L ^ 2 * σ ^ 2 := by ring

private lemma delayGated_active_step {Ω : Type*} [CompleteSpace E] {mΩ : MeasurableSpace Ω}
    [MeasurableSpace O] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {o : ℕ → Ω → O} {κ : Kernel O O} [IsMarkovKernel κ] (hMC : IsMarkovChain ℱ o κ P)
    {g : E → O → E} {L σ μ α : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hg_meas : ∀ θ : E, StronglyMeasurable (g θ)) {π : Measure O} [IsProbabilityMeasure π]
    {θ₀ θStar : E} (hroot : IsSARoot g π θStar) (hmono : IsStronglyMonotone g π θStar μ)
    {τMix τThresh : ℕ} (hMix : IsMixingTime g κ π α τMix) (hL : 1 ≤ L) (hσ : 1 ≤ σ)
    (hstar : ‖θStar‖ ≤ σ) (hτMix : 1 ≤ τMix) (hα_pos : 0 < α) (τ : ℕ → ℕ)
    (hΘ_adapt : ∀ m, StronglyMeasurable[ℱ m]
      (fun ω => delayGatedSeq α τThresh g θ₀ τ (fun s => o s ω) m))
    (hΘ_sq : ∀ m, Integrable (fun ω => ‖delayGatedSeq α τThresh g θ₀ τ (fun s => o s ω) m‖ ^ 2) P)
    (hdist_int : ∀ m, Integrable
      (fun ω => ‖delayGatedSeq α τThresh g θ₀ τ (fun s => o s ω) m - θStar‖ ^ 2) P)
    {t : ℕ} (ht : 2 * τThresh + τMix ≤ t) (hτt : τ t ≤ τThresh)
    (hbd : ∀ j, t - (2 * τThresh + τMix) ≤ j → j ≤ t → ∫ ω,
      ‖delayGatedSeq α τThresh g θ₀ τ (fun s => o s ω) j - θStar‖ ^ 2 ∂P ≤ 9 * σ ^ 2) :
    ∫ ω, ‖delayGatedSeq α τThresh g θ₀ τ (fun s => o s ω) (t + 1) - θStar‖ ^ 2 ∂P ≤
      (1 - 2 * α * μ) *
        ∫ ω, ‖delayGatedSeq α τThresh g θ₀ τ (fun s => o s ω) t - θStar‖ ^ 2 ∂P +
      405 * α ^ 2 * L ^ 2 * (τMix + τThresh) * σ ^ 2 := by
  let Θ : ℕ → Ω → E := fun m ω => delayGatedSeq α τThresh g θ₀ τ (fun s => o s ω) m
  let Tsum : ℝ := τMix + τThresh; let τ' := 2 * τThresh + τMix; let s₂ := t - τ t
  have hTsum_pos : 0 < Tsum := by dsimp [Tsum]; positivity
  have hs₂_ge : τMix ≤ s₂ := by dsimp [s₂, τ'] at *; omega
  have hs₂'_ge : t - τ' ≤ s₂ - τMix := by dsimp [s₂, τ'] at *; omega
  have hquad := delayAdaptive_markov_quad_step_le hMC hg hg_meas hroot hmono hMix hs₂_ge hstar
    hα_pos.le Θ hΘ_adapt hΘ_sq (t := t) (c₀ := α * Tsum) (c₁ := α * Tsum) (c₂ := α * Tsum)
    (by positivity) (by positivity) (by positivity)
  have hstep_eq : ∀ ω, Θ (t + 1) ω - θStar = Θ t ω - θStar + α • g (Θ s₂ ω) (o s₂ ω) :=
    fun ω => by dsimp only [Θ, s₂]; rw [delayGatedSeq_succ]; simp only [hτt, ↓reduceIte]; abel
  have hdiff_s₂_t : ∫ ω, ‖Θ t ω - Θ s₂ ω‖ ^ 2 ∂P ≤
      42 * (τThresh : ℝ) ^ 2 * α ^ 2 * L ^ 2 * σ ^ 2 :=
    delayGated_drift_bound hg hstar τ τThresh hΘ_adapt hΘ_sq hdist_int
      (k := τThresh) (a₀ := t - τ') (t := t)
      (Nat.sub_le t (τ t)) (by dsimp [s₂]; omega)
      (fun l hl _ => ⟨by dsimp [s₂, τ'] at *; rw [Finset.mem_Ico] at hl; omega,
        by rw [Finset.mem_Ico] at hl; omega⟩) hbd
  have hdiff_t_s₂' : ∫ ω, ‖Θ t ω - Θ (s₂ - τMix) ω‖ ^ 2 ∂P ≤
      42 * Tsum ^ 2 * α ^ 2 * L ^ 2 * σ ^ 2 := by
    simpa [Tsum, Nat.cast_add] using
      delayGated_drift_bound hg hstar τ τThresh hΘ_adapt hΘ_sq hdist_int
        (k := τMix + τThresh) (a₀ := t - τ') (t := t)
        (by dsimp [s₂]; omega) (by dsimp [s₂]; omega)
        (fun l hl _ => ⟨by dsimp [s₂, τ'] at *; rw [Finset.mem_Ico] at hl; omega,
          by rw [Finset.mem_Ico] at hl; omega⟩) hbd
  have hdiff_s₂_s₂' : ∫ ω, ‖Θ s₂ ω - Θ (s₂ - τMix) ω‖ ^ 2 ∂P ≤
      42 * (τMix : ℝ) ^ 2 * α ^ 2 * L ^ 2 * σ ^ 2 :=
    delayGated_drift_bound hg hstar τ τThresh hΘ_adapt hΘ_sq hdist_int
      (k := τMix) (a₀ := t - τ') (t := t)
      (Nat.sub_le s₂ τMix) (by omega)
      (fun l hl _ => ⟨by dsimp [s₂, τ'] at *; rw [Finset.mem_Ico] at hl; omega,
        by dsimp [s₂] at *; rw [Finset.mem_Ico] at hl; omega⟩) hbd
  have hbd_t := hbd t (Nat.sub_le t τ') le_rfl
  have hbd_s₂ := hbd s₂ (by dsimp [s₂, τ'] at *; omega) (Nat.sub_le _ _)
  have hbd_s₂' := hbd (s₂ - τMix) hs₂'_ge (by omega)
  have hσ_bd : ∫ ω, (‖Θ s₂ ω‖ + σ) ^ 2 ∂P ≤ 42 * σ ^ 2 :=
    (delayAdaptive_integral_norm_add_sq_le ((hΘ_adapt s₂).mono (ℱ.le _)) (hΘ_sq s₂)
      (hdist_int s₂) hstar).trans (by linarith)
  have hmix_bd : ∫ ω, ‖Θ (s₂ - τMix) ω - θStar‖ * (‖Θ (s₂ - τMix) ω‖ + 1) ∂P ≤ 19 * σ ^ 2 :=
    (delayAdaptive_integral_sub_mul_norm_add_one_le ((hΘ_adapt (s₂ - τMix)).mono (ℱ.le _))
      (hdist_int (s₂ - τMix)) hσ hstar).trans (by linarith)
  have hdiv_t : (α / (α * Tsum)) * ∫ ω, ‖Θ t ω - Θ s₂ ω‖ ^ 2 ∂P ≤
      42 * α ^ 2 * Tsum * L ^ 2 * σ ^ 2 := by
    have hτT : (τThresh : ℝ) ^ 2 ≤ Tsum ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by dsimp [Tsum]; linarith [Nat.cast_nonneg (α := ℝ) τMix]) 2
    calc (α / (α * Tsum)) * ∫ ω, ‖Θ t ω - Θ s₂ ω‖ ^ 2 ∂P
        ≤ (α / (α * Tsum)) * (42 * (τThresh : ℝ) ^ 2 * α ^ 2 * L ^ 2 * σ ^ 2) :=
          mul_le_mul_of_nonneg_left hdiff_s₂_t (by positivity)
      _ ≤ (α / (α * Tsum)) * (42 * Tsum ^ 2 * α ^ 2 * L ^ 2 * σ ^ 2) := by gcongr
      _ = 42 * α ^ 2 * Tsum * L ^ 2 * σ ^ 2 := by field_simp
  have hdiv_1 : (1 / (α * Tsum)) * ∫ ω, ‖Θ t ω - Θ (s₂ - τMix) ω‖ ^ 2 ∂P ≤
      42 * α * Tsum * L ^ 2 * σ ^ 2 := by
    calc (1 / (α * Tsum)) * ∫ ω, ‖Θ t ω - Θ (s₂ - τMix) ω‖ ^ 2 ∂P
        ≤ (1 / (α * Tsum)) * (42 * Tsum ^ 2 * α ^ 2 * L ^ 2 * σ ^ 2) :=
          mul_le_mul_of_nonneg_left hdiff_t_s₂' (by positivity)
      _ = 42 * α * Tsum * L ^ 2 * σ ^ 2 := by field_simp
  have hdiv_2 : (1 / (α * Tsum)) * ∫ ω, ‖Θ s₂ ω - Θ (s₂ - τMix) ω‖ ^ 2 ∂P ≤
      42 * α * Tsum * L ^ 2 * σ ^ 2 := by
    have hτT : (τMix : ℝ) ^ 2 ≤ Tsum ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by dsimp [Tsum]; linarith [Nat.cast_nonneg (α := ℝ) τThresh]) 2
    calc (1 / (α * Tsum)) * ∫ ω, ‖Θ s₂ ω - Θ (s₂ - τMix) ω‖ ^ 2 ∂P
        ≤ (1 / (α * Tsum)) * (42 * (τMix : ℝ) ^ 2 * α ^ 2 * L ^ 2 * σ ^ 2) :=
          mul_le_mul_of_nonneg_left hdiff_s₂_s₂' (by positivity)
      _ ≤ (1 / (α * Tsum)) * (42 * Tsum ^ 2 * α ^ 2 * L ^ 2 * σ ^ 2) := by gcongr
      _ = 42 * α * Tsum * L ^ 2 * σ ^ 2 := by field_simp
  have h1τ : (1 : ℝ) ≤ τMix := Nat.one_le_cast.mpr hτMix
  have h1T : (1 : ℝ) ≤ Tsum := by dsimp [Tsum]; linarith
  have h1L : 1 ≤ L ^ 2 := by nlinarith
  have h1TL : 1 ≤ Tsum * L ^ 2 := by nlinarith
  have hcross_tot : (1 / (α * Tsum)) * ∫ ω, ‖Θ t ω - Θ (s₂ - τMix) ω‖ ^ 2 ∂P +
      α * Tsum * L ^ 2 * ∫ ω, (‖Θ s₂ ω‖ + σ) ^ 2 ∂P +
      α * Tsum * L ^ 2 * ∫ ω, ‖Θ (s₂ - τMix) ω - θStar‖ ^ 2 ∂P +
      (1 / (α * Tsum)) * ∫ ω, ‖Θ s₂ ω - Θ (s₂ - τMix) ω‖ ^ 2 ∂P +
      α * ∫ ω, ‖Θ (s₂ - τMix) ω - θStar‖ * (‖Θ (s₂ - τMix) ω‖ + 1) ∂P ≤
      154 * α * Tsum * L ^ 2 * σ ^ 2 := by
    have hα_mix : α * (19 * σ ^ 2) ≤ 19 * α * Tsum * L ^ 2 * σ ^ 2 := calc
      α * (19 * σ ^ 2) = 19 * α * σ ^ 2 * 1 := by ring
      _ ≤ 19 * α * σ ^ 2 * (Tsum * L ^ 2) := mul_le_mul_of_nonneg_left h1TL (by positivity)
      _ = 19 * α * Tsum * L ^ 2 * σ ^ 2 := by ring
    have ht2 : α * Tsum * L ^ 2 * ∫ ω, (‖Θ s₂ ω‖ + σ) ^ 2 ∂P ≤
        42 * α * Tsum * L ^ 2 * σ ^ 2 :=
      (mul_le_mul_of_nonneg_left hσ_bd (by positivity)).trans_eq (by ring)
    have ht3 : α * Tsum * L ^ 2 * ∫ ω, ‖Θ (s₂ - τMix) ω - θStar‖ ^ 2 ∂P ≤
        9 * α * Tsum * L ^ 2 * σ ^ 2 :=
      (mul_le_mul_of_nonneg_left hbd_s₂' (by positivity)).trans_eq (by ring)
    have ht5 := mul_le_mul_of_nonneg_left hmix_bd hα_pos.le
    linarith
  have hr_err : α * (α * Tsum) * L ^ 2 * ∫ ω, ‖Θ t ω - θStar‖ ^ 2 ∂P ≤
      9 * α ^ 2 * Tsum * L ^ 2 * σ ^ 2 :=
    (mul_le_mul_of_nonneg_left hbd_t (by positivity : 0 ≤ α * (α * Tsum) * L ^ 2)).trans_eq
      (by ring)
  have hop_tot : 4 * L ^ 2 * ∫ ω, ‖Θ s₂ ω - θStar‖ ^ 2 ∂P + 6 * L ^ 2 * σ ^ 2 ≤
      42 * Tsum * L ^ 2 * σ ^ 2 := calc
    4 * L ^ 2 * ∫ ω, ‖Θ s₂ ω - θStar‖ ^ 2 ∂P + 6 * L ^ 2 * σ ^ 2
        ≤ 4 * L ^ 2 * (9 * σ ^ 2) + 6 * L ^ 2 * σ ^ 2 := by gcongr
    _ = 42 * 1 * L ^ 2 * σ ^ 2 := by ring
    _ ≤ 42 * Tsum * L ^ 2 * σ ^ 2 := by gcongr
  have h2_cr : 2 * α * ((1 / (α * Tsum)) * ∫ ω, ‖Θ t ω - Θ (s₂ - τMix) ω‖ ^ 2 ∂P +
        α * Tsum * L ^ 2 * ∫ ω, (‖Θ s₂ ω‖ + σ) ^ 2 ∂P +
        α * Tsum * L ^ 2 * ∫ ω, ‖Θ (s₂ - τMix) ω - θStar‖ ^ 2 ∂P +
        (1 / (α * Tsum)) * ∫ ω, ‖Θ s₂ ω - Θ (s₂ - τMix) ω‖ ^ 2 ∂P +
        α * ∫ ω, ‖Θ (s₂ - τMix) ω - θStar‖ * (‖Θ (s₂ - τMix) ω‖ + 1) ∂P) ≤
      308 * α ^ 2 * Tsum * L ^ 2 * σ ^ 2 :=
    (mul_le_mul_of_nonneg_left hcross_tot (by linarith : 0 ≤ 2 * α)).trans_eq (by ring)
  have hhop : α ^ 2 * (4 * L ^ 2 * ∫ ω, ‖Θ s₂ ω - θStar‖ ^ 2 ∂P + 6 * L ^ 2 * σ ^ 2) ≤
      42 * α ^ 2 * Tsum * L ^ 2 * σ ^ 2 :=
    (mul_le_mul_of_nonneg_left hop_tot (sq_nonneg α)).trans_eq (by ring)
  have hquad' : ∫ ω, ‖Θ t ω - θStar + α • g (Θ s₂ ω) (o s₂ ω)‖ ^ 2 ∂P ≤
      (1 - 2 * α * μ) * ∫ ω, ‖Θ t ω - θStar‖ ^ 2 ∂P +
        (α * (α * Tsum) * L ^ 2 * ∫ ω, ‖Θ t ω - θStar‖ ^ 2 ∂P +
          α / (α * Tsum) * ∫ ω, ‖Θ t ω - Θ s₂ ω‖ ^ 2 ∂P +
          2 * α * ((1 / (α * Tsum)) * ∫ ω, ‖Θ t ω - Θ (s₂ - τMix) ω‖ ^ 2 ∂P +
            α * Tsum * L ^ 2 * ∫ ω, (‖Θ s₂ ω‖ + σ) ^ 2 ∂P +
            α * Tsum * L ^ 2 * ∫ ω, ‖Θ (s₂ - τMix) ω - θStar‖ ^ 2 ∂P +
            (1 / (α * Tsum)) * ∫ ω, ‖Θ s₂ ω - Θ (s₂ - τMix) ω‖ ^ 2 ∂P +
            α * ∫ ω, ‖Θ (s₂ - τMix) ω - θStar‖ * (‖Θ (s₂ - τMix) ω‖ + 1) ∂P) +
          α ^ 2 * (4 * L ^ 2 * ∫ ω, ‖Θ s₂ ω - θStar‖ ^ 2 ∂P + 6 * L ^ 2 * σ ^ 2)) := by
    calc ∫ ω, ‖Θ t ω - θStar + α • g (Θ s₂ ω) (o s₂ ω)‖ ^ 2 ∂P ≤ _ := hquad
      _ = _ := by ring
  have hnonneg : 0 ≤ α ^ 2 * Tsum * L ^ 2 * σ ^ 2 := by positivity
  change ∫ ω, ‖Θ (t + 1) ω - θStar‖ ^ 2 ∂P ≤
    (1 - 2 * α * μ) * ∫ ω, ‖Θ t ω - θStar‖ ^ 2 ∂P + 405 * α ^ 2 * L ^ 2 * Tsum * σ ^ 2
  simp_rw [hstep_eq]
  have horder : 405 * α ^ 2 * Tsum * L ^ 2 * σ ^ 2 = 405 * α ^ 2 * L ^ 2 * Tsum * σ ^ 2 := by ring
  linarith

/-- Repaired Theorem 3(C) (`thm:picky`, exogenous delay-gated Markovian SA):
under Assumptions 1–4 and deterministic gate `τ t ≤ τThresh`, `𝔼[‖θ_T - θStar‖²]` decays
exponentially in `delayGatedCount τ τThresh T` to `O(α L² (τMix + τThresh) σ² / μ)`. -/
theorem delayGated_markov_rate {Ω : Type*} [CompleteSpace E] {mΩ : MeasurableSpace Ω}
    [MeasurableSpace O] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {o : ℕ → Ω → O} {κ : Kernel O O} [IsMarkovKernel κ] (hMC : IsMarkovChain ℱ o κ P)
    {g : E → O → E} {L σ μ α : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hg_meas : ∀ θ : E, StronglyMeasurable (g θ)) {π : Measure O} [IsProbabilityMeasure π]
    {θ₀ θStar : E} (hroot : IsSARoot g π θStar) (hmono : IsStronglyMonotone g π θStar μ)
    {τMix τThresh : ℕ} (hMix : IsMixingTime g κ π α τMix)
    (hL : 1 ≤ L) (hσ : 1 ≤ σ) (hθ₀ : ‖θ₀‖ ≤ σ) (hstar : ‖θStar‖ ≤ σ) (hτMix : 1 ≤ τMix)
    (τ : ℕ → ℕ) (hα0 : 0 ≤ α) (hα : α ≤ min 1 μ / (160 * L ^ 2 * (τMix + τThresh)))
    (T : ℕ) :
    ∫ ω, ‖delayGatedSeq α τThresh g θ₀ τ (fun s => o s ω) T - θStar‖ ^ 2 ∂P ≤
      18 * σ ^ 2 * Real.exp (-2 * α * μ * (delayGatedCount τ τThresh T : ℝ)) +
        203 * α * L ^ 2 * (τMix + τThresh) * σ ^ 2 / μ := by
  let Θ : ℕ → Ω → E := fun m ω => delayGatedSeq α τThresh g θ₀ τ (fun s => o s ω) m
  have hμ_pos : 0 < μ := hmono.1; have hTsum_pos : (0 : ℝ) < τMix + τThresh := by positivity
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hzero : ∀ ω, ‖Θ T ω - θStar‖ ^ 2 = 0 := fun ω => by
      rw [Subsingleton.elim (Θ T ω) θStar, sub_self, norm_zero, zero_pow two_ne_zero]
    change ∫ ω, ‖Θ T ω - θStar‖ ^ 2 ∂P ≤ _
    simp_rw [hzero, integral_zero]; positivity
  · by_cases hα0' : α = 0
    · subst hα0'
      have hθ_eq : ∀ m ω, Θ m ω = θ₀ := fun m ω => by
        induction m with
        | zero => simp [Θ]
        | succ m ih =>
            dsimp only [Θ] at ih ⊢; rw [delayGatedSeq_succ]; split_ifs <;> [simp [ih]; exact ih]
      change ∫ ω, ‖Θ T ω - θStar‖ ^ 2 ∂P ≤ _
      simp_rw [hθ_eq T, integral_const]
      have hr0 : ‖θ₀ - θStar‖ ^ 2 ≤ 4 * σ ^ 2 := by
        have := norm_sub_le θ₀ θStar
        nlinarith [norm_nonneg (θ₀ - θStar), norm_nonneg θ₀, norm_nonneg θStar]
      simp only [smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
        mul_zero, zero_mul, Real.exp_zero, zero_div, add_zero]
      nlinarith [sq_nonneg σ]
    · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα0')
      have hΘ_adapt : ∀ m, StronglyMeasurable[ℱ m] (Θ m) := fun m =>
        stronglyMeasurable_delayGatedSeq hMC.adapted hg hg_meas α τThresh θ₀ τ m
      have hΘ_sq : ∀ m, Integrable (fun ω => ‖Θ m ω‖ ^ 2) P := fun m =>
        integrable_delayGatedSeq_norm_sq hMC.adapted hg hg_meas α τThresh θ₀ τ m
      have hdist_int : ∀ m, Integrable (fun ω => ‖Θ m ω - θStar‖ ^ 2) P := fun m =>
        delayAdaptive_integrable_sub_const_sq ((hΘ_adapt m).mono (ℱ.le m)) (hΘ_sq m) θStar
      let τ' := 2 * τThresh + τMix; let Tsum : ℝ := τMix + τThresh
      have h1τ : (1 : ℝ) ≤ τMix := Nat.one_le_cast.mpr hτMix
      have hTsum_p : 0 < Tsum := by dsimp [Tsum]; linarith
      have hL0 : L ≠ 0 := hg.1.ne'; have hT0 : Tsum ≠ 0 := hTsum_p.ne'
      have hα_le1 : α ≤ 1 / (160 * L ^ 2 * Tsum) :=
        hα.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))
      have hα_leμ : α ≤ μ / (160 * L ^ 2 * Tsum) :=
        hα.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity))
      have hαL2Tμ : α * L ^ 2 * Tsum ≤ μ / 160 := by
        have hpos : 0 < L ^ 2 * Tsum := by positivity
        have h1 := mul_le_mul_of_nonneg_right hα_leμ hpos.le
        rw [show μ / (160 * L ^ 2 * Tsum) * (L ^ 2 * Tsum) = μ / 160 by field_simp] at h1
        linarith
      have hμL : μ ≤ L := mu_le_L hmono hg hg_meas
      have h1T : 1 ≤ Tsum := by dsimp [Tsum]; linarith
      have hαμ_bd : α * μ ≤ 1 / 160 := by
        have hpos : 0 < L ^ 2 * Tsum := by positivity
        have h1 := mul_le_mul_of_nonneg_right hα_le1 hpos.le
        rw [show 1 / (160 * L ^ 2 * Tsum) * (L ^ 2 * Tsum) = 1 / 160 by field_simp] at h1
        have hμTL : μ ≤ L ^ 2 * Tsum := by nlinarith [sq_nonneg (L - 1)]
        nlinarith [hα_pos]
      have hbase := delayGated_base_bound (P := P) o hg hL hθ₀ hstar τ hα0 hα_le1 hτMix hdist_int
      have hunif : ∀ m : ℕ, ∫ ω, ‖Θ m ω - θStar‖ ^ 2 ∂P ≤ 9 * σ ^ 2 := fun m => by
        induction m using Nat.strong_induction_on with | ind m ih =>
          by_cases hm : m ≤ τ'
          · exact hbase m hm
          · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
            by_cases hτk : τ k ≤ τThresh
            · have hact := delayGated_active_step hMC hg hg_meas hroot hmono hMix hL hσ hstar
                hτMix hα_pos τ hΘ_adapt hΘ_sq hdist_int (by omega) hτk fun j _ hj => ih j (by omega)
              have hle := mul_le_mul_of_nonneg_left (ih k (Nat.lt_succ_self k))
                (by linarith : 0 ≤ 1 - 2 * α * μ)
              have h405 : 405 * α ^ 2 * L ^ 2 * Tsum * σ ^ 2 ≤ 18 * α * μ * σ ^ 2 := by
                calc 405 * α ^ 2 * L ^ 2 * Tsum * σ ^ 2
                    = 405 * α * (α * L ^ 2 * Tsum) * σ ^ 2 := by ring
                  _ ≤ 405 * α * (μ / 160) * σ ^ 2 := by gcongr
                  _ ≤ 18 * α * μ * σ ^ 2 := by
                      nlinarith [mul_nonneg hα_pos.le hμ_pos.le, sq_nonneg σ]
              linarith
            · have heq : Θ (k + 1) = Θ k := by
                ext ω; dsimp only [Θ]; rw [delayGatedSeq_succ]; simp only [hτk, ↓reduceIte]
              rw [heq]; exact ih k (Nat.lt_succ_self k)
      let Cfloor : ℝ := 203 * α * L ^ 2 * Tsum * σ ^ 2 / μ; let ρ : ℝ := 1 - 2 * α * μ
      have hpost : ∀ t : ℕ, ∫ ω, ‖Θ t ω - θStar‖ ^ 2 ∂P ≤
          ρ ^ (delayGatedCount τ τThresh t - delayGatedCount τ τThresh τ') *
            (9 * σ ^ 2) + Cfloor := by
        intro t; induction t with
        | zero => simp only [delayGatedCount_zero, Nat.zero_sub, pow_zero, one_mul]
                  have hCnn : 0 ≤ Cfloor := by positivity
                  exact (hunif 0).trans (by linarith)
        | succ t ih =>
            by_cases ht : t < τ'
            · have h2 : delayGatedCount τ τThresh (t + 1) ≤ delayGatedCount τ τThresh τ' := by
                rw [delayGatedCount_def, delayGatedCount_def]
                exact Finset.card_le_card
                  (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))
              rw [Nat.sub_eq_zero_of_le h2, pow_zero, one_mul]
              have hCnn : 0 ≤ Cfloor := by positivity
              exact (hunif (t + 1)).trans (by linarith)
            · by_cases hτt : τ t ≤ τThresh
              · have hle_cnt : delayGatedCount τ τThresh τ' ≤ delayGatedCount τ τThresh t := by
                  rw [delayGatedCount_def, delayGatedCount_def]
                  exact Finset.card_le_card
                    (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))
                have hcnt_eq : delayGatedCount τ τThresh (t + 1) - delayGatedCount τ τThresh τ' =
                    (delayGatedCount τ τThresh t - delayGatedCount τ τThresh τ') + 1 := by
                  rw [delayGatedCount_succ]; simp only [hτt, ↓reduceIte]; omega
                rw [hcnt_eq, pow_succ]
                have hact := delayGated_active_step hMC hg hg_meas hroot hmono hMix hL hσ hstar
                  hτMix hα_pos τ hΘ_adapt hΘ_sq hdist_int (by omega) hτt fun j _ _ => hunif j
                have h405 : 405 * α ^ 2 * L ^ 2 * Tsum * σ ^ 2 ≤ (2 * α * μ) * Cfloor := by
                  have h406 : (2 * α * μ) * Cfloor = 406 * α ^ 2 * L ^ 2 * Tsum * σ ^ 2 := by
                    dsimp [Cfloor]; field_simp; ring
                  rw [h406]; linarith [show 0 ≤ α ^ 2 * L ^ 2 * Tsum * σ ^ 2 by positivity]
                have h1 := hact.trans (add_le_add
                  (mul_le_mul_of_nonneg_left ih (by linarith)) h405)
                have heq_f : ρ * (ρ ^ (delayGatedCount τ τThresh t - delayGatedCount τ τThresh τ') *
                      (9 * σ ^ 2) + Cfloor) + 2 * α * μ * Cfloor =
                    ρ ^ (delayGatedCount τ τThresh t - delayGatedCount τ τThresh τ') * ρ *
                      (9 * σ ^ 2) + Cfloor := by dsimp [ρ]; ring
                linarith
              · have heq : Θ (t + 1) = Θ t := by
                  ext ω; dsimp only [Θ]; rw [delayGatedSeq_succ]; simp only [hτt, ↓reduceIte]
                rw [heq, delayGatedCount_succ]; simp only [hτt, ↓reduceIte, add_zero]; exact ih
      have hexp_post :
          ρ ^ (delayGatedCount τ τThresh T - delayGatedCount τ τThresh τ') * (9 * σ ^ 2) ≤
            18 * σ ^ 2 * Real.exp (-2 * α * μ * (delayGatedCount τ τThresh T : ℝ)) := by
        have hk_post := one_add_pow_le_exp (x := -(2 * α * μ)) (by linarith)
          (delayGatedCount τ τThresh T - delayGatedCount τ τThresh τ')
        have hcnt_le := delayGatedCount_le τ τThresh τ'
        have hdiff_ge : (delayGatedCount τ τThresh T : ℝ) - (τ' : ℝ) ≤
            ((delayGatedCount τ τThresh T - delayGatedCount τ τThresh τ' : ℕ) : ℝ) := by
          rcases le_total (delayGatedCount τ τThresh τ') (delayGatedCount τ τThresh T) with h | h
          · rw [Nat.cast_sub h]; exact sub_le_sub_left (Nat.cast_le.mpr hcnt_le) _
          · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
            have : (delayGatedCount τ τThresh T : ℝ) ≤ τ' := Nat.cast_le.mpr (h.trans hcnt_le)
            linarith
        have hexp1 : Real.exp (-(2 * α * μ) *
              ((delayGatedCount τ τThresh T - delayGatedCount τ τThresh τ' : ℕ) : ℝ)) ≤
            Real.exp (2 * α * μ * τ') *
              Real.exp (-2 * α * μ * (delayGatedCount τ τThresh T : ℝ)) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have := mul_le_mul_of_nonneg_left hdiff_ge (show 0 ≤ 2 * α * μ by positivity); linarith
        have hαμT : α * μ * Tsum ≤ 1 / 160 := calc
          α * μ * Tsum ≤ (μ / (160 * L ^ 2 * Tsum)) * μ * Tsum := by gcongr
          _ = (μ / L) ^ 2 / 160 := by field_simp
          _ ≤ 1 ^ 2 / 160 := by gcongr; exact (div_le_one hg.1).mpr hμL
          _ = 1 / 160 := by norm_num
        have h2τ' : 2 * α * μ * (τ' : ℝ) ≤ 1 / 4 := by
          have hτ'_bd : (τ' : ℝ) ≤ 2 * Tsum := by dsimp [τ', Tsum]; push_cast; linarith
          calc 2 * α * μ * (τ' : ℝ) ≤ 2 * α * μ * (2 * Tsum) := by gcongr
            _ = 4 * (α * μ * Tsum) := by ring
            _ ≤ 4 * (1 / 160) := by gcongr
            _ ≤ 1 / 4 := by norm_num
        have hexp2 : Real.exp (2 * α * μ * τ') ≤ 2 := calc
          Real.exp (2 * α * μ * τ') ≤ Real.exp (1 / 4) := Real.exp_le_exp.mpr h2τ'
          _ ≤ (1 - (1 / 4 : ℝ))⁻¹ := exp_le_inv_one_sub (by norm_num)
          _ ≤ 2 := by norm_num
        have hρ_eq : ρ = 1 + -(2 * α * μ) := by dsimp [ρ]; ring
        have hpow_le : ρ ^ (delayGatedCount τ τThresh T - delayGatedCount τ τThresh τ') ≤
            2 * Real.exp (-2 * α * μ * (delayGatedCount τ τThresh T : ℝ)) :=
          (hρ_eq ▸ hk_post).trans
            (hexp1.trans (mul_le_mul_of_nonneg_right hexp2 (Real.exp_pos _).le))
        calc ρ ^ (delayGatedCount τ τThresh T - delayGatedCount τ τThresh τ') * (9 * σ ^ 2)
            ≤ (2 * Real.exp (-2 * α * μ * (delayGatedCount τ τThresh T : ℝ))) * (9 * σ ^ 2) :=
              mul_le_mul_of_nonneg_right hpow_le (by positivity)
          _ = _ := by ring
      exact (hpost T).trans (by gcongr)

/-- Unnormalized exogenous delay-gated Markovian SA convergence rate (Theorem 3C) without
Appendix A side conditions `1 ≤ L`, `1 ≤ σ`, `‖θ₀‖ ≤ σ`, `‖θStar‖ ≤ σ`, or `1 ≤ τMix`, stated via
`L₀ = max L 1`, `σ₀ = max σ (max 1 (max ‖θ₀‖ ‖θStar‖))`, and `τMix₀ = max τMix 1`. -/
theorem delayGated_markov_rate_unnormalized {Ω : Type*} [CompleteSpace E] {mΩ : MeasurableSpace Ω}
    [MeasurableSpace O] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {o : ℕ → Ω → O} {κ : Kernel O O} [IsMarkovKernel κ] (hMC : IsMarkovChain ℱ o κ P)
    {g : E → O → E} {L σ μ α : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hg_meas : ∀ θ : E, StronglyMeasurable (g θ)) {π : Measure O} [IsProbabilityMeasure π]
    (θ₀ θStar : E) (hroot : IsSARoot g π θStar) (hmono : IsStronglyMonotone g π θStar μ)
    {τMix τThresh : ℕ} (hMix : IsMixingTime g κ π α τMix) (τ : ℕ → ℕ)
    (hα0 : 0 ≤ α) (hα : α ≤ min 1 μ / (160 * (max L 1) ^ 2 * ((max τMix 1 : ℕ) + τThresh)))
    (T : ℕ) :
    let L₀ := max L 1
    let σ₀ := max σ (max 1 (max ‖θ₀‖ ‖θStar‖))
    let τMix₀ := max τMix 1
    ∫ ω, ‖delayGatedSeq α τThresh g θ₀ τ (fun s => o s ω) T - θStar‖ ^ 2 ∂P ≤
      18 * σ₀ ^ 2 * Real.exp (-2 * α * μ * (delayGatedCount τ τThresh T : ℝ)) +
        203 * α * L₀ ^ 2 * (τMix₀ + τThresh) * σ₀ ^ 2 / μ :=
  delayGated_markov_rate hMC (hg.mono (le_max_left L 1) (le_max_left σ _)) hg_meas hroot hmono
    (hMix.mono (le_max_left τMix 1)) (le_max_right L 1)
    ((le_max_left 1 _).trans (le_max_right σ _))
    ((le_max_left _ _).trans ((le_max_right 1 _).trans (le_max_right σ _)))
    ((le_max_right _ _).trans ((le_max_right 1 _).trans (le_max_right σ _)))
    (le_max_right τMix 1) τ hα0 hα T

end RepairedTheorem3

end Papers.arxiv_2402_11800
