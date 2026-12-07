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

public import Papers.arxiv_2402_11800.TimeVaryingDelay

/-!
# Time-Varying Delayed Stochastic Approximation: Uniform Boundedness and Convergence Rates

Complete finite-time convergence rate theorem (`thm2`, `eq:boundVanNoAlpha`) and inductive
uniform boundedness lemmas (`th:baseCaseBounded`, `th:thm2_l3`) for stochastic approximation
with bounded time-varying delays under Markovian sampling (`arXiv:2402.11800v3`, Section 4 and
Appendix B.2):

1. `tv_step_dist_sq_le` (`eq:mainRecSec5`, `eqmaindelayedApp`): one-step MSE recursion combining
   `tv_dist_sq_succ` and `expect_tvJ1_le`, `expect_tvJ2_le`, `expect_neg_tvJ3_le`.
2. `tv_baseCase_dist_sq_le_of_step` (`th:baseCaseBounded`) and `tv_baseCase_dist_sq_le`:
   base-case bound `𝔼[r_t²] ≤ 9 σ²` for `0 ≤ t ≤ 2 τMax + τMix`.
3. `tv_uniform_dist_sq_le` (`th:thm2_l3`): inductive uniform iterate bound `𝔼[r_t²] ≤ 9 σ²`
   for all `t ≥ 0` under `α ≤ μ / (320 L² max{τMix, τMax})`.
4. `tv_convergence_rate` (`thm2`) and `tv_convergence_rate_at_stepsize` (`eq:boundVanNoAlpha`):
   finite-time convergence rate for all `T ≥ 3 max{τMix, τMax}`.

## Source correspondence

* `main.tex` (`arXiv:2402.11800v3`):
  * `\label{eq:mainRecSec5}`, `\label{eqmaindelayedApp}`: `tv_step_dist_sq_le`.
  * `\label{th:baseCaseBounded}`: `tv_baseCase_dist_sq_le_of_step`, `tv_baseCase_dist_sq_le`.
  * `\label{th:thm2_l3}`: `tv_uniform_dist_sq_le`.
  * `\label{thm2}`, `\label{eq:boundVanNoAlpha}`: `tv_convergence_rate`,
    `tv_convergence_rate_at_stepsize`.

## Formalization Notes

Appendix A's WLOG assumption `μ < 1` is not scale-invariant; using an `L`-weighted Young
inequality in `tv_baseCase_dist_sq_le` avoids needing `μ < 1` or `1 ≤ C` bounds on `μ` in
`tv_uniform_dist_sq_le` and `tv_convergence_rate`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Set TauCeti TauCeti.Probability
open scoped BigOperators NNReal ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2402_11800

section Helpers

private lemma delayed_rec_base_bound {V : ℕ → ℝ} (hV_nn : ∀ t, 0 ≤ V t) {p q β : ℝ}
    (hp : 1 ≤ p) (hq : 0 ≤ q) (hβ : 0 ≤ β) {τ : ℕ → ℕ}
    (hrec : ∀ t, V (t + 1) ≤ p * V t + q * V (t - τ t) + β) :
    ∀ t : ℕ, V t ≤ (p + q) ^ t * V 0 + (t : ℝ) * (p + q) ^ t * β := by
  let ρ := p + q
  have hρ : 1 ≤ ρ := by dsimp [ρ]; linarith
  have hρ0 : 0 ≤ ρ := by linarith
  let eps : ℕ → ℝ := Nat.rec 0 (fun _ r => ρ * r + β)
  have heps_nn : ∀ t, 0 ≤ eps t := fun t => by
    induction t with
    | zero => exact le_rfl
    | succ t ih => exact add_nonneg (mul_nonneg hρ0 ih) hβ
  have heps_mono : Monotone eps := monotone_nat_of_le_succ fun t => by
    change eps t ≤ ρ * eps t + β
    nlinarith [heps_nn t]
  have hV_le : ∀ t, V t ≤ ρ ^ t * V 0 + eps t := fun t => by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      cases t with
      | zero => simp [eps]
      | succ k =>
        have hk := ih k (Nat.lt_succ_self k)
        have hd0 := ih (k - τ k) (Nat.lt_succ_of_le (Nat.sub_le k (τ k)))
        have hpow_le : ρ ^ (k - τ k) ≤ ρ ^ k :=
          pow_le_pow_right₀ hρ (Nat.sub_le k (τ k))
        have heps_le : eps (k - τ k) ≤ eps k := heps_mono (Nat.sub_le k (τ k))
        have hd : V (k - τ k) ≤ ρ ^ k * V 0 + eps k := by
          have := mul_le_mul_of_nonneg_right hpow_le (hV_nn 0)
          linarith
        have h1 : p * V k ≤ p * (ρ ^ k * V 0 + eps k) :=
          mul_le_mul_of_nonneg_left hk (by linarith)
        have h2 : q * V (k - τ k) ≤ q * (ρ ^ k * V 0 + eps k) :=
          mul_le_mul_of_nonneg_left hd hq
        have heq : p * (ρ ^ k * V 0 + eps k) + q * (ρ ^ k * V 0 + eps k) + β =
            ρ ^ (k + 1) * V 0 + eps (k + 1) := by
          change p * (ρ ^ k * V 0 + eps k) + q * (ρ ^ k * V 0 + eps k) + β =
            ρ ^ (k + 1) * V 0 + (ρ * eps k + β)
          dsimp [ρ]; rw [pow_succ]; ring
        linarith [hrec k]
  have heps_le : ∀ t, eps t ≤ (t : ℝ) * ρ ^ t * β := fun t => by
    induction t with
    | zero => simp [eps]
    | succ t ih =>
      change ρ * eps t + β ≤ ((t + 1 : ℕ) : ℝ) * ρ ^ (t + 1) * β
      have hpow1 : 1 ≤ ρ ^ (t + 1) := one_le_pow₀ hρ
      have h1 : ρ * eps t ≤ ρ * ((t : ℝ) * ρ ^ t * β) := mul_le_mul_of_nonneg_left ih hρ0
      have h2 : β ≤ ρ ^ (t + 1) * β := le_mul_of_one_le_left hβ hpow1
      have heq : ρ * ((t : ℝ) * ρ ^ t * β) + ρ ^ (t + 1) * β =
          ((t + 1 : ℕ) : ℝ) * ρ ^ (t + 1) * β := by
        push_cast; rw [pow_succ]; ring
      linarith
  exact fun t => by
    have hV := hV_le t
    have heps := heps_le t
    dsimp [ρ] at hV heps
    linarith

private lemma affine_contraction_iter {V : ℕ → ℝ} {ρ Δ F : ℝ} (hρ0 : 0 ≤ ρ) (hF : 0 ≤ F)
    (hstep : ∀ k, V (k + 1) ≤ ρ * V k + Δ) (hfixed : ρ * F + Δ ≤ F) :
    ∀ k : ℕ, V k ≤ ρ ^ k * V 0 + F := fun k => by
  induction k with
  | zero => simp [hF]
  | succ k ih =>
    have h1 := mul_le_mul_of_nonneg_left ih hρ0
    have h2 : ρ * (ρ ^ k * V 0 + F) + Δ = ρ ^ (k + 1) * V 0 + (ρ * F + Δ) := by
      rw [pow_succ]; ring
    linarith [hstep k]

end Helpers

section StepAndBase

variable {E Ω O : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} [MeasurableSpace O]

/-- Combined post-horizon MSE recursion (`eq:mainRecSec5`, `eqmaindelayedApp`) for
`t ≥ 2 * τMax + τMix` with explicit valid constant `144`. -/
theorem tv_step_dist_sq_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} {κ : Kernel O O} [IsMarkovKernel κ]
    (hMC : IsMarkovChain ℱ o κ P) (α : ℝ) (hα : 0 ≤ α) {g : E → O → E} {L σ : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    {π : Measure O} [IsProbabilityMeasure π] {τMix : ℕ} (hMix : IsMixingTime g κ π α τMix)
    {θ₀ θStar : E} {μ : ℝ} (hroot : IsSARoot g π θStar)
    (hmono : IsStronglyMonotone g π θStar μ) (hL : 1 ≤ L) (hσ : 1 ≤ σ)
    (hstar : ‖θStar‖ ≤ σ) (hτMix : 1 ≤ τMix) {τ : ℕ → ℕ} {τMax : ℕ}
    (hτ : IsBoundedDelay τ τMax) {t : ℕ} (ht : 2 * τMax + τMix ≤ t) :
    ∫ ω, ‖timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) (t + 1) - θStar‖ ^ 2 ∂P ≤
      (1 - 2 * α * μ) *
          ∫ ω, ‖timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) t - θStar‖ ^ 2 ∂P +
        144 * α ^ 2 * L ^ 2 * ((τMix : ℝ) + (τMax : ℝ)) *
          (tvWindowSup P α g θ₀ θStar τ o τMax τMix t + σ ^ 2) := by
  by_cases hα0 : α = 0
  · subst hα0
    have heq : ∀ ω, ‖timeVaryingDelaySeq 0 g θ₀ τ (fun k => o k ω) (t + 1) - θStar‖ ^ 2 =
        ‖timeVaryingDelaySeq 0 g θ₀ τ (fun k => o k ω) t - θStar‖ ^ 2 := fun ω => by
      simp [timeVaryingDelaySeq_succ]
    simp_rw [heq]; simp
  · have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
    have h1 := integrable_tvJ1 (P := P) hMC.adapted α hg hg_meas θ₀ θStar τ t
    have h2 := (integrable_tvJ2 (P := P) hMC.adapted α hg hg_meas θ₀ τ t).const_mul (α ^ 2)
    have h3 : Integrable (fun ω => 2 * α * (-tvJ3 α g θ₀ θStar τ (fun k => o k ω) t)) P :=
      (integrable_tvJ3 (P := P) hMC.adapted α hg hg_meas θ₀ θStar τ t).neg.const_mul (2 * α)
    have hsucc := (integrable_timeVaryingDelaySeq_dist_sq (P := P)
      hMC.adapted α hg hg_meas θ₀ θStar τ (t + 1))
    have hm := (integral_mono hsucc (h1.add (h2.add h3)) fun ω => by
      simp only [Pi.add_apply]
      rw [tv_dist_sq_succ]; ring_nf; exact le_rfl).trans_eq (by
        rw [integral_add' h1 (h2.add h3), integral_add' h2 h3, integral_const_mul,
          integral_const_mul])
    have hj1 := expect_tvJ1_le (θ₀ := θ₀) hMC α hα_pos hg hg_meas hMix hroot hmono hL hσ hstar
      hτMix hτ ht
    have hj2 := mul_le_mul_of_nonneg_left
      (expect_tvJ2_le (P := P) hMC.adapted α hg hg_meas (θ₀ := θ₀) hstar hτ τMix t) (sq_nonneg α)
    have hj3 := mul_le_mul_of_nonneg_left
      (expect_neg_tvJ3_le (θ₀ := θ₀) hMC α hα_pos hg hg_meas hMix hL hσ hstar hτMix hτ ht)
      (by linarith : 0 ≤ 2 * α)
    let r2 := tvWindowSup P α g θ₀ θStar τ o τMax τMix t
    have hr2_nn : 0 ≤ r2 := tvWindowSup_nonneg P α g θ₀ θStar τ o τMax τMix t
    have hτMix_r : (1 : ℝ) ≤ (τMix : ℝ) := Nat.one_le_cast.mpr hτMix
    have hτMax_r : (0 : ℝ) ≤ (τMax : ℝ) := Nat.cast_nonneg τMax
    have hc1 : 28 * (τMix : ℝ) + 16 + 80 * ((τMix : ℝ) + (τMax : ℝ)) ≤
        144 * ((τMix : ℝ) + (τMax : ℝ)) := by linarith
    have hc2 : 40 * (τMix : ℝ) + 24 + 80 * ((τMix : ℝ) + (τMax : ℝ)) ≤
        144 * ((τMix : ℝ) + (τMax : ℝ)) := by linarith
    have hc_r : (28 * (τMix : ℝ) + 16 + 80 * ((τMix : ℝ) + (τMax : ℝ))) * r2 ≤
        144 * ((τMix : ℝ) + (τMax : ℝ)) * r2 := mul_le_mul_of_nonneg_right hc1 hr2_nn
    have hc_s : (40 * (τMix : ℝ) + 24 + 80 * ((τMix : ℝ) + (τMax : ℝ))) * σ ^ 2 ≤
        144 * ((τMix : ℝ) + (τMax : ℝ)) * σ ^ 2 :=
      mul_le_mul_of_nonneg_right hc2 (sq_nonneg σ)
    have htot := mul_le_mul_of_nonneg_left (add_le_add hc_r hc_s)
      (by positivity : 0 ≤ α ^ 2 * L ^ 2)
    dsimp only [r2] at hj1 hj2 hj3 htot
    linarith [hm, hj1, hj2, hj3, htot]

omit [CompleteSpace E] in
/-- Base-case uniform bound (`th:baseCaseBounded`): under `α ≤ 1 / (24 L² τ')` where
`τ' = 2 τMax + τMix`, `𝔼[‖θ_t - θStar‖²] ≤ 9 σ²` for all `0 ≤ t ≤ τ'`. -/
theorem tv_baseCase_dist_sq_le_of_step {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} (ho : Adapted ℱ o) {α : ℝ} {g : E → O → E}
    {L σ : ℝ} (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    {θ₀ θStar : E} (hL : 1 ≤ L) (hθ₀ : ‖θ₀‖ ≤ σ) (hstar : ‖θStar‖ ≤ σ)
    {τMix : ℕ} (hτMix : 1 ≤ τMix) {τ : ℕ → ℕ} {τMax : ℕ}
    (hα0 : 0 ≤ α) (hstep : α ≤ 1 / (24 * L ^ 2 * (2 * τMax + τMix : ℝ)))
    {t : ℕ} (ht : t ≤ 2 * τMax + τMix) :
    ∫ ω, ‖timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) t - θStar‖ ^ 2 ∂P ≤ 9 * σ ^ 2 := by
  let τ' : ℕ := 2 * τMax + τMix
  have hτ'_pos : (1 : ℝ) ≤ (τ' : ℝ) := by
    dsimp [τ']; exact Nat.one_le_cast.mpr (by omega)
  have hτ'_cast : (τ' : ℝ) = (2 * ↑τMax + ↑τMix : ℝ) := by dsimp [τ']; push_cast; ring
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hα_le1 : α ≤ 1 := hstep.trans (by
    rw [div_le_one (by positivity)]
    nlinarith)
  let V : ℕ → ℝ := fun k =>
    ∫ ω, ‖timeVaryingDelaySeq α g θ₀ τ (fun m => o m ω) k - θStar‖ ^ 2 ∂P
  have hV_nn : ∀ k, 0 ≤ V k := fun k => integral_nonneg fun _ => sq_nonneg _
  have hrec : ∀ k, V (k + 1) ≤
      (1 + α) * V k + (8 * α * L ^ 2) * V (k - τ k) + 12 * α * L ^ 2 * σ ^ 2 := fun k => by
    let θ := fun j ω => timeVaryingDelaySeq α g θ₀ τ (fun m => o m ω) j
    have hk_int := integrable_timeVaryingDelaySeq_dist_sq (P := P) ho α hg hg_meas θ₀ θStar τ k
    have hd_int := integrable_timeVaryingDelaySeq_dist_sq (P := P)
      ho α hg hg_meas θ₀ θStar τ (k - τ k)
    have hm := integral_mono (integrable_timeVaryingDelaySeq_dist_sq (P := P)
        ho α hg hg_meas θ₀ θStar τ (k + 1))
      (((hk_int.const_mul (1 + α)).add (hd_int.const_mul (8 * α * L ^ 2))).add
        (integrable_const (12 * α * L ^ 2 * σ ^ 2))) fun ω => by
      simp only [Pi.add_apply]
      have hsucc : θ (k + 1) ω - θStar =
          (θ k ω - θStar) + α • g (θ (k - τ k) ω) (o (k - τ k) ω) := by
        dsimp [θ]; rw [timeVaryingDelaySeq_succ]; abel
      have hnorm : ‖θ (k + 1) ω - θStar‖ ^ 2 =
          ‖θ k ω - θStar‖ ^ 2 +
            2 * α * ⟪θ k ω - θStar, g (θ (k - τ k) ω) (o (k - τ k) ω)⟫_ℝ +
            α ^ 2 * ‖g (θ (k - τ k) ω) (o (k - τ k) ω)‖ ^ 2 := by
        rw [hsucc, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
          sq_abs]; ring
      have hin : 2 * ⟪θ k ω - θStar, g (θ (k - τ k) ω) (o (k - τ k) ω)⟫_ℝ ≤
          ‖θ k ω - θStar‖ ^ 2 + ‖g (θ (k - τ k) ω) (o (k - τ k) ω)‖ ^ 2 := by
        have hcs := (le_abs_self _).trans (abs_real_inner_le_norm (θ k ω - θStar)
          (g (θ (k - τ k) ω) (o (k - τ k) ω)))
        nlinarith [sq_nonneg (‖θ k ω - θStar‖ - ‖g (θ (k - τ k) ω) (o (k - τ k) ω)‖)]
      have hαsq : α ^ 2 ≤ α := by nlinarith
      have hgn : ‖g (θ (k - τ k) ω) (o (k - τ k) ω)‖ ^ 2 ≤
          4 * L ^ 2 * ‖θ (k - τ k) ω - θStar‖ ^ 2 + 6 * L ^ 2 * σ ^ 2 :=
        norm_op_sq_le_sub hg hstar _ _
      have hg0 : 0 ≤ ‖g (θ (k - τ k) ω) (o (k - τ k) ω)‖ ^ 2 := sq_nonneg _
      nlinarith
    rw [integral_add' ((hk_int.const_mul _).add (hd_int.const_mul _)) (integrable_const _),
      integral_add' (hk_int.const_mul _) (hd_int.const_mul _), integral_const_mul,
      integral_const_mul, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, one_mul] at hm
    exact hm
  have hbase := delayed_rec_base_bound hV_nn (by linarith) (by positivity) (by positivity) hrec t
  have hρ_le : 1 + α + 8 * α * L ^ 2 ≤ 1 + 9 * α * L ^ 2 := by nlinarith
  have hpow_le : (1 + α + 8 * α * L ^ 2) ^ t ≤ 2 := by
    calc (1 + α + 8 * α * L ^ 2) ^ t
        ≤ (1 + 9 * α * L ^ 2) ^ t := pow_le_pow_left₀ (by positivity) hρ_le t
      _ ≤ (1 + 9 * α * L ^ 2) ^ τ' :=
          pow_le_pow_right₀ (by nlinarith [mul_nonneg hα0 (sq_nonneg L)]) ht
      _ ≤ Real.exp (9 * α * L ^ 2 * (τ' : ℝ)) := one_add_pow_le_exp (by positivity) τ'
      _ ≤ Real.exp (3 / 8 : ℝ) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 := mul_le_mul_of_nonneg_right hstep (by positivity : 0 ≤ 9 * L ^ 2 * (τ' : ℝ))
          have hL0 : L ≠ 0 := hg.1.ne'; have hT0 : (τ' : ℝ) ≠ 0 := by positivity
          have heq : 1 / (24 * L ^ 2 * (τ' : ℝ)) * (9 * L ^ 2 * (τ' : ℝ)) = 3 / 8 := by
            field_simp; norm_num
          have hτ'_cast : (τ' : ℝ) = (2 * ↑τMax + ↑τMix : ℝ) := by dsimp [τ']; push_cast; ring
          rw [← hτ'_cast] at h1
          linarith
      _ ≤ (1 - (3 / 8 : ℝ))⁻¹ := exp_le_inv_one_sub (by norm_num)
      _ ≤ 2 := by norm_num
  have hV0 : V 0 ≤ 4 * σ ^ 2 := by
    simp only [V, timeVaryingDelaySeq_zero, integral_const, Measure.real_def, measure_univ,
      ENNReal.toReal_one, smul_eq_mul, one_mul]
    have h2 : ‖θ₀ - θStar‖ ^ 2 ≤ 2 * ‖θ₀‖ ^ 2 + 2 * ‖θStar‖ ^ 2 := by
      have htri := norm_sub_le θ₀ θStar
      nlinarith [norm_nonneg (θ₀ - θStar), norm_nonneg θ₀, norm_nonneg θStar,
        sq_nonneg (‖θ₀‖ - ‖θStar‖)]
    nlinarith [norm_nonneg θ₀, norm_nonneg θStar]
  have h24 : 24 * α * L ^ 2 * (τ' : ℝ) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hstep (by positivity : 0 ≤ 24 * L ^ 2 * (τ' : ℝ))
    have hL0 : L ≠ 0 := hg.1.ne'; have hT0 : (τ' : ℝ) ≠ 0 := by positivity
    have heq : 1 / (24 * L ^ 2 * (τ' : ℝ)) * (24 * L ^ 2 * (τ' : ℝ)) = 1 := by field_simp
    have hτ'_cast : (τ' : ℝ) = (2 * ↑τMax + ↑τMix : ℝ) := by dsimp [τ']; push_cast; ring
    rw [← hτ'_cast] at h1
    linarith
  have ht_r : (t : ℝ) ≤ (τ' : ℝ) := Nat.cast_le.mpr ht
  have hterm1 : (1 + α + 8 * α * L ^ 2) ^ t * V 0 ≤ 8 * σ ^ 2 := by nlinarith [hV_nn 0]
  have hterm2 : (t : ℝ) * (1 + α + 8 * α * L ^ 2) ^ t * (12 * α * L ^ 2 * σ ^ 2) ≤ σ ^ 2 := by
    have hpow0 : 0 ≤ (1 + α + 8 * α * L ^ 2) ^ t := by positivity
    calc (t : ℝ) * (1 + α + 8 * α * L ^ 2) ^ t * (12 * α * L ^ 2 * σ ^ 2)
        ≤ (τ' : ℝ) * 2 * (12 * α * L ^ 2 * σ ^ 2) := by gcongr
      _ = (24 * α * L ^ 2 * (τ' : ℝ)) * σ ^ 2 := by ring
      _ ≤ 1 * σ ^ 2 := by gcongr
      _ = σ ^ 2 := one_mul _
  linarith

omit [CompleteSpace E] in
/-- Scale-invariant base-case bound without needing `μ < 1`: under `α ≤ 1 / (36 L τ')` where
`τ' = 2 τMax + τMix`, `𝔼[‖θ_t - θStar‖²] ≤ 9 σ²` for all `0 ≤ t ≤ τ'`. -/
theorem tv_baseCase_dist_sq_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} (ho : Adapted ℱ o) {α : ℝ} {g : E → O → E}
    {L σ : ℝ} (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    {θ₀ θStar : E} (hL : 1 ≤ L) (hθ₀ : ‖θ₀‖ ≤ σ) (hstar : ‖θStar‖ ≤ σ)
    {τMix : ℕ} (hτMix : 1 ≤ τMix) {τ : ℕ → ℕ} {τMax : ℕ}
    (hα0 : 0 ≤ α) (hstep : α ≤ 1 / (36 * L * (2 * τMax + τMix : ℝ)))
    {t : ℕ} (ht : t ≤ 2 * τMax + τMix) :
    ∫ ω, ‖timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) t - θStar‖ ^ 2 ∂P ≤ 9 * σ ^ 2 := by
  let τ' : ℕ := 2 * τMax + τMix
  have hτ'_pos : (1 : ℝ) ≤ (τ' : ℝ) := by
    dsimp [τ']; exact Nat.one_le_cast.mpr (by omega)
  have hτ'_cast : (τ' : ℝ) = (2 * ↑τMax + ↑τMix : ℝ) := by dsimp [τ']; push_cast; ring
  have hαL_le : α ≤ 1 / L := by
    refine hstep.trans (one_div_le_one_div_of_le hg.1 ?_)
    rw [← hτ'_cast]
    nlinarith [hg.1]
  have hα_sq_div : α ^ 2 ≤ α / L := by
    calc α ^ 2 = α * α := sq α
      _ ≤ α * (1 / L) := mul_le_mul_of_nonneg_left hαL_le hα0
      _ = α / L := mul_one_div α L
  let V : ℕ → ℝ := fun k =>
    ∫ ω, ‖timeVaryingDelaySeq α g θ₀ τ (fun m => o m ω) k - θStar‖ ^ 2 ∂P
  have hV_nn : ∀ k, 0 ≤ V k := fun k => integral_nonneg fun _ => sq_nonneg _
  have hrec : ∀ k, V (k + 1) ≤
      (1 + α * L) * V k + (8 * α * L) * V (k - τ k) + 12 * α * L * σ ^ 2 := fun k => by
    let θ := fun j ω => timeVaryingDelaySeq α g θ₀ τ (fun m => o m ω) j
    have hk_int := integrable_timeVaryingDelaySeq_dist_sq (P := P) ho α hg hg_meas θ₀ θStar τ k
    have hd_int := integrable_timeVaryingDelaySeq_dist_sq (P := P)
      ho α hg hg_meas θ₀ θStar τ (k - τ k)
    have hm := integral_mono (integrable_timeVaryingDelaySeq_dist_sq (P := P)
        ho α hg hg_meas θ₀ θStar τ (k + 1))
      (((hk_int.const_mul (1 + α * L)).add (hd_int.const_mul (8 * α * L))).add
        (integrable_const (12 * α * L * σ ^ 2))) fun ω => by
      simp only [Pi.add_apply]
      have hsucc : θ (k + 1) ω - θStar =
          (θ k ω - θStar) + α • g (θ (k - τ k) ω) (o (k - τ k) ω) := by
        dsimp [θ]; rw [timeVaryingDelaySeq_succ]; abel
      have hnorm : ‖θ (k + 1) ω - θStar‖ ^ 2 =
          ‖θ k ω - θStar‖ ^ 2 +
            2 * α * ⟪θ k ω - θStar, g (θ (k - τ k) ω) (o (k - τ k) ω)⟫_ℝ +
            α ^ 2 * ‖g (θ (k - τ k) ω) (o (k - τ k) ω)‖ ^ 2 := by
        rw [hsucc, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
          sq_abs]; ring
      have hin : 2 * ⟪θ k ω - θStar, g (θ (k - τ k) ω) (o (k - τ k) ω)⟫_ℝ ≤
          L * ‖θ k ω - θStar‖ ^ 2 + ‖g (θ (k - τ k) ω) (o (k - τ k) ω)‖ ^ 2 / L := by
        have hcs := (le_abs_self _).trans (abs_real_inner_le_norm (θ k ω - θStar)
          (g (θ (k - τ k) ω) (o (k - τ k) ω)))
        have hy := young_weighted (a := ‖θ k ω - θStar‖)
          (b := ‖g (θ (k - τ k) ω) (o (k - τ k) ω)‖) hg.1
        linarith
      have hgn : ‖g (θ (k - τ k) ω) (o (k - τ k) ω)‖ ^ 2 ≤
          4 * L ^ 2 * ‖θ (k - τ k) ω - θStar‖ ^ 2 + 6 * L ^ 2 * σ ^ 2 :=
        norm_op_sq_le_sub hg hstar _ _
      have hL0 : L ≠ 0 := hg.1.ne'
      have hg_div : (2 * (α / L)) * ‖g (θ (k - τ k) ω) (o (k - τ k) ω)‖ ^ 2 ≤
          8 * α * L * ‖θ (k - τ k) ω - θStar‖ ^ 2 + 12 * α * L * σ ^ 2 := by
        calc (2 * (α / L)) * ‖g (θ (k - τ k) ω) (o (k - τ k) ω)‖ ^ 2
            ≤ (2 * (α / L)) * (4 * L ^ 2 * ‖θ (k - τ k) ω - θStar‖ ^ 2 + 6 * L ^ 2 * σ ^ 2) := by
              gcongr
          _ = 8 * α * L * ‖θ (k - τ k) ω - θStar‖ ^ 2 + 12 * α * L * σ ^ 2 := by
              field_simp; ring
      have h1 : α ^ 2 * ‖g (θ (k - τ k) ω) (o (k - τ k) ω)‖ ^ 2 ≤
          (α / L) * ‖g (θ (k - τ k) ω) (o (k - τ k) ω)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hα_sq_div (sq_nonneg _)
      have h2 : 2 * α * ⟪θ k ω - θStar, g (θ (k - τ k) ω) (o (k - τ k) ω)⟫_ℝ ≤
          α * L * ‖θ k ω - θStar‖ ^ 2 + (α / L) * ‖g (θ (k - τ k) ω) (o (k - τ k) ω)‖ ^ 2 :=
        calc 2 * α * ⟪θ k ω - θStar, g (θ (k - τ k) ω) (o (k - τ k) ω)⟫_ℝ
            = α * (2 * ⟪θ k ω - θStar, g (θ (k - τ k) ω) (o (k - τ k) ω)⟫_ℝ) := by ring
          _ ≤ α * (L * ‖θ k ω - θStar‖ ^ 2 + ‖g (θ (k - τ k) ω) (o (k - τ k) ω)‖ ^ 2 / L) :=
              mul_le_mul_of_nonneg_left hin hα0
          _ = α * L * ‖θ k ω - θStar‖ ^ 2 +
                (α / L) * ‖g (θ (k - τ k) ω) (o (k - τ k) ω)‖ ^ 2 := by ring
      linarith
    rw [integral_add' ((hk_int.const_mul _).add (hd_int.const_mul _)) (integrable_const _),
      integral_add' (hk_int.const_mul _) (hd_int.const_mul _), integral_const_mul,
      integral_const_mul, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, one_mul] at hm
    exact hm
  have hbase := delayed_rec_base_bound hV_nn (by nlinarith) (by positivity) (by positivity) hrec t
  have hpow_le : (1 + α * L + 8 * α * L) ^ t ≤ 2 := by
    have heq : 1 + α * L + 8 * α * L = 1 + 9 * α * L := by ring
    rw [heq]
    calc (1 + 9 * α * L) ^ t
        ≤ (1 + 9 * α * L) ^ τ' := pow_le_pow_right₀ (by nlinarith) ht
      _ ≤ Real.exp (9 * α * L * (τ' : ℝ)) := one_add_pow_le_exp (by positivity) τ'
      _ ≤ Real.exp (1 / 4 : ℝ) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 := mul_le_mul_of_nonneg_right hstep (by positivity : 0 ≤ 9 * L * (τ' : ℝ))
          have hL0 : L ≠ 0 := hg.1.ne'; have hT0 : (τ' : ℝ) ≠ 0 := by positivity
          have h2 : 1 / (36 * L * (τ' : ℝ)) * (9 * L * (τ' : ℝ)) = 1 / 4 := by
            field_simp; norm_num
          rw [← hτ'_cast] at h1
          linarith
      _ ≤ (1 - (1 / 4 : ℝ))⁻¹ := exp_le_inv_one_sub (by norm_num)
      _ ≤ 2 := by norm_num
  have hV0 : V 0 ≤ 4 * σ ^ 2 := by
    simp only [V, timeVaryingDelaySeq_zero, integral_const, Measure.real_def, measure_univ,
      ENNReal.toReal_one, smul_eq_mul, one_mul]
    have h2 : ‖θ₀ - θStar‖ ^ 2 ≤ 2 * ‖θ₀‖ ^ 2 + 2 * ‖θStar‖ ^ 2 := by
      have htri := norm_sub_le θ₀ θStar
      nlinarith [norm_nonneg (θ₀ - θStar), norm_nonneg θ₀, norm_nonneg θStar,
        sq_nonneg (‖θ₀‖ - ‖θStar‖)]
    nlinarith [norm_nonneg θ₀, norm_nonneg θStar]
  have h24 : 24 * α * L * (τ' : ℝ) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hstep (by positivity : 0 ≤ 24 * L * (τ' : ℝ))
    have hL0 : L ≠ 0 := hg.1.ne'; have hT0 : (τ' : ℝ) ≠ 0 := by positivity
    have h2 : 1 / (36 * L * (τ' : ℝ)) * (24 * L * (τ' : ℝ)) = 2 / 3 := by
      field_simp; norm_num
    rw [← hτ'_cast] at h1
    linarith
  have ht_r : (t : ℝ) ≤ (τ' : ℝ) := Nat.cast_le.mpr ht
  have hterm1 : (1 + α * L + 8 * α * L) ^ t * V 0 ≤ 8 * σ ^ 2 := by nlinarith [hV_nn 0]
  have hterm2 : (t : ℝ) * (1 + α * L + 8 * α * L) ^ t * (12 * α * L * σ ^ 2) ≤ σ ^ 2 := by
    have hpow0 : 0 ≤ (1 + α * L + 8 * α * L) ^ t := by positivity
    calc (t : ℝ) * (1 + α * L + 8 * α * L) ^ t * (12 * α * L * σ ^ 2)
        ≤ (τ' : ℝ) * 2 * (12 * α * L * σ ^ 2) := by gcongr
      _ = (24 * α * L * (τ' : ℝ)) * σ ^ 2 := by ring
      _ ≤ 1 * σ ^ 2 := by gcongr
      _ = σ ^ 2 := one_mul _
  linarith

end StepAndBase

section Rate

variable {E Ω O : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} [MeasurableSpace O]

/-- Uniform expected squared-error bound (`th:thm2_l3`): for `α ≤ μ / (320 L² max{τMix, τMax})`,
`𝔼[‖θ_t - θStar‖²] ≤ 9 σ²` holds for all `t : ℕ`. -/
theorem tv_uniform_dist_sq_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} {κ : Kernel O O} [IsMarkovKernel κ]
    (hMC : IsMarkovChain ℱ o κ P) (α : ℝ) (hα : 0 ≤ α) {g : E → O → E} {L σ : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    {π : Measure O} [IsProbabilityMeasure π] {τMix : ℕ} (hMix : IsMixingTime g κ π α τMix)
    {θ₀ θStar : E} {μ : ℝ} (hroot : IsSARoot g π θStar)
    (hmono : IsStronglyMonotone g π θStar μ) (hL : 1 ≤ L) (hσ : 1 ≤ σ)
    (hθ₀ : ‖θ₀‖ ≤ σ) (hstar : ‖θStar‖ ≤ σ) (hτMix : 1 ≤ τMix) {τ : ℕ → ℕ} {τMax : ℕ}
    (hτ : IsBoundedDelay τ τMax)
    (hstep : α ≤ μ / (320 * L ^ 2 * (max τMix τMax : ℝ))) (t : ℕ) :
    ∫ ω, ‖timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) t - θStar‖ ^ 2 ∂P ≤ 9 * σ ^ 2 := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hzero : ∀ ω, ‖timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) t - θStar‖ ^ 2 = 0 :=
      fun ω => by
        rw [Subsingleton.elim (timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) t) θStar,
          sub_self, norm_zero, zero_pow two_ne_zero]
    simp_rw [hzero, integral_zero]; positivity
  · have hμL : μ ≤ L := mu_le_L hmono hg hg_meas
    let τBar := max τMix τMax
    let τ' := 2 * τMax + τMix
    have hτBar_cast : (τBar : ℝ) = max (τMix : ℝ) (τMax : ℝ) := Nat.cast_max τMix τMax
    have hstep' : α ≤ μ / (320 * L ^ 2 * (τBar : ℝ)) := by rwa [hτBar_cast]
    have hτBar1 : (1 : ℝ) ≤ (τBar : ℝ) := Nat.one_le_cast.mpr (hτMix.trans (le_max_left _ _))
    have hτ'1 : (1 : ℝ) ≤ (τ' : ℝ) := by dsimp [τ']; exact Nat.one_le_cast.mpr (by omega)
    have hτ'_le : (τ' : ℝ) ≤ 3 * (τBar : ℝ) := by
      dsimp [τ', τBar]; push_cast
      have h1 : (τMix : ℝ) ≤ max (τMix : ℝ) (τMax : ℝ) := le_max_left _ _
      have h2 : (τMax : ℝ) ≤ max (τMix : ℝ) (τMax : ℝ) := le_max_right _ _
      linarith
    have hstep_base : α ≤ 1 / (36 * L * (τ' : ℝ)) := by
      have hL0 := hg.1.ne'; have hT0 : (τBar : ℝ) ≠ 0 := by positivity
      have h1 : α ≤ 1 / (320 * L * (τBar : ℝ)) := by
        calc α ≤ μ / (320 * L ^ 2 * (τBar : ℝ)) := hstep'
          _ ≤ L / (320 * L ^ 2 * (τBar : ℝ)) := by gcongr
          _ = 1 / (320 * L * (τBar : ℝ)) := by field_simp
      refine h1.trans (one_div_le_one_div_of_le (by positivity) ?_)
      nlinarith [hg.1]
    have hαμ : 2 * α * μ ≤ 1 / 160 := by
      have hL0 := hg.1.ne'; have hT0 : (τBar : ℝ) ≠ 0 := by positivity
      calc 2 * α * μ ≤ 2 * (μ / (320 * L ^ 2 * (τBar : ℝ))) * μ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep' zero_le_two) hmono.1.le
        _ = 2 * ((μ / L) ^ 2 / (320 * (τBar : ℝ))) := by field_simp
        _ ≤ 2 * (1 ^ 2 / (320 * 1)) := by
            refine mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) ?_ (by positivity)
              (by linarith only [hτBar1])) zero_le_two
            rw [one_pow]
            exact pow_le_one₀ (div_nonneg hmono.1.le hg.1.le) ((div_le_one hg.1).mpr hμL)
        _ = 1 / 160 := by norm_num
    have hαL2T : 144 * α ^ 2 * L ^ 2 * ((τMix : ℝ) + (τMax : ℝ)) ≤ 9 / 5 * α * μ := by
      have hT_le : (τMix : ℝ) + (τMax : ℝ) ≤ 2 * (τBar : ℝ) := by
        dsimp [τBar]; simp only [Nat.cast_max]
        linarith [le_max_left (τMix : ℝ) (τMax : ℝ), le_max_right (τMix : ℝ) (τMax : ℝ)]
      have hL0 := hg.1.ne'; have hT0 : (τBar : ℝ) ≠ 0 := by positivity
      have hstep_sq : α ^ 2 * L ^ 2 * (τBar : ℝ) ≤ α * μ / 320 := by
        calc α ^ 2 * L ^ 2 * (τBar : ℝ) = α * (α * (L ^ 2 * (τBar : ℝ))) := by ring
          _ ≤ α * ((μ / (320 * L ^ 2 * (τBar : ℝ))) * (L ^ 2 * (τBar : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hstep' (by positivity)) hα
          _ = α * μ / 320 := by field_simp
      calc 144 * α ^ 2 * L ^ 2 * ((τMix : ℝ) + (τMax : ℝ))
          ≤ 144 * α ^ 2 * L ^ 2 * (2 * (τBar : ℝ)) := by gcongr
        _ = 288 * (α ^ 2 * L ^ 2 * (τBar : ℝ)) := by ring
        _ ≤ 288 * (α * μ / 320) := by gcongr
        _ ≤ 9 / 5 * α * μ := by nlinarith [hα, hmono.1]
    induction t using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm : m ≤ τ'
      · have hstep_base' : α ≤ 1 / (36 * L * (2 * ↑τMax + ↑τMix : ℝ)) := by
          have hτ'_cast : (τ' : ℝ) = (2 * ↑τMax + ↑τMix : ℝ) := by dsimp [τ']; push_cast; ring
          rwa [← hτ'_cast]
        exact tv_baseCase_dist_sq_le hMC.adapted hg hg_meas hL hθ₀ hstar hτMix hα hstep_base'
          hm
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        have hk_ge : τ' ≤ k := by omega
        have hstep_k := tv_step_dist_sq_le hMC α hα hg hg_meas hMix (θ₀ := θ₀) hroot hmono
          hL hσ hstar hτMix hτ hk_ge
        have hrk : ∫ ω, ‖timeVaryingDelaySeq α g θ₀ τ (fun j => o j ω) k - θStar‖ ^ 2 ∂P ≤
            9 * σ ^ 2 := ih k (Nat.lt_succ_self k)
        have hwin : tvWindowSup P α g θ₀ θStar τ o τMax τMix k ≤ 9 * σ ^ 2 := by
          rw [tvWindowSup_def]
          refine Finset.sup'_le _ _ fun l hl => ?_
          rw [Finset.mem_Icc] at hl
          exact ih l (by omega)
        have hcontr : (1 - 2 * α * μ) *
              ∫ ω, ‖timeVaryingDelaySeq α g θ₀ τ (fun j => o j ω) k - θStar‖ ^ 2 ∂P ≤
            (1 - 2 * α * μ) * (9 * σ ^ 2) :=
          mul_le_mul_of_nonneg_left hrk (by linarith)
        have hμ_pos : 0 < μ := hmono.1
        have hpert : 144 * α ^ 2 * L ^ 2 * ((τMix : ℝ) + (τMax : ℝ)) *
              (tvWindowSup P α g θ₀ θStar τ o τMax τMix k + σ ^ 2) ≤
            18 * α * μ * σ ^ 2 := by
          calc 144 * α ^ 2 * L ^ 2 * ((τMix : ℝ) + (τMax : ℝ)) *
                (tvWindowSup P α g θ₀ θStar τ o τMax τMix k + σ ^ 2)
              ≤ (9 / 5 * α * μ) * (9 * σ ^ 2 + σ ^ 2) := by
                gcongr
                exact add_nonneg (tvWindowSup_nonneg _ _ _ _ _ _ _ _ _ _) (sq_nonneg σ)
            _ = 18 * α * μ * σ ^ 2 := by ring
        linarith

/-- Finite-time MSE convergence rate (`thm2`) for stochastic approximation with arbitrary bounded
time-varying delays under Markovian sampling: for all `T ≥ 3 * max τMix τMax` and
`α ≤ μ / (320 L² max{τMix, τMax})`,
`𝔼[r_T²] ≤ (18 * exp(-2 α μ T) + 720 * α * L² * (τMix + τMax) / μ) * σ²`. -/
theorem tv_convergence_rate {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} {κ : Kernel O O} [IsMarkovKernel κ]
    (hMC : IsMarkovChain ℱ o κ P) (α : ℝ) (hα : 0 ≤ α) {g : E → O → E} {L σ : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    {π : Measure O} [IsProbabilityMeasure π] {τMix : ℕ} (hMix : IsMixingTime g κ π α τMix)
    {θ₀ θStar : E} {μ : ℝ} (hroot : IsSARoot g π θStar)
    (hmono : IsStronglyMonotone g π θStar μ) (hL : 1 ≤ L) (hσ : 1 ≤ σ)
    (hθ₀ : ‖θ₀‖ ≤ σ) (hstar : ‖θStar‖ ≤ σ) (hτMix : 1 ≤ τMix) {τ : ℕ → ℕ} {τMax : ℕ}
    (hτ : IsBoundedDelay τ τMax) (hstep : α ≤ μ / (320 * L ^ 2 * (max τMix τMax : ℝ)))
    {T : ℕ} (hT : 3 * max τMix τMax ≤ T) :
    ∫ ω, ‖timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) T - θStar‖ ^ 2 ∂P ≤
      (18 * Real.exp (-2 * α * μ * (T : ℝ)) +
        720 * α * L ^ 2 * ((τMix : ℝ) + (τMax : ℝ)) / μ) * σ ^ 2 := by
  have hμ_pos : 0 < μ := hmono.1
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hzero : ∀ ω, ‖timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) T - θStar‖ ^ 2 = 0 :=
      fun ω => by
        rw [Subsingleton.elim (timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) T) θStar,
          sub_self, norm_zero, zero_pow two_ne_zero]
    simp_rw [hzero, integral_zero]; positivity
  · by_cases hα0 : α = 0
    · subst hα0
      have heq : ∀ m ω, timeVaryingDelaySeq 0 g θ₀ τ (fun k => o k ω) m = θ₀ := fun m ω => by
        induction m with
        | zero => simp
        | succ k ih => simp [timeVaryingDelaySeq_succ, ih]
      simp_rw [heq T]
      simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
        smul_eq_mul, one_mul, mul_zero, zero_mul, Real.exp_zero, zero_div, add_zero,
        mul_one]
      have h2 : ‖θ₀ - θStar‖ ^ 2 ≤ 4 * σ ^ 2 := by
        have htri := norm_sub_le θ₀ θStar
        nlinarith [norm_nonneg (θ₀ - θStar), norm_nonneg θ₀, norm_nonneg θStar,
          sq_nonneg (‖θ₀‖ - ‖θStar‖)]
      nlinarith [sq_nonneg σ]
    · have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
      have hμL : μ ≤ L := mu_le_L hmono hg hg_meas
      let τBar := max τMix τMax
      let τ' := 2 * τMax + τMix
      have hτBar_cast : (τBar : ℝ) = max (τMix : ℝ) (τMax : ℝ) := Nat.cast_max τMix τMax
      have hstep' : α ≤ μ / (320 * L ^ 2 * (τBar : ℝ)) := by rwa [hτBar_cast]
      have hτ'_le : τ' ≤ 3 * τBar := by dsimp [τ', τBar]; omega
      have hτ'_le_T : τ' ≤ T := hτ'_le.trans hT
      have hτBar1 : (1 : ℝ) ≤ (τBar : ℝ) := Nat.one_le_cast.mpr (hτMix.trans (le_max_left _ _))
      have hαμ : α * μ * (τBar : ℝ) ≤ 1 / 320 := by
        have hL0 := hg.1.ne'; have hT0 : (τBar : ℝ) ≠ 0 := by positivity
        calc α * μ * (τBar : ℝ)
            ≤ (μ / (320 * L ^ 2 * (τBar : ℝ))) * μ * (τBar : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hstep' hμ_pos.le)
                (by positivity)
          _ = (μ / L) ^ 2 / 320 := by field_simp
          _ ≤ 1 ^ 2 / 320 := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              rw [one_pow]
              exact pow_le_one₀ (div_nonneg hμ_pos.le hg.1.le) ((div_le_one hg.1).mpr hμL)
          _ = 1 / 320 := by norm_num
      have h2αμ : 2 * α * μ ≤ 1 / 160 := by nlinarith
      let V : ℕ → ℝ := fun k =>
        ∫ ω, ‖timeVaryingDelaySeq α g θ₀ τ (fun m => o m ω) (τ' + k) - θStar‖ ^ 2 ∂P
      let F : ℝ := 720 * α * L ^ 2 * ((τMix : ℝ) + (τMax : ℝ)) * σ ^ 2 / μ
      let Δ : ℝ := 1440 * α ^ 2 * L ^ 2 * ((τMix : ℝ) + (τMax : ℝ)) * σ ^ 2
      have hpost : ∀ k, V (k + 1) ≤ (1 - 2 * α * μ) * V k + Δ := fun k => by
        have hstep_k := tv_step_dist_sq_le hMC α hα hg hg_meas hMix (θ₀ := θ₀) hroot hmono
          hL hσ hstar hτMix hτ (show 2 * τMax + τMix ≤ τ' + k by dsimp only [τ']; omega)
        have hwin : tvWindowSup P α g θ₀ θStar τ o τMax τMix (τ' + k) ≤ 9 * σ ^ 2 := by
          rw [tvWindowSup_def]
          refine Finset.sup'_le _ _ fun l _ =>
            tv_uniform_dist_sq_le hMC α hα hg hg_meas hMix hroot hmono hL hσ hθ₀ hstar hτMix hτ
              hstep l
        have hbd : 144 * α ^ 2 * L ^ 2 * ((τMix : ℝ) + (τMax : ℝ)) *
              (tvWindowSup P α g θ₀ θStar τ o τMax τMix (τ' + k) + σ ^ 2) ≤ Δ := by
          calc 144 * α ^ 2 * L ^ 2 * ((τMix : ℝ) + (τMax : ℝ)) *
                (tvWindowSup P α g θ₀ θStar τ o τMax τMix (τ' + k) + σ ^ 2)
              ≤ 144 * α ^ 2 * L ^ 2 * ((τMix : ℝ) + (τMax : ℝ)) * (9 * σ ^ 2 + σ ^ 2) := by
                gcongr
            _ = Δ := by dsimp [Δ]; ring
        dsimp only [V]
        rw [show τ' + (k + 1) = (τ' + k) + 1 by omega]
        exact hstep_k.trans (add_le_add le_rfl hbd)
      have hfixed : (1 - 2 * α * μ) * F + Δ ≤ F := by
        have hμ0 : μ ≠ 0 := hμ_pos.ne'
        have heq : (1 - 2 * α * μ) * F + Δ = F := by dsimp [F, Δ]; field_simp; ring
        exact heq.le
      have hiter := affine_contraction_iter (by linarith : 0 ≤ 1 - 2 * α * μ) (by positivity)
        hpost hfixed (T - τ')
      have hV0 : V 0 ≤ 9 * σ ^ 2 := by
        simpa [V] using tv_uniform_dist_sq_le hMC α hα hg hg_meas hMix hroot hmono hL hσ hθ₀
          hstar hτMix hτ hstep τ'
      have hexp1 :
          (1 - 2 * α * μ) ^ (T - τ') ≤ Real.exp (-2 * α * μ * ((T - τ' : ℕ) : ℝ)) := by
        simpa [sub_eq_add_neg, neg_mul] using
          one_add_pow_le_exp (x := -(2 * α * μ)) (by linarith) (T - τ')
      have h2αμτ' : 2 * α * μ * (τ' : ℝ) ≤ 1 / 4 := by
        have hτ'_r : (τ' : ℝ) ≤ 3 * (τBar : ℝ) :=
          Nat.cast_le.mpr hτ'_le |>.trans_eq (by push_cast; rfl)
        calc 2 * α * μ * (τ' : ℝ) ≤ 2 * α * μ * (3 * (τBar : ℝ)) := by gcongr
          _ = 6 * (α * μ * (τBar : ℝ)) := by ring
          _ ≤ 6 * (1 / 320) := by gcongr
          _ ≤ 1 / 4 := by norm_num
      have hexp2 : Real.exp (2 * α * μ * (τ' : ℝ)) ≤ 2 := calc
        Real.exp (2 * α * μ * (τ' : ℝ)) ≤ Real.exp (1 / 4 : ℝ) := Real.exp_le_exp.mpr h2αμτ'
        _ ≤ (1 - (1 / 4 : ℝ))⁻¹ := exp_le_inv_one_sub (by norm_num)
        _ ≤ 2 := by norm_num
      have hexp_prod : Real.exp (-2 * α * μ * ((T - τ' : ℕ) : ℝ)) ≤
          2 * Real.exp (-2 * α * μ * (T : ℝ)) := by
        have hcast : ((T - τ' : ℕ) : ℝ) = (T : ℝ) - (τ' : ℝ) := Nat.cast_sub hτ'_le_T
        rw [hcast, show -2 * α * μ * ((T : ℝ) - (τ' : ℝ)) =
          2 * α * μ * (τ' : ℝ) + -2 * α * μ * (T : ℝ) by ring, Real.exp_add]
        exact mul_le_mul_of_nonneg_right hexp2 (Real.exp_pos _).le
      have hpow_le : (1 - 2 * α * μ) ^ (T - τ') * V 0 ≤
          18 * Real.exp (-2 * α * μ * (T : ℝ)) * σ ^ 2 := by
        have h1 : (1 - 2 * α * μ) ^ (T - τ') * V 0 ≤
            (2 * Real.exp (-2 * α * μ * (T : ℝ))) * (9 * σ ^ 2) :=
          mul_le_mul (hexp1.trans hexp_prod) hV0
            (integral_nonneg fun _ => sq_nonneg _) (by positivity)
        linarith
      have hVT : V (T - τ') =
          ∫ ω, ‖timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) T - θStar‖ ^ 2 ∂P := by
        dsimp [V]; rw [Nat.add_sub_cancel' hτ'_le_T]
      have hF_eq : F = 720 * α * L ^ 2 * ((τMix : ℝ) + (τMax : ℝ)) / μ * σ ^ 2 := by
        dsimp [F]; ring
      linarith [hiter, hpow_le]

/-- Corollary at the maximal constant step size `α = μ / (320 L² max{τMix, τMax})`
(`eq:boundVanNoAlpha`): for all `T ≥ 3 * max τMix τMax`,
`𝔼[r_T²] ≤ (18 * exp(-2 μ² T / (320 L² max{τMix, τMax})) + 9 / 2) * σ²`. -/
theorem tv_convergence_rate_at_stepsize {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} {κ : Kernel O O} [IsMarkovKernel κ]
    (hMC : IsMarkovChain ℱ o κ P) {g : E → O → E} {L σ μ : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    {π : Measure O} [IsProbabilityMeasure π] {τMix : ℕ} {τ : ℕ → ℕ} {τMax : ℕ}
    (hMix : IsMixingTime g κ π (μ / (320 * L ^ 2 * (max τMix τMax : ℝ))) τMix)
    {θ₀ θStar : E} (hroot : IsSARoot g π θStar)
    (hmono : IsStronglyMonotone g π θStar μ) (hL : 1 ≤ L) (hσ : 1 ≤ σ)
    (hθ₀ : ‖θ₀‖ ≤ σ) (hstar : ‖θStar‖ ≤ σ) (hτMix : 1 ≤ τMix)
    (hτ : IsBoundedDelay τ τMax) {T : ℕ} (hT : 3 * max τMix τMax ≤ T) :
    let τBar := max τMix τMax
    let α := μ / (320 * L ^ 2 * (τBar : ℝ))
    ∫ ω, ‖timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) T - θStar‖ ^ 2 ∂P ≤
      (18 * Real.exp (-2 * μ ^ 2 * (T : ℝ) / (320 * L ^ 2 * (τBar : ℝ))) + 9 / 2) * σ ^ 2 := by
  intro τBar α
  have h1τ : (1 : ℝ) ≤ τBar := Nat.one_le_cast.mpr (hτMix.trans (le_max_left _ _))
  have hα : 0 ≤ α := by dsimp [α]; positivity [hmono.1.le, hg.1.le]
  have hcast : max (τMix : ℝ) (τMax : ℝ) = (τBar : ℝ) := (Nat.cast_max τMix τMax).symm
  have hMix' : IsMixingTime g κ π α τMix := by dsimp [α]; rwa [← hcast]
  have hstep' : α ≤ μ / (320 * L ^ 2 * max (τMix : ℝ) (τMax : ℝ)) := by
    dsimp [α]; rw [hcast]
  have hr := tv_convergence_rate hMC α hα hg hg_meas hMix' hroot hmono hL hσ hθ₀ hstar hτMix
    hτ hstep' hT
  have hμ0 : μ ≠ 0 := hmono.1.ne'; have hL0 : L ≠ 0 := hg.1.ne'
  have hT0 : (τBar : ℝ) ≠ 0 := by linarith
  have hexp : -2 * α * μ * (T : ℝ) = -2 * μ ^ 2 * (T : ℝ) / (320 * L ^ 2 * (τBar : ℝ)) := by
    dsimp [α]; ring
  have hnoise : 720 * α * L ^ 2 * ((τMix : ℝ) + (τMax : ℝ)) / μ ≤ 9 / 2 := by
    have hsum : (τMix : ℝ) + (τMax : ℝ) ≤ 2 * (τBar : ℝ) := by
      dsimp [τBar]; simp only [Nat.cast_max]
      linarith [le_max_left (τMix : ℝ) (τMax : ℝ), le_max_right (τMix : ℝ) (τMax : ℝ)]
    have heq : 720 * α * L ^ 2 * ((τMix : ℝ) + (τMax : ℝ)) / μ =
        (9 / 4) * (((τMix : ℝ) + (τMax : ℝ)) / (τBar : ℝ)) := by
      dsimp [α]; field_simp; norm_num
    rw [heq]
    have hdiv : ((τMix : ℝ) + (τMax : ℝ)) / (τBar : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hbound : (18 * Real.exp (-2 * α * μ * (T : ℝ)) +
        720 * α * L ^ 2 * ((τMix : ℝ) + (τMax : ℝ)) / μ) * σ ^ 2 ≤
      (18 * Real.exp (-2 * μ ^ 2 * (T : ℝ) / (320 * L ^ 2 * (τBar : ℝ))) + 9 / 2) * σ ^ 2 := by
    rw [hexp]
    gcongr
  exact hr.trans hbound

/-- Unnormalized finite-time MSE convergence rate (`thm2`) without Appendix A side conditions
`1 ≤ L`, `1 ≤ σ`, `‖θ₀‖ ≤ σ`, `‖θStar‖ ≤ σ`, or `1 ≤ τMix`, stated via normalized parameters
`L₀ = max L 1`, `σ₀ = max σ (max 1 (max ‖θ₀‖ ‖θStar‖))`, and `τMix₀ = max τMix 1`. -/
theorem tv_convergence_rate_unnormalized {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} {κ : Kernel O O} [IsMarkovKernel κ]
    (hMC : IsMarkovChain ℱ o κ P) (α : ℝ) (hα : 0 ≤ α) {g : E → O → E} {L σ : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    {π : Measure O} [IsProbabilityMeasure π] {τMix : ℕ} (hMix : IsMixingTime g κ π α τMix)
    (θ₀ θStar : E) {μ : ℝ} (hroot : IsSARoot g π θStar)
    (hmono : IsStronglyMonotone g π θStar μ) {τ : ℕ → ℕ} {τMax : ℕ}
    (hτ : IsBoundedDelay τ τMax)
    (hstep : α ≤ μ / (320 * (max L 1) ^ 2 * (max ((max τMix 1 : ℕ) : ℝ) (τMax : ℝ))))
    {T : ℕ} (hT : 3 * max (max τMix 1) τMax ≤ T) :
    let L₀ := max L 1
    let σ₀ := max σ (max 1 (max ‖θ₀‖ ‖θStar‖))
    let τMix₀ := max τMix 1
    ∫ ω, ‖timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) T - θStar‖ ^ 2 ∂P ≤
      (18 * Real.exp (-2 * α * μ * (T : ℝ)) +
        720 * α * L₀ ^ 2 * ((τMix₀ : ℝ) + (τMax : ℝ)) / μ) * σ₀ ^ 2 :=
  tv_convergence_rate hMC α hα (hg.mono (le_max_left L 1) (le_max_left σ _)) hg_meas
    (hMix.mono (le_max_left τMix 1)) hroot hmono (le_max_right L 1)
    ((le_max_left 1 _).trans (le_max_right σ _))
    ((le_max_left _ _).trans ((le_max_right 1 _).trans (le_max_right σ _)))
    ((le_max_right _ _).trans ((le_max_right 1 _).trans (le_max_right σ _)))
    (le_max_right τMix 1) hτ hstep hT

/-- Unnormalized corollary at `α = μ / (320 L₀² max{τMix₀, τMax})` (`eq:boundVanNoAlpha`). -/
theorem tv_convergence_rate_at_stepsize_unnormalized {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} {κ : Kernel O O} [IsMarkovKernel κ]
    (hMC : IsMarkovChain ℱ o κ P) {g : E → O → E} {L σ μ : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    {π : Measure O} [IsProbabilityMeasure π] {τMix : ℕ} {τ : ℕ → ℕ} {τMax : ℕ}
    (θ₀ θStar : E)
    (hMix : IsMixingTime g κ π
      (μ / (320 * (max L 1) ^ 2 * (max ((max τMix 1 : ℕ) : ℝ) (τMax : ℝ)))) τMix)
    (hroot : IsSARoot g π θStar) (hmono : IsStronglyMonotone g π θStar μ)
    (hτ : IsBoundedDelay τ τMax) {T : ℕ} (hT : 3 * max (max τMix 1) τMax ≤ T) :
    let L₀ := max L 1
    let σ₀ := max σ (max 1 (max ‖θ₀‖ ‖θStar‖))
    let τBar₀ := max (max τMix 1) τMax
    let α := μ / (320 * L₀ ^ 2 * (τBar₀ : ℝ))
    ∫ ω, ‖timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) T - θStar‖ ^ 2 ∂P ≤
      (18 * Real.exp (-2 * μ ^ 2 * (T : ℝ) / (320 * L₀ ^ 2 * (τBar₀ : ℝ))) + 9 / 2) * σ₀ ^ 2 :=
  tv_convergence_rate_at_stepsize hMC (hg.mono (le_max_left L 1) (le_max_left σ _)) hg_meas
    (hMix.mono (le_max_left τMix 1)) hroot hmono (le_max_right L 1)
    ((le_max_left 1 _).trans (le_max_right σ _))
    ((le_max_left _ _).trans ((le_max_right 1 _).trans (le_max_right σ _)))
    ((le_max_right _ _).trans ((le_max_right 1 _).trans (le_max_right σ _)))
    (le_max_right τMix 1) hτ hT

end Rate

end Papers.arxiv_2402_11800
