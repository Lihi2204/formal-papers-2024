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

public import Papers.arxiv_2402_11800.DelayAdaptive

/-!
# Delay-Adaptive SA: Initial Boundedness and Repaired Mixing-Step Bounds

Initial `[0, τMix]` boundedness (`eq:initial_cond`), general Markovian quadratic one-step
descent lemma (`delayAdaptive_markov_quad_step_le`), unconditional repaired Lemma 10(i)
(`expect_adaptJ1_le`), and pathwise repaired Lemma 10(ii) (`adaptJ2_on_gate_le`) for
`arXiv:2402.11800v1` (Section 5 and Appendix B.3).

## Formalization Notes

Under `Definition 1` and `Assumptions 1–4`, the `{I_t = 1}`-conditioned bounds in `lemma:tavg` (i)
and (iii) admit sample-selection bias counterexamples; see `README.md#formalization-notes`.
Here `expect_adaptJ1_le` establishes the unconditionally valid expectation bound for all
`t ≥ τMix`, and `delayAdaptive_markov_quad_step_le` provides the reusable Markovian descent step
consumed by the repaired convergence theorems in `DelayAdaptiveRate.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Set TauCeti TauCeti.Probability
open scoped BigOperators NNReal ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2402_11800

section InitialAndLemma10

variable {E O : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Linear growth recurrence bound: if `v (m + 1) ≤ (1 + r) * v m + d` with `r * M ≤ 1 / 4`, then
`v t ≤ (4 / 3) * v 0 + (4 / 3) * d * t` for all `t ≤ M`. -/
theorem delayAdaptive_exp_rec_bound {r d : ℝ} (hr0 : 0 ≤ r) (hd0 : 0 ≤ d) {M : ℕ}
    (hrM : r * M ≤ 1 / 4) {v : ℕ → ℝ} (hv0 : 0 ≤ v 0) (hv : ∀ m, v (m + 1) ≤ (1 + r) * v m + d)
    {t : ℕ} (ht : t ≤ M) : v t ≤ (4 / 3 : ℝ) * v 0 + (4 / 3 : ℝ) * d * t := by
  have hind : ∀ m, v m ≤ (1 + r) ^ m * v 0 + d * ∑ j ∈ Finset.range m, (1 + r) ^ j := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
        have hsum_succ : ∑ j ∈ Finset.range (m + 1), (1 + r) ^ j =
            (1 + r) * ∑ j ∈ Finset.range m, (1 + r) ^ j + 1 := by
          rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun j _ => pow_succ' (1 + r) j
        rw [hsum_succ, pow_succ' (1 + r) m]
        have hmul := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 + r)
        rw [mul_add, ← mul_assoc] at hmul
        have halg : (1 + r) * (d * ∑ j ∈ Finset.range m, (1 + r) ^ j) + d =
            d * ((1 + r) * ∑ j ∈ Finset.range m, (1 + r) ^ j + 1) := by ring
        linarith [hv m, halg]
  have hpow : ∀ j ≤ t, (1 + r) ^ j ≤ 4 / 3 := fun j hj => calc
    (1 + r) ^ j ≤ (1 + r) ^ M := pow_le_pow_right₀ (by linarith) (hj.trans ht)
    _ ≤ Real.exp (r * M) := one_add_pow_le_exp (by linarith) M
    _ ≤ Real.exp (1 / 4) := Real.exp_le_exp.mpr hrM
    _ ≤ (1 - (1 / 4 : ℝ))⁻¹ := exp_le_inv_one_sub (by norm_num)
    _ = 4 / 3 := by norm_num
  have hsum : ∑ j ∈ Finset.range t, (1 + r) ^ j ≤ (4 / 3 : ℝ) * t :=
    (Finset.sum_le_sum fun j hj => hpow j (Finset.mem_range.mp hj).le).trans_eq (by simp [mul_comm])
  calc v t ≤ (1 + r) ^ t * v 0 + d * ∑ j ∈ Finset.range t, (1 + r) ^ j := hind t
    _ ≤ (4 / 3 : ℝ) * v 0 + d * ((4 / 3 : ℝ) * t) := by gcongr; exact hpow t le_rfl
    _ = _ := by ring

/-- Initial boundedness on `[0, τMix]` (`eq:initial_cond`, sharp constant `6 σ^2`). -/
theorem delayAdaptive_initial_dist_sq_le {g : E → O → E} {L σ α ε : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hL : 1 ≤ L) (hσ : 1 ≤ σ)
    (θ₀ θStar : E) (hθ₀ : ‖θ₀‖ ≤ σ) (hstar : ‖θStar‖ ≤ σ)
    (hα0 : 0 ≤ α) (hε0 : 0 ≤ ε) (hεα : ε ≤ α)
    {τMix : ℕ} (hτMix : 1 ≤ τMix) (hα : α ≤ 1 / (68 * τMix * L ^ 2))
    (τ : ℕ → ℕ) (o : ℕ → O) {t : ℕ} (ht : t ≤ τMix) :
    ‖delayAdaptiveSeq α ε g θ₀ τ o t - θStar‖ ^ 2 ≤ 6 * σ ^ 2 := by
  let θ := delayAdaptiveSeq α ε g θ₀ τ o
  have hτ1 : (1 : ℝ) ≤ τMix := Nat.one_le_cast.mpr hτMix
  have hα_le1 : α ≤ 1 := hα.trans (div_le_one_of_le₀ (by nlinarith [sq_nonneg L]) (by positivity))
  have hstep : ∀ s, ‖θ (s + 1) - θStar‖ ^ 2 ≤
      (1 + 17 * α * L ^ 2) * ‖θ s - θStar‖ ^ 2 + 28 * α * L ^ 2 * σ ^ 2 := fun s => by
    dsimp only [θ]; rw [delayAdaptiveSeq_succ]; split_ifs with hgate
    · set u := g (θ (s - τ s)) (o (s - τ s))
      have hexp : ‖θ s + α • u - θStar‖ ^ 2 =
          ‖θ s - θStar‖ ^ 2 + 2 * α * ⟪θ s - θStar, u⟫_ℝ + α ^ 2 * ‖u‖ ^ 2 := by
        rw [show θ s + α • u - θStar = (θ s - θStar) + α • u by abel, norm_add_sq_real,
          inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
      have hy : 2 * ⟪θ s - θStar, u⟫_ℝ ≤ ‖θ s - θStar‖ ^ 2 + ‖u‖ ^ 2 :=
        (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) zero_le_two).trans
          (by nlinarith [sq_nonneg (‖θ s - θStar‖ - ‖u‖)])
      have hα2 : α ^ 2 * ‖u‖ ^ 2 ≤ α * ‖u‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      have hu_sq : ‖u‖ ^ 2 ≤ 2 * L ^ 2 * (‖θ (s - τ s)‖ ^ 2 + σ ^ 2) := norm_op_sq_le hg _ _
      have htri : ‖θ (s - τ s)‖ ≤ ε + ‖θ s‖ := by
        have := norm_le_norm_add_norm_sub' (θ (s - τ s)) (θ s); rw [norm_sub_rev] at this; linarith
      have hdel_sq : ‖θ (s - τ s)‖ ^ 2 ≤ 2 * ε ^ 2 + 2 * ‖θ s‖ ^ 2 := by
        nlinarith [norm_nonneg (θ (s - τ s)), norm_nonneg (θ s), sq_nonneg (ε - ‖θ s‖)]
      have hθ_sq : ‖θ s‖ ^ 2 ≤ 2 * ‖θ s - θStar‖ ^ 2 + 2 * σ ^ 2 := by
        have := norm_sq_le_two_sub_sq_add (θ := θ s) (θStar := θStar); nlinarith [norm_nonneg θStar]
      have hε_sq : ε ^ 2 ≤ σ ^ 2 := by nlinarith
      have hL2 : α ≤ α * L ^ 2 := by nlinarith [sq_nonneg (L - 1)]
      nlinarith [sq_nonneg L, sq_nonneg ‖θ s - θStar‖, sq_nonneg ‖u‖]
    · have h1 : 0 ≤ 17 * α * L ^ 2 * ‖θ s - θStar‖ ^ 2 := by positivity
      have h2 : 0 ≤ 28 * α * L ^ 2 * σ ^ 2 := by positivity
      linarith
  have h17 : 17 * α * L ^ 2 * (τMix : ℝ) ≤ 1 / 4 := by
    have hL2pos : 0 < L ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_right hα (show 0 ≤ 17 * (τMix : ℝ) * L ^ 2 by positivity)
    rw [show 1 / (68 * (τMix : ℝ) * L ^ 2) * (17 * (τMix : ℝ) * L ^ 2) = 1 / 4 by
      field_simp; norm_num] at h1; linarith
  have hrec := delayAdaptive_exp_rec_bound (v := fun m => ‖θ m - θStar‖ ^ 2)
    (d := 28 * α * L ^ 2 * σ ^ 2) (by positivity) (by positivity) h17 (sq_nonneg _) hstep ht
  have hr0 : ‖θ 0 - θStar‖ ^ 2 ≤ 4 * σ ^ 2 := by
    have := norm_sub_le θ₀ θStar; simp only [θ, delayAdaptiveSeq_zero]
    nlinarith [norm_nonneg (θ₀ - θStar), norm_nonneg θ₀, norm_nonneg θStar]
  have hαt : α * L ^ 2 * (t : ℝ) ≤ 1 / 68 := by
    have hL2pos : 0 < L ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_right hα (show 0 ≤ (τMix : ℝ) * L ^ 2 by positivity)
    rw [show 1 / (68 * (τMix : ℝ) * L ^ 2) * ((τMix : ℝ) * L ^ 2) = 1 / 68 by field_simp] at h1
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) (by positivity)).trans (by linarith)
  calc ‖θ t - θStar‖ ^ 2
      ≤ (4 / 3 : ℝ) * ‖θ 0 - θStar‖ ^ 2 + (4 / 3 : ℝ) * (28 * α * L ^ 2 * σ ^ 2) * t := hrec
    _ ≤ (4 / 3 : ℝ) * (4 * σ ^ 2) + (4 / 3 : ℝ) * (28 * α * L ^ 2 * σ ^ 2) * t := by gcongr
    _ = (16 / 3 : ℝ) * σ ^ 2 + (112 / 3 : ℝ) * (α * L ^ 2 * t) * σ ^ 2 := by ring
    _ ≤ (16 / 3 : ℝ) * σ ^ 2 + (112 / 3 : ℝ) * (1 / 68 : ℝ) * σ ^ 2 := by gcongr
    _ ≤ 6 * σ ^ 2 := by nlinarith [sq_nonneg σ]

private lemma young_lip_inner_le {u w v : E} {L c sign : ℝ} (hc : 0 < c) (hsign : |sign| = 1)
    (hw : ‖w‖ ≤ L * ‖v‖) :
    |sign * ⟪u, w⟫_ℝ| ≤ (c / 2) * L ^ 2 * ‖u‖ ^ 2 + (1 / (2 * c)) * ‖v‖ ^ 2 := by
  have h1 : |sign * ⟪u, w⟫_ℝ| ≤ L * ‖u‖ * ‖v‖ := by
    rw [abs_mul, hsign, one_mul]
    calc |⟪u, w⟫_ℝ| ≤ ‖u‖ * ‖w‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖u‖ * (L * ‖v‖) := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
      _ = L * ‖u‖ * ‖v‖ := by ring
  have hy := young_weighted (a := L * ‖u‖) (b := ‖v‖) (c := c) hc
  have heq : c * (L * ‖u‖) ^ 2 + ‖v‖ ^ 2 / c =
      2 * ((c / 2) * L ^ 2 * ‖u‖ ^ 2 + (1 / (2 * c)) * ‖v‖ ^ 2) := by field_simp
  linarith

private lemma markov_cross_mixing_le {Ω : Type*} [CompleteSpace E]
    {mΩ : MeasurableSpace Ω} [MeasurableSpace O] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} {κ : Kernel O O} [IsMarkovKernel κ]
    (hMC : IsMarkovChain ℱ o κ P) {g : E → O → E} {L σ α : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hg_meas : ∀ θ : E, StronglyMeasurable (g θ)) {π : Measure O} [IsProbabilityMeasure π]
    {τMix s t : ℕ} (hMix : IsMixingTime g κ π α τMix) (hs : τMix ≤ s)
    (Θ : ℕ → Ω → E) (hΘ_adapt : ∀ m, StronglyMeasurable[ℱ m] (Θ m))
    (hΘ_sq : ∀ m, Integrable (fun ω => ‖Θ m ω‖ ^ 2) P)
    (θStar : E) (sign : ℝ) (hsign : |sign| = 1) (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    Integrable (fun ω =>
      sign * ⟪Θ t ω - θStar, g (Θ s ω) (o s ω) - meanOp g π (Θ s ω)⟫_ℝ) P ∧
    ∫ ω, sign * ⟪Θ t ω - θStar, g (Θ s ω) (o s ω) - meanOp g π (Θ s ω)⟫_ℝ ∂P ≤
      (1 / c₁) * ∫ ω, ‖Θ t ω - Θ (s - τMix) ω‖ ^ 2 ∂P +
      c₁ * L ^ 2 * ∫ ω, (‖Θ s ω‖ + σ) ^ 2 ∂P +
      c₂ * L ^ 2 * ∫ ω, ‖Θ (s - τMix) ω - θStar‖ ^ 2 ∂P +
      (1 / c₂) * ∫ ω, ‖Θ s ω - Θ (s - τMix) ω‖ ^ 2 ∂P +
      α * ∫ ω, ‖Θ (s - τMix) ω - θStar‖ * (‖Θ (s - τMix) ω‖ + 1) ∂P := by
  let s' := s - τMix
  have hΘm : ∀ m, StronglyMeasurable (Θ m) := fun m => (hΘ_adapt m).mono (ℱ.le m)
  have hdist_sq : ∀ m, Integrable (fun ω => ‖Θ m ω - θStar‖ ^ 2) P := fun m =>
    delayAdaptive_integrable_sub_const_sq (hΘm m) (hΘ_sq m) θStar
  have hdiff_sq : ∀ a b, Integrable (fun ω => ‖Θ a ω - Θ b ω‖ ^ 2) P := fun a b =>
    delayAdaptive_integrable_sub_sq (hΘm a) (hΘm b) (hΘ_sq a) (hΘ_sq b)
  let V : Ω → E := fun ω => sign • (Θ s' ω - θStar)
  have hV_sm : StronglyMeasurable[ℱ s'] V :=
    ((hΘ_adapt s').sub stronglyMeasurable_const).const_smul sign
  have hV_norm : ∀ ω, ‖V ω‖ = ‖Θ s' ω - θStar‖ := fun ω => by
    simp [V, norm_smul, Real.norm_eq_abs, hsign]
  have hV_sq : Integrable (fun ω => ‖V ω‖ ^ 2) P := by simpa only [hV_norm] using hdist_sq s'
  have hmix := markov_inner_mixing_le hMC hg hg_meas hMix (k := τMix) le_rfl
    hV_sm (hΘ_adapt s') hV_sq (hΘ_sq s')
  rw [Nat.sub_add_cancel hs] at hmix; simp_rw [hV_norm] at hmix
  let F1 : Ω → ℝ := fun ω => sign * ⟪Θ t ω - Θ s' ω, g (Θ s ω) (o s ω) - meanOp g π (Θ s ω)⟫_ℝ
  let F2 : Ω → ℝ := fun ω => sign * ⟪Θ s' ω - θStar, g (Θ s ω) (o s ω) - g (Θ s' ω) (o s ω)⟫_ℝ
  let F3 : Ω → ℝ := fun ω => sign * ⟪Θ s' ω - θStar, meanOp g π (Θ s' ω) - meanOp g π (Θ s ω)⟫_ℝ
  let F4 : Ω → ℝ := fun ω => ⟪V ω, g (Θ s' ω) (o s ω) - meanOp g π (Θ s' ω)⟫_ℝ
  have hF_split : (fun ω => sign * ⟪Θ t ω - θStar, g (Θ s ω) (o s ω) - meanOp g π (Θ s ω)⟫_ℝ) =
      fun ω => F1 ω + F2 ω + F3 ω + F4 ω := by
    ext ω; simp only [F1, F2, F3, F4, V, inner_smul_left, conj_trivial]
    have hl : Θ t ω - θStar = (Θ t ω - Θ s' ω) + (Θ s' ω - θStar) := by abel
    have hr : g (Θ s ω) (o s ω) - meanOp g π (Θ s ω) =
        (g (Θ s ω) (o s ω) - g (Θ s' ω) (o s ω)) +
        (meanOp g π (Θ s' ω) - meanOp g π (Θ s ω)) +
        (g (Θ s' ω) (o s ω) - meanOp g π (Θ s' ω)) := by abel
    rw [hl, inner_add_left, mul_add]; conv_lhs => rhs; rw [hr, inner_add_right, inner_add_right]
    ring
  have hσ_sq := delayAdaptive_integrable_norm_add_sq (hΘm s) (hΘ_sq s) σ
  have hB1_int : Integrable (fun ω =>
      (1 / c₁) * ‖Θ t ω - Θ s' ω‖ ^ 2 + c₁ * L ^ 2 * (‖Θ s ω‖ + σ) ^ 2) P :=
    ((hdiff_sq t s').const_mul (1 / c₁)).add (hσ_sq.const_mul (c₁ * L ^ 2))
  have hB2_int : Integrable (fun ω =>
      (c₂ / 2) * L ^ 2 * ‖Θ s' ω - θStar‖ ^ 2 + (1 / (2 * c₂)) * ‖Θ s ω - Θ s' ω‖ ^ 2) P :=
    ((hdist_sq s').const_mul ((c₂ / 2) * L ^ 2)).add ((hdiff_sq s s').const_mul (1 / (2 * c₂)))
  have hpt1 : ∀ ω, |F1 ω| ≤ (1 / c₁) * ‖Θ t ω - Θ s' ω‖ ^ 2 + c₁ * L ^ 2 * (‖Θ s ω‖ + σ) ^ 2 := by
    intro ω
    have hbg : ‖g (Θ s ω) (o s ω) - meanOp g π (Θ s ω)‖ ≤ 2 * L * (‖Θ s ω‖ + σ) :=
      (norm_sub_le _ _).trans
        (by linarith [hg.2.2.2 (Θ s ω) (o s ω), norm_meanOp_le hg (π := π) (Θ s ω)])
    have h1 : |F1 ω| ≤ 2 * (‖Θ t ω - Θ s' ω‖ * (L * (‖Θ s ω‖ + σ))) := by
      rw [abs_mul, hsign, one_mul]
      exact ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hbg (norm_nonneg _))).trans_eq (by ring)
    have hy := young_weighted (a := ‖Θ t ω - Θ s' ω‖) (b := L * (‖Θ s ω‖ + σ))
      (c := 1 / c₁) (by positivity)
    have heq : (1 / c₁) * ‖Θ t ω - Θ s' ω‖ ^ 2 + (L * (‖Θ s ω‖ + σ)) ^ 2 / (1 / c₁) =
        (1 / c₁) * ‖Θ t ω - Θ s' ω‖ ^ 2 + c₁ * L ^ 2 * (‖Θ s ω‖ + σ) ^ 2 := by
      field_simp
    linarith
  have hpt2 : ∀ ω, |F2 ω| ≤ (c₂ / 2) * L ^ 2 * ‖Θ s' ω - θStar‖ ^ 2 +
      (1 / (2 * c₂)) * ‖Θ s ω - Θ s' ω‖ ^ 2 := fun ω =>
    young_lip_inner_le hc₂ hsign (hg.2.2.1 (Θ s ω) (Θ s' ω) (o s ω))
  have hpt3 : ∀ ω, |F3 ω| ≤ (c₂ / 2) * L ^ 2 * ‖Θ s' ω - θStar‖ ^ 2 +
      (1 / (2 * c₂)) * ‖Θ s ω - Θ s' ω‖ ^ 2 := fun ω =>
    young_lip_inner_le hc₂ hsign
      ((norm_meanOp_sub_le (π := π) hg hg_meas (Θ s' ω) (Θ s ω)).trans_eq (by rw [norm_sub_rev]))
  have hm_g : ∀ m, StronglyMeasurable (fun ω => g (Θ m ω) (o s ω)) := fun m =>
    (stronglyMeasurable_comp_op (t := s) hMC.adapted hg hg_meas (hΘ_adapt m)).mono (ℱ.le _)
  have hm_gb : ∀ m, StronglyMeasurable (fun ω => meanOp g π (Θ m ω)) := fun m =>
    (stronglyMeasurable_comp_meanOp hg hg_meas (π := π) (hΘ_adapt m)).mono (ℱ.le _)
  have hF1_int : Integrable F1 P := Integrable.mono' hB1_int
    (stronglyMeasurable_const.mul (StronglyMeasurable.inner ((hΘm t).sub (hΘm s'))
      ((hm_g s).sub (hm_gb s)))).aestronglyMeasurable (Eventually.of_forall hpt1)
  have hF2_int : Integrable F2 P := Integrable.mono' hB2_int
    (stronglyMeasurable_const.mul (StronglyMeasurable.inner
      ((hΘm s').sub stronglyMeasurable_const) ((hm_g s).sub (hm_g s')))).aestronglyMeasurable
    (Eventually.of_forall hpt2)
  have hF3_int : Integrable F3 P := Integrable.mono' hB2_int
    (stronglyMeasurable_const.mul (StronglyMeasurable.inner
      ((hΘm s').sub stronglyMeasurable_const) ((hm_gb s').sub (hm_gb s)))).aestronglyMeasurable
    (Eventually.of_forall hpt3)
  have hF4_int : Integrable F4 P := hmix.1
  have hF123_int : Integrable (fun ω => F1 ω + F2 ω + F3 ω) P :=
    (hF1_int.add hF2_int).add hF3_int
  refine ⟨hF_split ▸ hF123_int.add hF4_int, ?_⟩
  rw [hF_split, integral_add (f := fun ω => F1 ω + F2 ω + F3 ω) (g := F4) hF123_int hF4_int,
    integral_add (f := fun ω => F1 ω + F2 ω) (g := F3) (hF1_int.add hF2_int) hF3_int,
    integral_add hF1_int hF2_int]
  have hi1 : ∫ ω, F1 ω ∂P ≤ (1 / c₁) * ∫ ω, ‖Θ t ω - Θ s' ω‖ ^ 2 ∂P +
      c₁ * L ^ 2 * ∫ ω, (‖Θ s ω‖ + σ) ^ 2 ∂P :=
    (integral_mono hF1_int hB1_int fun ω => le_of_abs_le (hpt1 ω)).trans_eq
      (by rw [integral_add ((hdiff_sq t s').const_mul _) (hσ_sq.const_mul _),
        integral_const_mul, integral_const_mul])
  have hi23 : ∀ {F : Ω → ℝ} (hF : Integrable F P)
      (hpt : ∀ ω, |F ω| ≤ (c₂ / 2) * L ^ 2 * ‖Θ s' ω - θStar‖ ^ 2 +
        (1 / (2 * c₂)) * ‖Θ s ω - Θ s' ω‖ ^ 2),
      ∫ ω, F ω ∂P ≤ (c₂ / 2) * L ^ 2 * ∫ ω, ‖Θ s' ω - θStar‖ ^ 2 ∂P +
        (1 / (2 * c₂)) * ∫ ω, ‖Θ s ω - Θ s' ω‖ ^ 2 ∂P := fun hF hpt =>
    (integral_mono hF hB2_int fun ω => le_of_abs_le (hpt ω)).trans_eq
      (by rw [integral_add ((hdist_sq s').const_mul _) ((hdiff_sq s s').const_mul _),
        integral_const_mul, integral_const_mul])
  have hi2 := hi23 hF2_int hpt2
  have hi3 := hi23 hF3_int hpt3
  have hi4 : ∫ ω, F4 ω ∂P ≤ α * ∫ ω, ‖Θ s' ω - θStar‖ * (‖Θ s' ω‖ + 1) ∂P := hmix.2
  dsimp only [s'] at hi1 hi2 hi3 hi4
  have hc2_sum : 1 / (2 * c₂) * ∫ ω, ‖Θ s ω - Θ (s - τMix) ω‖ ^ 2 ∂P +
      1 / (2 * c₂) * ∫ ω, ‖Θ s ω - Θ (s - τMix) ω‖ ^ 2 ∂P =
      1 / c₂ * ∫ ω, ‖Θ s ω - Θ (s - τMix) ω‖ ^ 2 ∂P := by ring
  linarith [hi1, hi2, hi3, hi4, hc2_sum]

/-- General Markovian quadratic one-step descent bound used by both repaired Lemma 10 and
exogenous delay-gated Markovian convergence. -/
theorem delayAdaptive_markov_quad_step_le {Ω : Type*} [CompleteSpace E] {mΩ : MeasurableSpace Ω}
    [MeasurableSpace O] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {o : ℕ → Ω → O} {κ : Kernel O O} [IsMarkovKernel κ] (hMC : IsMarkovChain ℱ o κ P)
    {g : E → O → E} {L σ μ α : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hg_meas : ∀ θ : E, StronglyMeasurable (g θ)) {π : Measure O} [IsProbabilityMeasure π]
    {θStar : E} (hroot : IsSARoot g π θStar) (hmono : IsStronglyMonotone g π θStar μ)
    {τMix s₂ t : ℕ} (hMix : IsMixingTime g κ π α τMix) (hs₂ : τMix ≤ s₂)
    (hstar : ‖θStar‖ ≤ σ) (hα0 : 0 ≤ α)
    (Θ : ℕ → Ω → E) (hΘ_adapt : ∀ m, StronglyMeasurable[ℱ m] (Θ m))
    (hΘ_sq : ∀ m, Integrable (fun ω => ‖Θ m ω‖ ^ 2) P)
    {c₀ c₁ c₂ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∫ ω, ‖Θ t ω - θStar + α • g (Θ s₂ ω) (o s₂ ω)‖ ^ 2 ∂P ≤
      (1 - 2 * α * μ + α * c₀ * L ^ 2) * ∫ ω, ‖Θ t ω - θStar‖ ^ 2 ∂P +
      (α / c₀) * ∫ ω, ‖Θ t ω - Θ s₂ ω‖ ^ 2 ∂P +
      2 * α * ((1 / c₁) * ∫ ω, ‖Θ t ω - Θ (s₂ - τMix) ω‖ ^ 2 ∂P +
        c₁ * L ^ 2 * ∫ ω, (‖Θ s₂ ω‖ + σ) ^ 2 ∂P +
        c₂ * L ^ 2 * ∫ ω, ‖Θ (s₂ - τMix) ω - θStar‖ ^ 2 ∂P +
        (1 / c₂) * ∫ ω, ‖Θ s₂ ω - Θ (s₂ - τMix) ω‖ ^ 2 ∂P +
        α * ∫ ω, ‖Θ (s₂ - τMix) ω - θStar‖ * (‖Θ (s₂ - τMix) ω‖ + 1) ∂P) +
      α ^ 2 * (4 * L ^ 2 * ∫ ω, ‖Θ s₂ ω - θStar‖ ^ 2 ∂P + 6 * L ^ 2 * σ ^ 2) := by
  have hΘm : ∀ m, StronglyMeasurable (Θ m) := fun m => (hΘ_adapt m).mono (ℱ.le m)
  have hr_t := delayAdaptive_integrable_sub_const_sq (hΘm t) (hΘ_sq t) θStar
  have hr_s₂ := delayAdaptive_integrable_sub_const_sq (hΘm s₂) (hΘ_sq s₂) θStar
  have hdiff_i := delayAdaptive_integrable_sub_sq (hΘm t) (hΘm s₂) (hΘ_sq t) (hΘ_sq s₂)
  have hcross := markov_cross_mixing_le hMC hg hg_meas hMix hs₂ (t := t) Θ hΘ_adapt hΘ_sq
    θStar 1 (by norm_num) c₁ c₂ hc₁ hc₂
  have hlip_int : Integrable (fun ω =>
      ⟪Θ t ω - θStar, meanOp g π (Θ s₂ ω) - meanOp g π (Θ t ω)⟫_ℝ) P := by
    have hm1 : StronglyMeasurable (fun ω => Θ t ω - θStar) :=
      (hΘm t).sub stronglyMeasurable_const
    have hm2 := ((stronglyMeasurable_comp_meanOp hg hg_meas (π := π) (hΘ_adapt s₂)).mono
      (ℱ.le _)).sub ((stronglyMeasurable_comp_meanOp hg hg_meas (π := π) (hΘ_adapt t)).mono
      (ℱ.le _))
    refine Integrable.mono' ((hr_t.const_mul (c₀ / 2 * L ^ 2)).add
      (hdiff_i.const_mul (1 / (2 * c₀)))) (hm1.inner hm2).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply]
    have hb := young_lip_inner_le (u := Θ t ω - θStar) (sign := 1) hc₀ (by norm_num)
      (by have h := norm_meanOp_sub_le (π := π) hg hg_meas (Θ s₂ ω) (Θ t ω)
          rwa [norm_sub_rev (Θ s₂ ω)] at h)
    simpa only [one_mul, Real.norm_eq_abs] using hb
  have hlip_bd : ∫ ω, ⟪Θ t ω - θStar, meanOp g π (Θ s₂ ω) - meanOp g π (Θ t ω)⟫_ℝ ∂P ≤
      (c₀ / 2) * L ^ 2 * ∫ ω, ‖Θ t ω - θStar‖ ^ 2 ∂P +
        (1 / (2 * c₀)) * ∫ ω, ‖Θ t ω - Θ s₂ ω‖ ^ 2 ∂P := by
    have hB : Integrable (fun ω =>
        (c₀ / 2) * L ^ 2 * ‖Θ t ω - θStar‖ ^ 2 + (1 / (2 * c₀)) * ‖Θ t ω - Θ s₂ ω‖ ^ 2) P :=
      (hr_t.const_mul ((c₀ / 2) * L ^ 2)).add (hdiff_i.const_mul (1 / (2 * c₀)))
    refine (integral_mono hlip_int hB fun ω => ?_).trans_eq
      (by rw [integral_add (hr_t.const_mul _) (hdiff_i.const_mul _),
        integral_const_mul, integral_const_mul])
    have hb := young_lip_inner_le (u := Θ t ω - θStar) (sign := 1) hc₀ (by norm_num)
      (by have h := norm_meanOp_sub_le (π := π) hg hg_meas (Θ s₂ ω) (Θ t ω)
          rwa [norm_sub_rev (Θ s₂ ω)] at h)
    simp only [one_mul] at hb; exact (le_abs_self _).trans hb
  have hLHS_int := integrable_add_smul_norm_sq ((hΘm t).sub stronglyMeasurable_const)
    ((stronglyMeasurable_comp_op (t := s₂) hMC.adapted hg hg_meas (hΘ_adapt s₂)).mono (ℱ.le _))
    hr_t (integrable_op_norm_sq (P := P) (t := s₂) hMC.adapted hg hg_meas (hΘ_adapt s₂)
      (hΘ_sq s₂)) (α := α)
  have hpt : ∀ ω, ‖Θ t ω - θStar + α • g (Θ s₂ ω) (o s₂ ω)‖ ^ 2 ≤
      (1 - 2 * α * μ) * ‖Θ t ω - θStar‖ ^ 2 +
      2 * α * ⟪Θ t ω - θStar, meanOp g π (Θ s₂ ω) - meanOp g π (Θ t ω)⟫_ℝ +
      2 * α * (1 * ⟪Θ t ω - θStar, g (Θ s₂ ω) (o s₂ ω) - meanOp g π (Θ s₂ ω)⟫_ℝ) +
      α ^ 2 * (4 * L ^ 2 * ‖Θ s₂ ω - θStar‖ ^ 2 + 6 * L ^ 2 * σ ^ 2) := fun ω => by
    have hexp : ‖Θ t ω - θStar + α • g (Θ s₂ ω) (o s₂ ω)‖ ^ 2 =
        ‖Θ t ω - θStar‖ ^ 2 + 2 * α * ⟪Θ t ω - θStar, g (Θ s₂ ω) (o s₂ ω)⟫_ℝ +
        α ^ 2 * ‖g (Θ s₂ ω) (o s₂ ω)‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    have hmono_ω := inner_sub_meanOp_ge hroot hmono (Θ t ω)
    rw [norm_sub_rev θStar (Θ t ω), ← neg_sub (Θ t ω) θStar, inner_neg_left] at hmono_ω
    have hsplit : ⟪Θ t ω - θStar, g (Θ s₂ ω) (o s₂ ω)⟫_ℝ =
        ⟪Θ t ω - θStar, meanOp g π (Θ t ω)⟫_ℝ +
        ⟪Θ t ω - θStar, meanOp g π (Θ s₂ ω) - meanOp g π (Θ t ω)⟫_ℝ +
        ⟪Θ t ω - θStar, g (Θ s₂ ω) (o s₂ ω) - meanOp g π (Θ s₂ ω)⟫_ℝ := by
      rw [← inner_add_right, ← inner_add_right]; congr 1; abel
    rw [hexp, hsplit]; nlinarith [norm_op_sq_le_sub hg hstar (Θ s₂ ω) (o s₂ ω), sq_nonneg α]
  have hT1 : Integrable (fun ω => (1 - 2 * α * μ) * ‖Θ t ω - θStar‖ ^ 2) P := hr_t.const_mul _
  have hT2 : Integrable (fun ω =>
      2 * α * ⟪Θ t ω - θStar, meanOp g π (Θ s₂ ω) - meanOp g π (Θ t ω)⟫_ℝ) P :=
    hlip_int.const_mul _
  have hT3 : Integrable (fun ω =>
      2 * α * (1 * ⟪Θ t ω - θStar, g (Θ s₂ ω) (o s₂ ω) - meanOp g π (Θ s₂ ω)⟫_ℝ)) P :=
    hcross.1.const_mul _
  have hT4 : Integrable (fun ω =>
      α ^ 2 * (4 * L ^ 2 * ‖Θ s₂ ω - θStar‖ ^ 2 + 6 * L ^ 2 * σ ^ 2)) P :=
    ((hr_s₂.const_mul _).add (integrable_const _)).const_mul _
  have hInt := integral_mono hLHS_int (((hT1.add hT2).add hT3).add hT4) fun ω => by
    simp only [Pi.add_apply]; exact hpt ω
  rw [integral_add' ((hT1.add hT2).add hT3) hT4, integral_add' (hT1.add hT2) hT3,
    integral_add' hT1 hT2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_add (hr_s₂.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, smul_eq_mul, Measure.real_def, measure_univ,
    ENNReal.toReal_one, one_mul] at hInt
  dsimp only [Pi.sub_apply] at hInt
  have hcross_val := hcross.2; simp only [one_mul] at hcross_val
  have h2_lip := mul_le_mul_of_nonneg_left hlip_bd (by linarith : 0 ≤ 2 * α)
  have h2_cr := mul_le_mul_of_nonneg_left hcross_val (by linarith : 0 ≤ 2 * α)
  have hdiv : 2 * α * ((1 / (2 * c₀)) * ∫ ω, ‖Θ t ω - Θ s₂ ω‖ ^ 2 ∂P) =
      (α / c₀) * ∫ ω, ‖Θ t ω - Θ s₂ ω‖ ^ 2 ∂P := by field_simp
  have hmul : 2 * α * ((c₀ / 2) * L ^ 2 * ∫ ω, ‖Θ t ω - θStar‖ ^ 2 ∂P) =
      α * c₀ * L ^ 2 * ∫ ω, ‖Θ t ω - θStar‖ ^ 2 ∂P := by ring
  linarith

/-- Repaired Lemma 10(i) (`lemma:tavg`): unconditionally for ALL `t ≥ τMix` (without `{I_t = 1}`
conditioning), `𝔼[K_{t,1}] ≤ (1 - 2αμ + 264 α² τMix L²) 𝔼[r_t²] + 526 α² τMix L² (ε + σ)²`. -/
theorem expect_adaptJ1_le {Ω : Type*} [CompleteSpace E] {mΩ : MeasurableSpace Ω}
    [MeasurableSpace O] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {o : ℕ → Ω → O} {κ : Kernel O O} [IsMarkovKernel κ] (hMC : IsMarkovChain ℱ o κ P)
    {g : E → O → E} {L σ μ α ε : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hg_meas : ∀ θ : E, StronglyMeasurable (g θ)) {π : Measure O} [IsProbabilityMeasure π]
    {θ₀ θStar : E} (hroot : IsSARoot g π θStar) (hmono : IsStronglyMonotone g π θStar μ)
    {τMix : ℕ} (hMix : IsMixingTime g κ π α τMix) (hL : 1 ≤ L) (hσ : 1 ≤ σ)
    (hstar : ‖θStar‖ ≤ σ) (hα0 : 0 ≤ α) (hε0 : 0 ≤ ε) (hεα : ε ≤ α)
    (hτMix : 1 ≤ τMix) (hα : α ≤ 1 / (12 * τMix * L ^ 2))
    (τ : ℕ → ℕ) {t : ℕ} (ht : τMix ≤ t) :
    ∫ ω, adaptJ1 α ε g θ₀ θStar τ (fun s => o s ω) t ∂P ≤
      (1 - 2 * α * μ + 264 * α ^ 2 * τMix * L ^ 2) *
        ∫ ω, ‖delayAdaptiveSeq α ε g θ₀ τ (fun s => o s ω) t - θStar‖ ^ 2 ∂P +
      526 * α ^ 2 * τMix * L ^ 2 * (ε + σ) ^ 2 := by
  let Θ : ℕ → Ω → E := fun m ω => delayAdaptiveSeq α ε g θ₀ τ (fun s => o s ω) m
  have hr_int := integrable_delayAdaptiveSeq_dist_sq (P := P) hMC.adapted hg hg_meas α ε θ₀
    θStar τ t
  by_cases hα0' : α = 0
  · subst hα0'
    simp only [adaptJ1_def, zero_smul, add_zero, mul_zero, zero_pow two_ne_zero]
    linarith [integral_nonneg (μ := P) fun ω => sq_nonneg ‖Θ t ω - θStar‖]
  · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα0')
    have hτ_pos : (0 : ℝ) < τMix := Nat.cast_pos.mpr hτMix
    have hΘ_adapt : ∀ m, StronglyMeasurable[ℱ m] (Θ m) := fun m =>
      stronglyMeasurable_delayAdaptiveSeq hMC.adapted hg hg_meas α ε θ₀ τ m
    have hΘ_sq : ∀ m, Integrable (fun ω => ‖Θ m ω‖ ^ 2) P := fun m =>
      integrable_delayAdaptiveSeq_norm_sq hMC.adapted hg hg_meas α ε θ₀ τ m
    have hquad := delayAdaptive_markov_quad_step_le hMC hg hg_meas hroot hmono hMix ht hstar hα0
      Θ hΘ_adapt hΘ_sq (t := t) (c₀ := α * τMix) (c₁ := 16 * α * τMix) (c₂ := α * τMix)
      (by positivity) (by positivity) (by positivity)
    have hαL2_12 : α * τMix * L ^ 2 ≤ 1 / 12 := by
      have hL2pos : 0 < L ^ 2 := by positivity
      have h1 := mul_le_mul_of_nonneg_right hα (show 0 ≤ (τMix : ℝ) * L ^ 2 by positivity)
      rw [show 1 / (12 * (τMix : ℝ) * L ^ 2) * ((τMix : ℝ) * L ^ 2) = 1 / 12 by field_simp] at h1
      linarith
    have hstep_d : α * τMix * L ≤ 1 / 4 := by
      nlinarith [mul_nonneg hα_pos.le hτ_pos.le, sq_nonneg (L - 1)]
    have hdrift_int := delayAdaptive_integrable_sub_sq ((hΘ_adapt t).mono (ℱ.le t))
      ((hΘ_adapt (t - τMix)).mono (ℱ.le _)) (hΘ_sq t) (hΘ_sq (t - τMix))
    have hdrift_bd : ∫ ω, ‖Θ t ω - Θ (t - τMix) ω‖ ^ 2 ∂P ≤
        32 * α ^ 2 * τMix ^ 2 * L ^ 2 * (∫ ω, ‖Θ t ω - θStar‖ ^ 2 ∂P + 4 * (ε + σ) ^ 2) :=
      (integral_mono hdrift_int ((hr_int.add (integrable_const _)).const_mul _) fun ω =>
        delayAdaptive_drift_norm_sq_le hg hα_pos.le hε0 τMix hstep_d θ₀ θStar hstar τ
          (fun s => o s ω) t).trans_eq (by rw [integral_const_mul, integral_add' hr_int
        (integrable_const _), integral_const, smul_eq_mul, Measure.real_def, measure_univ,
        ENNReal.toReal_one, one_mul])
    have hs'_int := integrable_delayAdaptiveSeq_dist_sq (P := P) hMC.adapted hg hg_meas α ε θ₀
      θStar τ (t - τMix)
    have hdist_s' : ∫ ω, ‖Θ (t - τMix) ω - θStar‖ ^ 2 ∂P ≤
        2 * ∫ ω, ‖Θ t ω - θStar‖ ^ 2 ∂P + 2 * ∫ ω, ‖Θ t ω - Θ (t - τMix) ω‖ ^ 2 ∂P :=
      (integral_mono hs'_int ((hr_int.const_mul 2).add (hdrift_int.const_mul 2)) fun ω => by
        simp only [Pi.add_apply]
        dsimp only [Θ]
        have h1 := norm_add_le (Θ t ω - θStar) (Θ (t - τMix) ω - Θ t ω)
        rw [show Θ t ω - θStar + (Θ (t - τMix) ω - Θ t ω) = Θ (t - τMix) ω - θStar by abel,
          norm_sub_rev (Θ (t - τMix) ω) (Θ t ω)] at h1
        nlinarith [norm_nonneg (Θ (t - τMix) ω - θStar),
          sq_nonneg (‖Θ t ω - θStar‖ - ‖Θ t ω - Θ (t - τMix) ω‖)]).trans_eq
        (by rw [integral_add' (hr_int.const_mul 2) (hdrift_int.const_mul 2),
          integral_const_mul, integral_const_mul])
    have hmix_bd := delayAdaptive_integral_sub_mul_norm_add_one_le
      ((hΘ_adapt (t - τMix)).mono (ℱ.le _)) hs'_int hσ hstar
    have hσ_bd := delayAdaptive_integral_norm_add_sq_le
      ((hΘ_adapt t).mono (ℱ.le t)) (hΘ_sq t) hr_int hstar
    set R := ∫ ω, ‖Θ t ω - θStar‖ ^ 2 ∂P
    have hR_nn : 0 ≤ R := integral_nonneg fun ω => sq_nonneg _
    have hβ_sq : σ ^ 2 ≤ (ε + σ) ^ 2 := by nlinarith
    have h1L2 : 1 ≤ L ^ 2 := by nlinarith
    have h1τ : (1 : ℝ) ≤ τMix := Nat.one_le_cast.mpr hτMix
    have hατL_small : 32 * α ^ 2 * τMix ^ 2 * L ^ 2 ≤ 2 / 9 := by
      have hsq : α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 4 ≤ 1 / 144 := by
        calc α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 4 = (α * (τMix : ℝ) * L ^ 2) ^ 2 := by ring
          _ ≤ (1 / 12 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hαL2_12 2
          _ = 1 / 144 := by norm_num
      have h1 : α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 ≤ α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 4 :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg L]) (by positivity)
      linarith
    have ht1 : (1 / (16 * α * τMix)) * ∫ ω, ‖Θ t ω - Θ (t - τMix) ω‖ ^ 2 ∂P ≤
        2 * α * τMix * L ^ 2 * (R + 4 * (ε + σ) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hdrift_bd (by positivity : 0 ≤ 1 / (16 * α * τMix))
      rwa [← mul_assoc, show (1 / (16 * α * τMix)) * (32 * α ^ 2 * τMix ^ 2 * L ^ 2) =
        2 * α * τMix * L ^ 2 by field_simp; norm_num] at this
    have ht4 : (1 / (α * τMix)) * ∫ ω, ‖Θ t ω - Θ (t - τMix) ω‖ ^ 2 ∂P ≤
        32 * α * τMix * L ^ 2 * (R + 4 * (ε + σ) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hdrift_bd (by positivity : 0 ≤ 1 / (α * τMix))
      rwa [← mul_assoc, show (1 / (α * τMix)) * (32 * α ^ 2 * τMix ^ 2 * L ^ 2) =
        32 * α * τMix * L ^ 2 by field_simp] at this
    have h3s' : ∫ ω, ‖Θ (t - τMix) ω - θStar‖ ^ 2 ∂P ≤ 3 * R + 4 * (ε + σ) ^ 2 := by
      have hR4_nn : 0 ≤ R + 4 * (ε + σ) ^ 2 := add_nonneg hR_nn (by positivity)
      have h0 : 2 * (32 * α ^ 2 * τMix ^ 2 * L ^ 2 * (R + 4 * (ε + σ) ^ 2)) ≤
          (4 / 9 : ℝ) * (R + 4 * (ε + σ) ^ 2) := by
        calc 2 * (32 * α ^ 2 * τMix ^ 2 * L ^ 2 * (R + 4 * (ε + σ) ^ 2))
            = (2 * (32 * α ^ 2 * τMix ^ 2 * L ^ 2)) * (R + 4 * (ε + σ) ^ 2) := by ring
          _ ≤ (4 / 9 : ℝ) * (R + 4 * (ε + σ) ^ 2) :=
              mul_le_mul_of_nonneg_right (by linarith) hR4_nn
      have h2 : 2 * ∫ ω, ‖Θ t ω - Θ (t - τMix) ω‖ ^ 2 ∂P ≤
          (4 / 9 : ℝ) * (R + 4 * (ε + σ) ^ 2) :=
        (mul_le_mul_of_nonneg_left hdrift_bd zero_le_two).trans h0
      linarith [hdist_s', sq_nonneg (ε + σ)]
    have ht2 : 16 * α * τMix * L ^ 2 * ∫ ω, (‖Θ t ω‖ + σ) ^ 2 ∂P ≤
        16 * α * τMix * L ^ 2 * (4 * R + 6 * (ε + σ) ^ 2) := by
      refine mul_le_mul_of_nonneg_left (hσ_bd.trans ?_) (by positivity)
      linarith [hβ_sq]
    have ht3 : α * τMix * L ^ 2 * ∫ ω, ‖Θ (t - τMix) ω - θStar‖ ^ 2 ∂P ≤
        α * τMix * L ^ 2 * (3 * R + 4 * (ε + σ) ^ 2) :=
      mul_le_mul_of_nonneg_left h3s' (by positivity)
    have ht5 : α * ∫ ω, ‖Θ (t - τMix) ω - θStar‖ * (‖Θ (t - τMix) ω‖ + 1) ∂P ≤
        α * τMix * L ^ 2 * (6 * R + 9 * (ε + σ) ^ 2) := by
      have h1 : 2 * (3 * R + 4 * (ε + σ) ^ 2) + σ ^ 2 ≤ 6 * R + 9 * (ε + σ) ^ 2 := by
        linarith only [hβ_sq]
      have h2 := hmix_bd.trans (add_le_add (mul_le_mul_of_nonneg_left h3s' zero_le_two) le_rfl)
      have h1τL : 1 ≤ (τMix : ℝ) * L ^ 2 :=
        one_le_mul_of_one_le_of_one_le h1τ h1L2
      have h69_nn : 0 ≤ 6 * R + 9 * (ε + σ) ^ 2 :=
        add_nonneg (mul_nonneg (by norm_num) hR_nn) (mul_nonneg (by norm_num) (sq_nonneg _))
      calc α * ∫ ω, ‖Θ (t - τMix) ω - θStar‖ * (‖Θ (t - τMix) ω‖ + 1) ∂P
          ≤ α * (6 * R + 9 * (ε + σ) ^ 2) :=
            mul_le_mul_of_nonneg_left (h2.trans h1) hα_pos.le
        _ ≤ α * (((τMix : ℝ) * L ^ 2) * (6 * R + 9 * (ε + σ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h69_nn h1τL) hα_pos.le
        _ = α * τMix * L ^ 2 * (6 * R + 9 * (ε + σ) ^ 2) := by ring
    have hmid : (1 / (16 * α * τMix)) * ∫ ω, ‖Θ t ω - Θ (t - τMix) ω‖ ^ 2 ∂P +
        16 * α * τMix * L ^ 2 * ∫ ω, (‖Θ t ω‖ + σ) ^ 2 ∂P +
        α * τMix * L ^ 2 * ∫ ω, ‖Θ (t - τMix) ω - θStar‖ ^ 2 ∂P +
        (1 / (α * τMix)) * ∫ ω, ‖Θ t ω - Θ (t - τMix) ω‖ ^ 2 ∂P +
        α * ∫ ω, ‖Θ (t - τMix) ω - θStar‖ * (‖Θ (t - τMix) ω‖ + 1) ∂P ≤
        107 * α * τMix * L ^ 2 * R + 245 * α * τMix * L ^ 2 * (ε + σ) ^ 2 := by
      linarith only [ht1, ht2, ht3, ht4, ht5]
    have hself : (α / (α * τMix)) * ∫ ω, ‖Θ t ω - Θ t ω‖ ^ 2 ∂P = 0 := by simp
    have h2_mid := mul_le_mul_of_nonneg_left hmid (by positivity : 0 ≤ 2 * α)
    have hsq_tail : α ^ 2 * (4 * L ^ 2 * R + 6 * L ^ 2 * σ ^ 2) ≤
        4 * α ^ 2 * τMix * L ^ 2 * R + 6 * α ^ 2 * τMix * L ^ 2 * (ε + σ) ^ 2 := by
      have hA : 4 * α ^ 2 * L ^ 2 * R ≤ 4 * α ^ 2 * τMix * L ^ 2 * R := by
        have h := le_mul_of_one_le_right hR_nn h1τ
        have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 4 * α ^ 2 * L ^ 2 by positivity)
        linarith only [h']
      have hB : 6 * α ^ 2 * L ^ 2 * σ ^ 2 ≤ 6 * α ^ 2 * τMix * L ^ 2 * (ε + σ) ^ 2 := by
        have h := (hβ_sq.trans (le_mul_of_one_le_left (sq_nonneg _) h1τ))
        have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 6 * α ^ 2 * L ^ 2 by positivity)
        linarith only [h']
      linarith only [hA, hB]
    have hcomb : ∫ ω, ‖Θ t ω - θStar + α • g (Θ t ω) (o t ω)‖ ^ 2 ∂P ≤
        (1 - 2 * α * μ + 219 * α ^ 2 * τMix * L ^ 2) * R +
        496 * α ^ 2 * τMix * L ^ 2 * (ε + σ) ^ 2 := by
      rw [hself, add_zero] at hquad
      dsimp only [R]
      linarith only [hquad, h2_mid, hsq_tail]
    have hR_le : 219 * α ^ 2 * τMix * L ^ 2 * R ≤ 264 * α ^ 2 * τMix * L ^ 2 * R := by
      have h := mul_le_mul_of_nonneg_right (show 0 ≤ α ^ 2 * τMix * L ^ 2 by positivity) hR_nn
      linarith only [h]
    have hE_le : 496 * α ^ 2 * τMix * L ^ 2 * (ε + σ) ^ 2 ≤
        526 * α ^ 2 * τMix * L ^ 2 * (ε + σ) ^ 2 := by
      have h := mul_le_mul_of_nonneg_right (show 0 ≤ α ^ 2 * τMix * L ^ 2 by positivity)
        (sq_nonneg (ε + σ))
      linarith only [h]
    simpa only [adaptJ1_def] using hcomb.trans (by linarith only [hR_le, hE_le])

/-- Repaired pathwise Lemma 10(ii) (`lemma:tavg`) on `updateGate t`. -/
theorem adaptJ2_on_gate_le {g : E → O → E} {L σ α ε : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hε : 0 ≤ ε) (θ₀ θStar : E) (hstar : ‖θStar‖ ≤ σ) (τ : ℕ → ℕ) (o : ℕ → O) {t : ℕ}
    (hgate : updateGate α ε g θ₀ τ o t) :
    adaptJ2 α ε g θ₀ τ o t ≤
      16 * L ^ 2 * ‖delayAdaptiveSeq α ε g θ₀ τ o t - θStar‖ ^ 2 + 24 * L ^ 2 * (ε + σ) ^ 2 := by
  let θ := delayAdaptiveSeq α ε g θ₀ τ o
  have h1 : ‖adaptErr α ε g θ₀ τ o t‖ ≤ 2 * L * ‖θ t‖ + 2 * L * (ε + σ) := by
    rw [adaptErr_def]
    calc ‖g (θ t) (o t) - g (θ (t - τ t)) (o (t - τ t))‖
        ≤ ‖g (θ t) (o t) - g (θ t) (o (t - τ t))‖ +
            ‖g (θ t) (o (t - τ t)) - g (θ (t - τ t)) (o (t - τ t))‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (‖g (θ t) (o t)‖ + ‖g (θ t) (o (t - τ t))‖) +
            ‖g (θ t) (o (t - τ t)) - g (θ (t - τ t)) (o (t - τ t))‖ := by
          gcongr; exact norm_sub_le (g (θ t) (o t)) (g (θ t) (o (t - τ t)))
      _ ≤ 2 * L * (‖θ t‖ + σ) + L * ε := by
          linarith [hg.2.2.2 (θ t) (o t), hg.2.2.2 (θ t) (o (t - τ t)), hg.2.2.1 (θ t)
            (θ (t - τ t)) (o (t - τ t)),
            mul_le_mul_of_nonneg_left ((updateGate_iff ..).mp hgate) hg.1.le]
      _ ≤ 2 * L * ‖θ t‖ + 2 * L * (ε + σ) := by nlinarith [hg.1]
  have hsq : adaptJ2 α ε g θ₀ τ o t ≤ (2 * L * ‖θ t‖ + 2 * L * (ε + σ)) ^ 2 := by
    rw [adaptJ2_def]; nlinarith [norm_nonneg (adaptErr α ε g θ₀ τ o t)]
  have h3 := norm_sq_le_two_sub_sq_add (θ := θ t) (θStar := θStar)
  have hst : ‖θStar‖ ^ 2 ≤ σ ^ 2 := by nlinarith [norm_nonneg θStar]
  have hσβ : σ ^ 2 ≤ (ε + σ) ^ 2 := by nlinarith [hg.2.1]
  nlinarith [sq_nonneg (2 * L * ‖θ t‖ - 2 * L * (ε + σ)), sq_nonneg L]

end InitialAndLemma10

end Papers.arxiv_2402_11800
