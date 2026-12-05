module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Zhong, Per Johansson, Junni L. Zhang,
   "A Two-stage Inference Procedure for Sample Local Average Treatment Effects in Randomized
   Experiments", arXiv:2409.13300 (v1), https://arxiv.org/abs/2409.13300. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_13300.Defs

/-!
# Auxiliary Asymptotic and Finite-Population Lemmas (Lemmas S1–S4)

Formalizes Section S2 of Zhong, Johansson, and Zhang (`arXiv:2409.13300v1`): Lemma S1, Lemma S2,
Lemma S3, and Lemma S4 (`\label{conditions_imply}`, with the repaired
`NonDegenerateVarA` guard documented in `Papers/arxiv_2409_13300/README.md` under
`## Formalization Notes`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2409_13300

/-! ### 1. Lemma S1: Transfer of `o_p` Convergence from CRE to ReM -/

/-- Transfer `o_p` convergence of events from `creSubsetMeasure` to `remMeasure`. -/
theorem tendsto_remMeasure_real_of_creSubsetMeasure {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} (n₁ : ℕ → ℕ) (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)) (a : ℝ) {p_a : ℝ}
    (hp_a : 0 < p_a) (hpa : Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      (remEvent (n₁ n) (x n) a)) atTop (𝓝 p_a)) (B : ∀ n, Set (ι n → Bool))
    (hB : Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real (B n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real (B n)) atTop (𝓝 0) := by
  simp_rw [remMeasure_def]
  exact tendsto_cond_measureReal_of_tendsto_zero (fun n ↦ creSubsetMeasure (ι n) (n₁ n))
    (fun n ↦ remEvent (n₁ n) (x n) a) B (fun _ ↦ MeasurableSet.of_discrete) hp_a hpa hB

/-- Any `o_p(n ^ k)` sequence under CRE is also `o_p(n ^ k)` under ReM. -/
theorem tendsto_remMeasure_real_abs_div_ge {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    (n₁ : ℕ → ℕ) (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)) (a : ℝ) {p_a : ℝ} (hp_a : 0 < p_a)
    (hpa : Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real (remEvent (n₁ n) (x n) a))
      atTop (𝓝 p_a)) (U : ∀ n, (ι n → Bool) → ℝ) (k : ℝ)
    (hU : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ |U n Z| / (Fintype.card (ι n) : ℝ) ^ k}) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ |U n Z| / (Fintype.card (ι n) : ℝ) ^ k}) atTop (𝓝 0) :=
  tendsto_remMeasure_real_of_creSubsetMeasure n₁ x a hp_a hpa _ (hU ε hε)

/-- General scaling transfer: `U n / r n = o_p(1)` under CRE implies the same under ReM. -/
theorem tendsto_remMeasure_real_abs_div_scale_ge {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    (n₁ : ℕ → ℕ) (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)) (a : ℝ) {p_a : ℝ} (hp_a : 0 < p_a)
    (hpa : Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real (remEvent (n₁ n) (x n) a))
      atTop (𝓝 p_a)) (U : ∀ n, (ι n → Bool) → ℝ) (r : ℕ → ℝ)
    (hU : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ |U n Z / r n|}) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real {Z | ε ≤ |U n Z / r n|}) atTop (𝓝 0) :=
  tendsto_remMeasure_real_of_creSubsetMeasure n₁ x a hp_a hpa _ (hU ε hε)

/-! ### 2. Lemma S2: Continuity of Truncated Gaussian Mixture Quantiles -/

/-- Continuity of `ρ ↦ truncGaussianMixQuantile K a α ρ` on `[0, 1]`. -/
theorem continuousOn_lambda {K : ℕ} {a α : ℝ} (hK : 0 < K) (ha : 0 < a) (hα0 : 0 < α)
    (hα1 : α < 1) : ContinuousOn (truncGaussianMixQuantile K a α) (Icc 0 1) :=
  continuousOn_truncGaussianMixQuantile hK ha hα0 hα1

/-- Filter convergence of `truncGaussianMixQuantile K a α (ρ i)` along a sequence in `[0, 1]`. -/
theorem tendsto_lambda {K : ℕ} {a α : ℝ} (hK : 0 < K) (ha : 0 < a) (hα0 : 0 < α) (hα1 : α < 1)
    {ι : Type*} {l : Filter ι} {ρ : ι → ℝ} {ρ₀ : ℝ} (hρ_mem : ∀ᶠ i in l, ρ i ∈ Icc (0 : ℝ) 1)
    (hρ₀ : ρ₀ ∈ Icc (0 : ℝ) 1) (hρ : Tendsto ρ l (𝓝 ρ₀)) :
    Tendsto (fun i ↦ truncGaussianMixQuantile K a α (ρ i)) l
      (𝓝 (truncGaussianMixQuantile K a α ρ₀)) :=
  tendsto_truncGaussianMixQuantile hK ha hα0 hα1 hρ_mem hρ₀ hρ

/-! ### 3. Asymptotic Helpers and Lemma S3: Consistency of `τ̂_W` and `τ̂_{W|x}` -/

private lemma tendsto_prop_control {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {n₁ : ℕ → ℕ}
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {p₁ : ℝ}
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁)) :
    Tendsto (fun n ↦ ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) / (Fintype.card (ι n) : ℝ))
      atTop (𝓝 (1 - p₁)) := by
  refine (tendsto_const_nhds.sub hprop).congr' ?_
  filter_upwards [hnN.eventually (eventually_ge_atTop 1)] with n hN
  rw [Nat.cast_sub (hle n), sub_div, div_self (Nat.cast_ne_zero.mpr (by omega))]

private lemma tendsto_mul_card_atTop {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (m : ℕ → ℕ)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop) {p : ℝ} (hp : 0 < p)
    (hm : Tendsto (fun n ↦ (m n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p)) :
    Tendsto m atTop atTop := by
  refine tendsto_natCast_atTop_iff.mp ((hm.pos_mul_atTop hp
    (tendsto_natCast_atTop_atTop.comp hnN)).congr' ?_)
  filter_upwards [hnN.eventually (eventually_ge_atTop 1)] with n hN
  rw [Function.comp_apply, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]

private lemma tendsto_armSize_atTop {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {n₁ : ℕ → ℕ}
    (z : Bool) (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {p₁ : ℝ} (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1)
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁)) :
    Tendsto (fun n ↦ if z then n₁ n else Fintype.card (ι n) - n₁ n) atTop atTop := by
  cases z <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact tendsto_mul_card_atTop _ hnN (sub_pos.mpr hp₁.2) (tendsto_prop_control hnN hle hprop)
  · exact tendsto_mul_card_atTop n₁ hnN hp₁.1 hprop

private lemma tendsto_sum_zero {α : Type*} [Fintype α] (f : α → ℕ → ℝ)
    (hf : ∀ a, Tendsto (f a) atTop (𝓝 0)) : Tendsto (fun n ↦ ∑ a : α, f a n) atTop (𝓝 0) := by
  simpa only [Finset.sum_const, nsmul_zero] using tendsto_finsetSum univ fun a _ ↦ hf a

private lemma unit_interval_sampleVar_le_two {ι : Type*} (s : Finset ι) (y : ι → ℝ)
    (hy : ∀ i ∈ s, 0 ≤ y i ∧ y i ≤ 1) :
    (∑ i ∈ s, (y i - (∑ j ∈ s, y j) / (s.card : ℝ)) ^ 2) / ((s.card : ℝ) - 1) ≤ 2 := by
  rcases lt_or_ge s.card 2 with hlt | hge
  · interval_cases hc : s.card; · rw [card_eq_zero.mp hc]; norm_num
    · norm_num
  · have hm1 : (0 : ℝ) < (s.card : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hge)
    have hcard : (0 : ℝ) < (s.card : ℝ) := by linarith
    have hm0 : 0 ≤ (∑ j ∈ s, y j) / s.card :=
      div_nonneg (sum_nonneg fun i hi ↦ (hy i hi).1) hcard.le
    have hm1_le : (∑ j ∈ s, y j) / s.card ≤ 1 := (div_le_one hcard).mpr
      ((sum_le_sum fun i hi ↦ (hy i hi).2).trans_eq (by simp))
    have hterm : ∀ i ∈ s, (y i - (∑ j ∈ s, y j) / s.card) ^ 2 ≤ 1 := fun i hi ↦ by
      rw [sq_le_one_iff_abs_le_one, abs_le]; constructor <;> linarith [(hy i hi).1, (hy i hi).2]
    rw [div_le_iff₀ hm1]
    have hsum := (sum_le_sum hterm).trans_eq (by simp : (∑ _ ∈ s, (1 : ℝ)) = s.card)
    nlinarith [show (2 : ℝ) ≤ s.card by exact_mod_cast hge]

/-- Consistency of `τ̂_W` for `τ_W` under complete randomization. -/
theorem tendsto_creSubsetMeasure_tauHatW_sub {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (n₁ : ℕ → ℕ) (W₁ W₀ : ∀ n, ι n → Bool)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) (hprop : ∃ p₁ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ |fpDiffInMeans Z (wReal (W₁ n)) (wReal (W₀ n)) - tauW (W₁ n) (W₀ n)|})
      atTop (𝓝 0) := by
  obtain ⟨p₁, hp₁, hprop_lim⟩ := hprop
  have hn₁ := tendsto_mul_card_atTop n₁ hnN hp₁.1 hprop_lim
  have hn₀ := tendsto_mul_card_atTop _ hnN (sub_pos.mpr hp₁.2)
    (tendsto_prop_control hnN hle hprop_lim)
  have hbd : Tendsto (fun n ↦
      (2 / (n₁ n : ℝ) + 2 / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) / ε ^ 2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, add_zero, zero_div] using
      (((tendsto_one_div_atTop_nhds_zero_nat.comp hn₁).const_mul (2 : ℝ)).add
        ((tendsto_one_div_atTop_nhds_zero_nat.comp hn₀).const_mul (2 : ℝ))).div_const (ε ^ 2)
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hbd
  filter_upwards [hn₁.eventually (eventually_ge_atTop 1),
    hn₀.eventually (eventually_ge_atTop 1)] with n h1n h0n
  have hm := creSubsetMeasure_real_abs_ge_le (n₁ n)
    (fun Z ↦ fpDiffInMeans Z (wReal (W₁ n)) (wReal (W₀ n)) - tauW (W₁ n) (W₀ n)) hε
  simp_rw [tauW_def] at hm ⊢
  rw [integral_sq_sub_diffInMeans_creSubsetMeasure h1n (by have := hle n; omega)] at hm
  refine hm.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg ε))
  have hw2 : ∀ W : ι n → Bool, fpVar (wReal W) ≤ 2 := fun W ↦ by
    simpa [fpVar_eq_sum_sq, fpMean_def] using unit_interval_sampleVar_le_two univ (wReal W)
      fun i _ ↦ by rw [wReal_apply]; split_ifs <;> norm_num
  have hsub : neymanVar (n₁ n) (wReal (W₁ n)) (wReal (W₀ n)) ≤ fpVar (wReal (W₁ n)) / (n₁ n : ℝ) +
      fpVar (wReal (W₀ n)) / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) := by
    rw [neymanVar_def]; exact sub_le_self _ (div_nonneg (fpVar_nonneg _) (Nat.cast_nonneg _))
  exact hsub.trans (add_le_add (div_le_div_of_nonneg_right (hw2 _) (Nat.cast_nonneg _))
    (div_le_div_of_nonneg_right (hw2 _) (Nat.cast_nonneg _)))

/-- Consistency of `τ̂_W` for `τ_W` under Mahalanobis rerandomization (via Lemma S1). -/
theorem tendsto_remMeasure_tauHatW_sub {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    (n₁ : ℕ → ℕ) (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)) (a : ℝ) {p_a : ℝ} (hp_a : 0 < p_a)
    (hpa : Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real (remEvent (n₁ n) (x n) a))
      atTop (𝓝 p_a)) (W₁ W₀ : ∀ n, ι n → Bool)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) (hprop : ∃ p₁ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ |fpDiffInMeans Z (wReal (W₁ n)) (wReal (W₀ n)) - tauW (W₁ n) (W₀ n)|})
      atTop (𝓝 0) :=
  tendsto_remMeasure_real_of_creSubsetMeasure n₁ x a hp_a hpa _
    (tendsto_creSubsetMeasure_tauHatW_sub n₁ W₁ W₀ hnN hle hprop hε)

section MatrixNormBounds

open scoped Matrix.Norms.Elementwise

private lemma tendsto_measureReal_continuousAt {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {E F : Type*} [NormedAddCommGroup E] [PseudoMetricSpace F]
    (n₁ : ℕ → ℕ) (M : ∀ n, (ι n → Bool) → E) (S : E)
    (hM : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | δ ≤ ‖M n Z - S‖}) atTop (𝓝 0)) {f : E → F} (hf : ContinuousAt f S)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ dist (f (M n Z)) (f S)}) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf ε hε
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_) (hM δ hδ)
  refine measureReal_mono fun Z hZ ↦ ?_
  simp only [Set.mem_ofPred_eq] at hZ ⊢; by_contra! hlt
  exact (hball (by rwa [dist_eq_norm])).not_ge hZ

/-- Matrix elementwise-sup-norm `o_p(1)` convergence of `armCovX Z (x n) z` to `covMatrixX (x n)`
under CRE. -/
theorem tendsto_creSubsetMeasure_armCovX_sub_covMatrixX {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} (n₁ : ℕ → ℕ) (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)) (z : Bool)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) (hprop : ∃ p₁ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁))
    (hSxx : ∃ Sxx : Matrix (Fin K) (Fin K) ℝ,
      Sxx.PosDef ∧ Tendsto (fun n ↦ covMatrixX (x n)) atTop (𝓝 Sxx))
    (hcent : ∀ n, IsCenteredCovariates (x n))
    (hmaxX : Tendsto (fun n ↦ fpMaxSq (fun i ↦ ‖x n i‖) / (Fintype.card (ι n) : ℝ))
      atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ ‖armCovX Z (x n) z - covMatrixX (x n)‖}) atTop (𝓝 0) := by
  obtain ⟨p₁, hp₁, hprop_lim⟩ := hprop; obtain ⟨Sxx, _, hSxx_lim⟩ := hSxx
  have hn_z := tendsto_armSize_atTop z hnN hle hp₁ hprop_lim
  have hrat : Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) /
      ((if z then n₁ n else Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) atTop
      (𝓝 (if z then p₁⁻¹ else (1 - p₁)⁻¹)) := by
    cases z <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ((tendsto_prop_control hnN hle hprop_lim).inv₀
        (sub_pos.mpr hp₁.2).ne').congr fun _ ↦ inv_div _ _
    · exact (hprop_lim.inv₀ hp₁.1.ne').congr fun _ ↦ inv_div _ _
  have hsum := tendsto_sum_zero (fun (p : Fin K × Fin K) n ↦
      (creSubsetMeasure (ι n) (n₁ n)).real
        {Z | ε ≤ |armCovX Z (x n) z p.1 p.2 - covMatrixX (x n) p.1 p.2|}) fun p ↦ by
    have hmax_z : Tendsto (fun n ↦ fpMaxSq (fun i ↦ x n i p.1 - fpMean (fun j ↦ x n j p.1)) /
        ((if z then n₁ n else Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero' (.of_forall fun _ ↦ div_nonneg (fpMaxSq_nonneg _) (Nat.cast_nonneg _))
        ?_ (by simpa [zero_mul] using hmaxX.mul hrat)
      filter_upwards [hnN.eventually (eventually_ge_atTop 1)] with n hN
      rw [div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Nat.cast_ite]
      have hden : (0 : ℝ) ≤ if z then (n₁ n : ℝ) else ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) := by
        split_ifs <;> positivity
      refine div_le_div_of_nonneg_right ((fpMaxSq_le_iff (fpMaxSq_nonneg _)).mpr fun i ↦ ?_) hden
      rw [(IsCenteredCovariates_def (x n)).mp (hcent n) p.1, sub_zero]
      have hle_i := PiLp.norm_apply_le (x n i) p.1; rw [Real.norm_eq_abs] at hle_i
      have hsq : ((x n i) p.1) ^ 2 ≤ ‖x n i‖ ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle_i 2
      exact hsq.trans (sq_le_fpMaxSq (fun j ↦ ‖x n j‖) i)
    have hvar_b : ∀ᶠ n in atTop, fpVar (fun i ↦ x n i p.2) ≤ Sxx p.2 p.2 + 1 := by
      have hbb : Tendsto (fun n ↦ covMatrixX (x n) p.2 p.2) atTop (𝓝 (Sxx p.2 p.2)) :=
        ((continuous_apply p.2).comp (continuous_apply p.2) :
          Continuous fun M : Matrix (Fin K) (Fin K) ℝ ↦ M p.2 p.2).continuousAt.tendsto.comp
          hSxx_lim
      filter_upwards [(tendsto_order.1 hbb).2 (Sxx p.2 p.2 + 1) (by linarith)] with n hn
      simpa only [covMatrixX_apply, fpVar_def] using hn.le
    refine (tendsto_creSubsetMeasure_armCov_sub_ge n₁ (fun n i ↦ x n i p.1)
      (fun n i ↦ x n i p.2) z hn_z (.of_forall hle) hmax_z hvar_b hε).congr fun n ↦ ?_
    simp only [armCovX_apply, covMatrixX_apply]
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_) hsum
  refine (measureReal_mono ?_).trans (measureReal_iUnion_fintype_le _)
  intro Z hZ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hZ ⊢; by_contra! hlt
  exact ((Matrix.norm_lt_iff hε).mpr fun a b ↦ hlt (a, b)).not_ge hZ

/-- Matrix elementwise-sup-norm `o_p(1)` convergence of `armCovX Z (x n) z` to `Sxx` under CRE. -/
theorem tendsto_creSubsetMeasure_armCovX_sub_limit {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} (n₁ : ℕ → ℕ) (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)) (z : Bool)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) (hprop : ∃ p₁ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁))
    {Sxx : Matrix (Fin K) (Fin K) ℝ} (hSxx_pd : Sxx.PosDef)
    (hSxx_lim : Tendsto (fun n ↦ covMatrixX (x n)) atTop (𝓝 Sxx))
    (hcent : ∀ n, IsCenteredCovariates (x n))
    (hmaxX : Tendsto (fun n ↦ fpMaxSq (fun i ↦ ‖x n i‖) / (Fintype.card (ι n) : ℝ))
      atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ ‖armCovX Z (x n) z - Sxx‖}) atTop (𝓝 0) := by
  have hdet : ∀ᶠ n in atTop, ‖covMatrixX (x n) - Sxx‖ < ε / 2 :=
    (Metric.tendsto_nhds.mp hSxx_lim (ε / 2) (half_pos hε)).mono fun n hn ↦ by rwa [← dist_eq_norm]
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_creSubsetMeasure_armCovX_sub_covMatrixX n₁ x z hnN hle hprop
      ⟨Sxx, hSxx_pd, hSxx_lim⟩ hcent hmaxX (half_pos hε))
  filter_upwards [hdet] with n hdn; refine measureReal_mono fun Z hZ ↦ ?_
  simp only [Set.mem_ofPred_eq] at hZ ⊢
  linarith [norm_sub_le_norm_sub_add_norm_sub (armCovX Z (x n) z) (covMatrixX (x n)) Sxx]

/-- Matrix elementwise-sup-norm `o_p(1)` convergence of `(armCovX Z (x n) z)⁻¹` to `Sxx⁻¹`
under CRE. -/
theorem tendsto_creSubsetMeasure_armCovX_inv_sub {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} (n₁ : ℕ → ℕ) (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)) (z : Bool)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) (hprop : ∃ p₁ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁))
    {Sxx : Matrix (Fin K) (Fin K) ℝ} (hSxx_pd : Sxx.PosDef)
    (hSxx_lim : Tendsto (fun n ↦ covMatrixX (x n)) atTop (𝓝 Sxx))
    (hcent : ∀ n, IsCenteredCovariates (x n))
    (hmaxX : Tendsto (fun n ↦ fpMaxSq (fun i ↦ ‖x n i‖) / (Fintype.card (ι n) : ℝ))
      atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ ‖(armCovX Z (x n) z)⁻¹ - Sxx⁻¹‖}) atTop (𝓝 0) := by
  have hinv_cont : ContinuousAt Ring.inverse Sxx.det := by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hSxx_pd.det_pos.ne'
  simpa only [dist_eq_norm] using tendsto_measureReal_continuousAt n₁
    (fun n Z ↦ armCovX Z (x n) z) Sxx (fun _ hδ ↦ tendsto_creSubsetMeasure_armCovX_sub_limit
      n₁ x z hnN hle hprop hSxx_pd hSxx_lim hcent hmaxX hδ) (continuousAt_matrix_inv Sxx hinv_cont)
    hε

/-- Eventual invertibility of `armCovX Z (x n) z` with probability tending to `1` under CRE. -/
theorem tendsto_creSubsetMeasure_not_isUnit_det_armCovX {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} (n₁ : ℕ → ℕ) (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)) (z : Bool)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) (hprop : ∃ p₁ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁))
    (hSxx : ∃ Sxx : Matrix (Fin K) (Fin K) ℝ,
      Sxx.PosDef ∧ Tendsto (fun n ↦ covMatrixX (x n)) atTop (𝓝 Sxx))
    (hcent : ∀ n, IsCenteredCovariates (x n))
    (hmaxX : Tendsto (fun n ↦ fpMaxSq (fun i ↦ ‖x n i‖) / (Fintype.card (ι n) : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ¬ IsUnit (armCovX Z (x n) z).det}) atTop (𝓝 0) := by
  obtain ⟨Sxx, hSxx_pd, hSxx_lim⟩ := hSxx
  have hdet_c : Continuous fun M : Matrix (Fin K) (Fin K) ℝ ↦ M.det :=
    Continuous.matrix_det continuous_id
  have hlim := tendsto_measureReal_continuousAt n₁ (fun n Z ↦ armCovX Z (x n) z) Sxx
    (fun _ hδ ↦ tendsto_creSubsetMeasure_armCovX_sub_limit n₁ x z hnN hle hprop hSxx_pd hSxx_lim
      hcent hmaxX hδ) hdet_c.continuousAt hSxx_pd.det_pos
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_) hlim
  refine measureReal_mono fun Z hZ ↦ ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq] at hZ ⊢; by_contra! hlt
  exact hZ (isUnit_iff_ne_zero.mpr (by linarith [(abs_lt.mp hlt).1] :
    0 < (armCovX Z (x n) z).det).ne')

end MatrixNormBounds

private lemma armCovariateCov_eq_armCovX {ι : Type*} [Fintype ι] {K : ℕ}
    (Z : ι → Bool) (x : ι → EuclideanSpace ℝ (Fin K)) (z : Bool) :
    armCovariateCov Z x z = armCovX Z x z := by
  ext a b; rw [armCovariateCov_apply, armCovX_apply, armCov_def, olsArmSet_def, ← armSet_def]
  simp_rw [armMeanX_apply, olsArmMean_apply, olsArmSet_def, ← armSet_def, ← armMean_def]

/-- Eventual invertibility of `gramMatrix (interactionDesign Z (x n))` with probability tending to
`1` under CRE. -/
theorem tendsto_creSubsetMeasure_not_isUnit_det_interactionDesign {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] {K : ℕ} (n₁ : ℕ → ℕ) (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K))
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) (hprop : ∃ p₁ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁))
    (hSxx : ∃ Sxx : Matrix (Fin K) (Fin K) ℝ,
      Sxx.PosDef ∧ Tendsto (fun n ↦ covMatrixX (x n)) atTop (𝓝 Sxx))
    (hcent : ∀ n, IsCenteredCovariates (x n))
    (hmaxX : Tendsto (fun n ↦ fpMaxSq (fun i ↦ ‖x n i‖) / (Fintype.card (ι n) : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ¬ IsUnit (gramMatrix (interactionDesign Z (x n))).det}) atTop (𝓝 0) := by
  obtain ⟨p₁, hp₁, hprop_lim⟩ := hprop
  have hn₁ := tendsto_mul_card_atTop n₁ hnN hp₁.1 hprop_lim
  have hn₀ := tendsto_mul_card_atTop _ hnN (sub_pos.mpr hp₁.2)
    (tendsto_prop_control hnN hle hprop_lim)
  have hT := tendsto_creSubsetMeasure_not_isUnit_det_armCovX n₁ x true hnN hle
    ⟨p₁, hp₁, hprop_lim⟩ hSxx hcent hmaxX
  have hF := tendsto_creSubsetMeasure_not_isUnit_det_armCovX n₁ x false hnN hle
    ⟨p₁, hp₁, hprop_lim⟩ hSxx hcent hmaxX
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using hT.add hF)
  filter_upwards [hn₁.eventually (eventually_ge_atTop 2),
    hn₀.eventually (eventually_ge_atTop 2)] with n h1n h0n
  rw [show (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ¬ IsUnit (gramMatrix (interactionDesign Z (x n))).det} =
      (creSubsetMeasure (ι n) (n₁ n)).real
        ({Z | ¬ IsUnit (gramMatrix (interactionDesign Z (x n))).det} ∩
          creAssignmentSet (ι n) (n₁ n)) by
    rw [Measure.real, Measure.real, creSubsetMeasure_def, Set.inter_comm,
      uniformOn_inter_self (finite_creAssignmentSet (ι n) (n₁ n))]]
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  rintro Z ⟨hnot, hZcre⟩
  have hc1 : 2 ≤ (olsArmSet Z true).card := by
    rw [olsArmSet_def, ← armSet_def, mem_creAssignmentSet.mp hZcre]; exact h1n
  have hc0 : 2 ≤ (olsArmSet Z false).card := by
    rw [olsArmSet_def, ← armSet_def, card_armSet_false_of_mem_creAssignmentSet hZcre]; exact h0n
  simp only [Set.mem_ofPred_eq, isUnit_det_gramMatrix_interactionDesign_iff,
    isUnit_det_gramMatrix_armDesign_iff_cov hc1, isUnit_det_gramMatrix_armDesign_iff_cov hc0,
    armCovariateCov_eq_armCovX, not_and_or] at hnot
  simpa only [Set.mem_union, Set.mem_ofPred_eq] using hnot

/-- `o_p(1)` convergence of `‖armMeanX Z (x n) z‖` to `0` under CRE. -/
theorem tendsto_creSubsetMeasure_armMeanX_sub {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} (n₁ : ℕ → ℕ) (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)) (z : Bool)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) (hprop : ∃ p₁ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁))
    (hSxx : ∃ Sxx : Matrix (Fin K) (Fin K) ℝ,
      Sxx.PosDef ∧ Tendsto (fun n ↦ covMatrixX (x n)) atTop (𝓝 Sxx))
    (hcent : ∀ n, IsCenteredCovariates (x n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ ‖armMeanX Z (x n) z‖}) atTop (𝓝 0) := by
  obtain ⟨p₁, hp₁, hprop_lim⟩ := hprop; obtain ⟨Sxx, _, hSxx_lim⟩ := hSxx
  have hn_z := tendsto_armSize_atTop z hnN hle hp₁ hprop_lim
  have hsum := tendsto_sum_zero (fun k n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ |armMeanX Z (x n) z k|}) fun k ↦ by
    have hkk : Tendsto (fun n ↦ covMatrixX (x n) k k) atTop (𝓝 (Sxx k k)) :=
      ((continuous_apply k).comp (continuous_apply k) :
        Continuous fun M : Matrix (Fin K) (Fin K) ℝ ↦ M k k).continuousAt.tendsto.comp hSxx_lim
    have hinv : Tendsto (fun n ↦
        (1 : ℝ) / ((if z then n₁ n else Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp hn_z
    have hvar_div : Tendsto (fun n ↦ fpVar (fun i ↦ x n i k) /
        ((if z then n₁ n else Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa only [mul_one_div, mul_zero, covMatrixX_apply, fpVar_def] using hkk.mul hinv
    refine (tendsto_creSubsetMeasure_armMean_sub_ge n₁ (fun n i ↦ x n i k) z
      (hn_z.eventually (eventually_ge_atTop 1)) (.of_forall hle) hvar_div hε).congr fun n ↦ ?_
    congr 1; ext Z
    simp only [Set.mem_ofPred_eq, armMeanX_apply, olsArmMean_apply, olsArmSet_def, ← armSet_def,
      ← armMean_def, (IsCenteredCovariates_def (x n)).mp (hcent n) k, sub_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_) hsum
  refine (measureReal_mono ?_).trans (measureReal_iUnion_fintype_le _)
  intro Z hZ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hZ ⊢; by_contra! hlt
  exact ((pi_norm_lt_iff hε).mpr hlt).not_ge hZ

private lemma quadForm_sampleCov_eq {ι κ : Type*} [Fintype κ] (s : Finset ι) (d : ℝ)
    (f : ι → κ → ℝ) (m : κ → ℝ) (u : κ → ℝ) :
    u ⬝ᵥ (Matrix.of (fun a b ↦ (∑ i ∈ s, (f i a - m a) * (f i b - m b)) / d) *ᵥ u) =
      (∑ i ∈ s, (∑ k : κ, u k * (f i k - m k)) ^ 2) / d := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, div_eq_mul_inv, sq]
  calc ∑ a : κ, u a * ∑ b : κ, (∑ i ∈ s, (f i a - m a) * (f i b - m b)) * d⁻¹ * u b
      = ∑ a : κ, ∑ b : κ, ∑ i ∈ s, (u a * (f i a - m a) * (u b * (f i b - m b))) * d⁻¹ :=
        sum_congr rfl fun a _ ↦ by
          rw [mul_sum]; refine sum_congr rfl fun b _ ↦ ?_
          rw [sum_mul, sum_mul, mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
    _ = (∑ i ∈ s, ∑ a : κ, ∑ b : κ, u a * (f i a - m a) * (u b * (f i b - m b))) * d⁻¹ := by
        simp_rw [← sum_mul]; congr 1; conv_lhs => arg 2; ext a; rw [sum_comm]
        exact sum_comm
    _ = (∑ i ∈ s, (∑ k : κ, u k * (f i k - m k)) * (∑ k : κ, u k * (f i k - m k))) * d⁻¹ := by
        congr 1; exact sum_congr rfl fun i _ ↦ by rw [sum_mul]; simp_rw [mul_sum]

private lemma armCovX_posSemidef {ι : Type*} [Fintype ι] {K : ℕ}
    (Z : ι → Bool) (x : ι → EuclideanSpace ℝ (Fin K)) (z : Bool) : (armCovX Z x z).PosSemidef := by
  rw [← armCovariateCov_eq_armCovX]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr (armCovariateCov_isSymm Z x z), fun u ↦ ?_⟩
  rw [star_trivial, armCovariateCov_def, quadForm_sampleCov_eq]
  rcases lt_or_ge (olsArmSet Z z).card 2 with hlt | hge
  · interval_cases hc : (olsArmSet Z z).card; · rw [card_eq_zero.mp hc]; simp
    · simp
  · exact div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _)
      (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ (olsArmSet Z z).card)))

private lemma psd_cauchy_schwarz {κ : Type*} [Fintype κ] {M : Matrix κ κ ℝ} (hM : M.PosSemidef)
    (u v : κ → ℝ) : (u ⬝ᵥ (M *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ (M *ᵥ u)) * (v ⬝ᵥ (M *ᵥ v)) := by
  have hsymm : Mᵀ = M := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  have hquad : ∀ t : ℝ, 0 ≤ u ⬝ᵥ (M *ᵥ u) - 2 * t * (u ⬝ᵥ (M *ᵥ v)) + t ^ 2 * (v ⬝ᵥ (M *ᵥ v)) := by
    intro t; have hnn := hM.dotProduct_mulVec_nonneg (u - t • v)
    rw [star_trivial, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
      sub_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct,
      show v ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ (M *ᵥ v) by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm]] at hnn
    simp only [smul_eq_mul] at hnn; linarith
  set A := u ⬝ᵥ (M *ᵥ u); set B := u ⬝ᵥ (M *ᵥ v); set C := v ⬝ᵥ (M *ᵥ v)
  have hC : 0 ≤ C := by simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg v
  rcases eq_or_lt_of_le hC with hC0 | hCpos
  · have hB0 : B = 0 := by
      by_contra hBne; have hq := hquad ((A + 1) / (2 * B))
      have hcalc : A - 2 * ((A + 1) / (2 * B)) * B + ((A + 1) / (2 * B)) ^ 2 * C = -1 := by
        rw [← hC0, mul_zero, add_zero]; field_simp [mul_ne_zero two_ne_zero hBne]; ring
      linarith
    rw [hB0, ← hC0]; norm_num
  · have hq := hquad (B / C); have hmul := mul_nonneg hCpos.le hq
    have hcalc : C * (A - 2 * (B / C) * B + (B / C) ^ 2 * C) = A * C - B ^ 2 := by
      field_simp [hCpos.ne']; ring
    linarith

private lemma abs_slope_dot_mean_sq_le {ι : Type*} [Fintype ι] {K : ℕ}
    {Z : ι → Bool} {x : ι → EuclideanSpace ℝ (Fin K)} {W₁ W₀ : ι → Bool} {z : Bool}
    (hcard2 : 2 ≤ (olsArmSet Z z).card) (hdet : IsUnit (armCovX Z x z).det) :
    let Wobs := obsValue Z (wReal W₁) (wReal W₀)
    (∑ k : Fin K, armOlsSlope Z x Wobs z k * armMeanX Z x z k) ^ 2 ≤
      2 * (armMeanX Z x z ⬝ᵥ ((armCovX Z x z)⁻¹ *ᵥ armMeanX Z x z)) := by
  intro Wobs
  have hcov_det : IsUnit (armCovariateCov Z x z).det := by rwa [armCovariateCov_eq_armCovX]
  have hMinv : (armCovX Z x z)⁻¹.PosSemidef := (armCovX_posSemidef Z x z).inv
  have hsymm : ((armCovX Z x z)⁻¹)ᵀ = (armCovX Z x z)⁻¹ :=
    Matrix.isHermitian_iff_isSymm.mp hMinv.isHermitian
  have hdot : (∑ k : Fin K, armOlsSlope Z x Wobs z k * armMeanX Z x z k) =
      armCrossCov Z x Wobs z ⬝ᵥ ((armCovX Z x z)⁻¹ *ᵥ armMeanX Z x z) := by
    rw [armOlsSlope_eq_cov_inv_mulVec hcard2 hcov_det Wobs, armCovariateCov_eq_armCovX]
    change ((armCovX Z x z)⁻¹ *ᵥ armCrossCov Z x Wobs z) ⬝ᵥ armMeanX Z x z = _
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm]
  rw [hdot]
  have hvar_le : armCrossCov Z x Wobs z ⬝ᵥ ((armCovX Z x z)⁻¹ *ᵥ armCrossCov Z x Wobs z) ≤ 2 := by
    rw [← armCovariateCov_eq_armCovX]
    refine (armCrossCov_dotProduct_cov_inv_le hcard2 hcov_det Wobs).trans ?_
    rw [armOutcomeVar_apply, olsArmMean_apply]
    exact unit_interval_sampleVar_le_two (olsArmSet Z z) _ fun i _ ↦ by
      dsimp only [Wobs]; rw [obsValue_apply, wReal_apply, wReal_apply]; split_ifs <;> norm_num
  have hq_nn : 0 ≤ armMeanX Z x z ⬝ᵥ ((armCovX Z x z)⁻¹ *ᵥ armMeanX Z x z) := by
    simpa only [star_trivial] using hMinv.dotProduct_mulVec_nonneg (armMeanX Z x z)
  exact (psd_cauchy_schwarz hMinv _ _).trans (mul_le_mul_of_nonneg_right hvar_le hq_nn)

private lemma tendsto_creSubsetMeasure_armSlope_dot_mean {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} (n₁ : ℕ → ℕ) (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)) (W₁ W₀ : ∀ n, ι n → Bool)
    (z : Bool) (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) (hprop : ∃ p₁ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁))
    (hSxx : ∃ Sxx : Matrix (Fin K) (Fin K) ℝ,
      Sxx.PosDef ∧ Tendsto (fun n ↦ covMatrixX (x n)) atTop (𝓝 Sxx))
    (hcent : ∀ n, IsCenteredCovariates (x n))
    (hmaxX : Tendsto (fun n ↦ fpMaxSq (fun i ↦ ‖x n i‖) / (Fintype.card (ι n) : ℝ))
      atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | δ ≤ |∑ k : Fin K, armOlsSlope Z (x n)
        (obsValue Z (wReal (W₁ n)) (wReal (W₀ n))) z k * armMeanX Z (x n) z k|})
      atTop (𝓝 0) := by
  open scoped Matrix.Norms.Elementwise in
  obtain ⟨p₁, hp₁, hprop_lim⟩ := hprop; obtain ⟨Sxx, hSxx_pd, hSxx_lim⟩ := hSxx
  have hn_z := tendsto_armSize_atTop z hnN hle hp₁ hprop_lim
  let B : ℝ := (∑ a : Fin K, ∑ b : Fin K, |Sxx⁻¹ a b|) + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) one_pos
  let η : ℝ := min 1 (δ ^ 2 / (4 * ((K : ℝ) ^ 2 * B) + 1))
  have hη_pos : 0 < η := lt_min one_pos (div_pos (sq_pos_of_pos hδ) (by positivity))
  have hη_bd : 2 * ((K : ℝ) ^ 2 * B * η ^ 2) < δ ^ 2 := by
    have hle1 : η ≤ 1 := min_le_left _ _; have hsq : η ^ 2 ≤ η := by nlinarith
    have hden : 0 < 4 * ((K : ℝ) ^ 2 * B) + 1 := by positivity
    have hstep : 2 * ((K : ℝ) ^ 2 * B * η ^ 2) ≤ 2 * ((K : ℝ) ^ 2 * B) * η := by
      nlinarith [show (0 : ℝ) ≤ (K : ℝ) ^ 2 * B by positivity]
    refine hstep.trans_lt ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_lt
      ?_); rw [← mul_div_assoc, div_lt_iff₀ hden]; nlinarith [sq_pos_of_pos hδ]
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ (by
    simpa only [add_zero] using
      ((tendsto_creSubsetMeasure_not_isUnit_det_armCovX n₁ x z hnN hle ⟨p₁, hp₁, hprop_lim⟩
        ⟨Sxx, hSxx_pd, hSxx_lim⟩ hcent hmaxX).add
      (tendsto_creSubsetMeasure_armCovX_inv_sub n₁ x z hnN hle ⟨p₁, hp₁, hprop_lim⟩
        hSxx_pd hSxx_lim hcent hmaxX one_pos)).add
      (tendsto_creSubsetMeasure_armMeanX_sub n₁ x z hnN hle ⟨p₁, hp₁, hprop_lim⟩
        ⟨Sxx, hSxx_pd, hSxx_lim⟩ hcent hη_pos))
  filter_upwards [hn_z.eventually (eventually_ge_atTop 2)] with n hzn
  set P := creSubsetMeasure (ι n) (n₁ n)
  let E₁ : Set (ι n → Bool) := {Z | ¬ IsUnit (armCovX Z (x n) z).det}
  let E₂ : Set (ι n → Bool) := {Z | 1 ≤ ‖(armCovX Z (x n) z)⁻¹ - Sxx⁻¹‖}
  let E₃ : Set (ι n → Bool) := {Z | η ≤ ‖armMeanX Z (x n) z‖}
  have hsub : {Z | δ ≤ |∑ k : Fin K, armOlsSlope Z (x n)
      (obsValue Z (wReal (W₁ n)) (wReal (W₀ n))) z k * armMeanX Z (x n) z k|} ∩
      creAssignmentSet (ι n) (n₁ n) ⊆ E₁ ∪ E₂ ∪ E₃ := by
    rintro Z ⟨hZ, hZcre⟩; by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not, not_le, E₁, E₂, E₃] at hnot
    rcases hnot with ⟨⟨hdz, hiz⟩, hmz⟩
    have hc : 2 ≤ (olsArmSet Z z).card := by
      cases z <;> rw [olsArmSet_def, ← armSet_def]
      · exact (card_armSet_false_of_mem_creAssignmentSet hZcre).symm ▸ hzn
      · exact (mem_creAssignmentSet.mp hZcre).symm ▸ hzn
    have hM := (Matrix.norm_lt_iff one_pos).mp hiz; have hv := (pi_norm_lt_iff hη_pos).mp hmz
    have hM_bd : ∀ a b, |(armCovX Z (x n) z)⁻¹ a b| ≤ B := fun a b ↦ by
      have h1 : |(armCovX Z (x n) z)⁻¹ a b| - |Sxx⁻¹ a b| < 1 :=
        (abs_sub_abs_le_abs_sub _ _).trans_lt (hM a b)
      have h2 : |Sxx⁻¹ a b| ≤ ∑ a' : Fin K, ∑ b' : Fin K, |Sxx⁻¹ a' b'| :=
        (single_le_sum (f := fun b' ↦ |Sxx⁻¹ a b'|) (fun _ _ ↦ abs_nonneg _)
          (mem_univ b)).trans (single_le_sum (f := fun a' ↦ ∑ b', |Sxx⁻¹ a' b'|)
            (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ a))
      linarith
    have hq : armMeanX Z (x n) z ⬝ᵥ ((armCovX Z (x n) z)⁻¹ *ᵥ armMeanX Z (x n) z) ≤
        (K : ℝ) ^ 2 * B * η ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, mul_sum]
      calc ∑ a : Fin K, ∑ b : Fin K,
              armMeanX Z (x n) z a * ((armCovX Z (x n) z)⁻¹ a b * armMeanX Z (x n) z b)
          ≤ ∑ _ : Fin K, ∑ _ : Fin K, η * B * η := sum_le_sum fun a _ ↦
            sum_le_sum fun b _ ↦ (le_abs_self _).trans <| by
              rw [abs_mul, abs_mul, ← mul_assoc]
              exact mul_le_mul (mul_le_mul (hv a).le (hM_bd a b) (abs_nonneg _) hη_pos.le)
                (hv b).le (abs_nonneg _) (mul_nonneg hη_pos.le hB.le)
        _ = (K : ℝ) ^ 2 * B * η ^ 2 := by simp [sum_const, nsmul_eq_mul]; ring
    have hsq := (abs_slope_dot_mean_sq_le (W₁ := W₁ n) (W₀ := W₀ n) hc hdz).trans_lt
      ((mul_le_mul_of_nonneg_left hq zero_le_two).trans_lt hη_bd)
    have hlt := sq_lt_sq.mp hsq
    rw [abs_of_pos hδ] at hlt
    exact hlt.not_ge hZ
  rw [show P.real {Z | δ ≤ |∑ k : Fin K, armOlsSlope Z (x n)
      (obsValue Z (wReal (W₁ n)) (wReal (W₀ n))) z k * armMeanX Z (x n) z k|} =
      P.real ({Z | δ ≤ |∑ k : Fin K, armOlsSlope Z (x n)
        (obsValue Z (wReal (W₁ n)) (wReal (W₀ n))) z k * armMeanX Z (x n) z k|} ∩
          creAssignmentSet (ι n) (n₁ n)) by
    dsimp only [P]; rw [Measure.real, Measure.real, creSubsetMeasure_def, Set.inter_comm,
      uniformOn_inter_self (finite_creAssignmentSet (ι n) (n₁ n))]]
  linarith [measureReal_mono (μ := P) hsub, measureReal_union_le (μ := P) (E₁ ∪ E₂) E₃,
    measureReal_union_le (μ := P) E₁ E₂]

/-- Consistency of `τ̂_{W|x}` for `τ_W` under complete randomization. -/
theorem tendsto_creSubsetMeasure_regEstW_sub {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    (n₁ : ℕ → ℕ) (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)) (W₁ W₀ : ∀ n, ι n → Bool)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) (hprop : ∃ p₁ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁))
    (hSxx : ∃ Sxx : Matrix (Fin K) (Fin K) ℝ,
      Sxx.PosDef ∧ Tendsto (fun n ↦ covMatrixX (x n)) atTop (𝓝 Sxx))
    (hcent : ∀ n, IsCenteredCovariates (x n))
    (hmaxX : Tendsto (fun n ↦ fpMaxSq (fun i ↦ ‖x n i‖) / (Fintype.card (ι n) : ℝ))
      atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ |regEst Z (x n) (obsValue Z (wReal (W₁ n)) (wReal (W₀ n))) -
        tauW (W₁ n) (W₀ n)|}) atTop (𝓝 0) := by
  have hε3 : 0 < ε / 3 := by positivity
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_) (by
    simpa only [add_zero] using
      (((tendsto_creSubsetMeasure_tauHatW_sub n₁ W₁ W₀ hnN hle hprop hε3).add
        (tendsto_creSubsetMeasure_not_isUnit_det_interactionDesign n₁ x hnN hle hprop hSxx
          hcent hmaxX)).add
        (tendsto_creSubsetMeasure_armSlope_dot_mean n₁ x W₁ W₀ true hnN hle hprop hSxx
          hcent hmaxX hε3)).add
        (tendsto_creSubsetMeasure_armSlope_dot_mean n₁ x W₁ W₀ false hnN hle hprop hSxx
          hcent hmaxX hε3))
  set P := creSubsetMeasure (ι n) (n₁ n)
  let E_W : Set (ι n → Bool) :=
    {Z | ε / 3 ≤ |fpDiffInMeans Z (wReal (W₁ n)) (wReal (W₀ n)) - tauW (W₁ n) (W₀ n)|}
  let E_X : Set (ι n → Bool) := {Z | ¬ IsUnit (gramMatrix (interactionDesign Z (x n))).det}
  let E_T : Set (ι n → Bool) := {Z | ε / 3 ≤ |∑ k : Fin K, armOlsSlope Z (x n)
    (obsValue Z (wReal (W₁ n)) (wReal (W₀ n))) true k * armMeanX Z (x n) true k|}
  let E_F : Set (ι n → Bool) := {Z | ε / 3 ≤ |∑ k : Fin K, armOlsSlope Z (x n)
    (obsValue Z (wReal (W₁ n)) (wReal (W₀ n))) false k * armMeanX Z (x n) false k|}
  have hsub : {Z | ε ≤ |regEst Z (x n) (obsValue Z (wReal (W₁ n)) (wReal (W₀ n))) -
      tauW (W₁ n) (W₀ n)|} ⊆ E_W ∪ E_X ∪ E_T ∪ E_F := by
    intro Z hZ; by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not, not_le,
      E_W, E_X, E_T, E_F] at hnot
    rcases hnot with ⟨⟨⟨hWn, hXn⟩, hTn⟩, hFn⟩
    set Wobs := obsValue Z (wReal (W₁ n)) (wReal (W₀ n))
    have hm : ∀ z : Bool, olsArmMean Z Wobs z = armMean Z (if z then wReal (W₁ n)
        else wReal (W₀ n)) z := fun z ↦ by
      rw [olsArmMean_apply, armMean_def, olsArmSet_def, ← armSet_def]; congr 1
      exact sum_congr rfl fun i hi ↦ by cases z <;> simp [Wobs, obsValue_apply, mem_armSet.mp hi]
    have hreg : regEst Z (x n) Wobs - tauW (W₁ n) (W₀ n) =
        (fpDiffInMeans Z (wReal (W₁ n)) (wReal (W₀ n)) - tauW (W₁ n) (W₀ n)) +
          (-(∑ k, armOlsSlope Z (x n) Wobs true k * armMeanX Z (x n) true k) +
            (∑ k, armOlsSlope Z (x n) Wobs false k * armMeanX Z (x n) false k)) := by
      rw [regEst_def, multipleOlsEstimate_interactionDesign_treatment hXn Wobs,
        fpDiffInMeans_def, hm true, hm false]; simp; ring
    have htri1 := abs_add_le
      (fpDiffInMeans Z (wReal (W₁ n)) (wReal (W₀ n)) - tauW (W₁ n) (W₀ n))
      (-(∑ k, armOlsSlope Z (x n) Wobs true k * armMeanX Z (x n) true k) +
        ∑ k, armOlsSlope Z (x n) Wobs false k * armMeanX Z (x n) false k)
    have htri2 := abs_add_le
      (-(∑ k, armOlsSlope Z (x n) Wobs true k * armMeanX Z (x n) true k))
      (∑ k, armOlsSlope Z (x n) Wobs false k * armMeanX Z (x n) false k)
    rw [abs_neg] at htri2
    rw [← hreg] at htri1
    rw [Set.mem_ofPred_eq] at hZ
    dsimp only [Wobs] at htri1 hTn hFn
    linarith
  linarith [measureReal_mono (μ := P) hsub, measureReal_union_le (μ := P) (E_W ∪ E_X ∪ E_T) E_F,
    measureReal_union_le (μ := P) (E_W ∪ E_X) E_T, measureReal_union_le (μ := P) E_W E_X]

/-- Consistency of `τ̂_{W|x}` for `τ_W` under Mahalanobis rerandomization (via Lemma S1). -/
theorem tendsto_remMeasure_regEstW_sub {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    (n₁ : ℕ → ℕ) (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)) (a : ℝ) {p_a : ℝ} (hp_a : 0 < p_a)
    (hpa : Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real (remEvent (n₁ n) (x n) a))
      atTop (𝓝 p_a)) (W₁ W₀ : ∀ n, ι n → Bool)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) (hprop : ∃ p₁ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁))
    (hSxx : ∃ Sxx : Matrix (Fin K) (Fin K) ℝ,
      Sxx.PosDef ∧ Tendsto (fun n ↦ covMatrixX (x n)) atTop (𝓝 Sxx))
    (hcent : ∀ n, IsCenteredCovariates (x n))
    (hmaxX : Tendsto (fun n ↦ fpMaxSq (fun i ↦ ‖x n i‖) / (Fintype.card (ι n) : ℝ))
      atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ |regEst Z (x n) (obsValue Z (wReal (W₁ n)) (wReal (W₀ n))) -
        tauW (W₁ n) (W₀ n)|}) atTop (𝓝 0) :=
  tendsto_remMeasure_real_of_creSubsetMeasure n₁ x a hp_a hpa _
    (tendsto_creSubsetMeasure_regEstW_sub n₁ x W₁ W₀ hnN hle hprop hSxx hcent hmaxX hε)

/-! ### 4. Lemma S4: Variance Decomposition and Implication `Condition3` → `Condition2` -/

/-- Nonnegativity of `popVarA n₁ Y₁ Y₀ W₁ W₀` whenever `0 < n₁ < Fintype.card ι`. -/
theorem popVarA_nonneg {ι : Type*} [Fintype ι] {n₁ : ℕ} (hn₁ : 0 < n₁)
    (hn₀ : n₁ < Fintype.card ι) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) :
    0 ≤ popVarA n₁ Y₁ Y₀ W₁ W₀ := by rw [popVarA_def]; exact neymanVar_nonneg hn₁ hn₀ _ _

/-- Positive semidefiniteness of the finite-population covariate covariance `covMatrixX x`. -/
private lemma covMatrixX_posSemidef {ι : Type*} [Fintype ι] {K : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin K)) : (covMatrixX x).PosSemidef := by
  have hsymm : (covMatrixX x).IsSymm := by
    ext a b; simp only [Matrix.transpose_apply, covMatrixX_apply, fpCov_comm]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr hsymm, fun u ↦ ?_⟩
  rw [star_trivial, covMatrixX_def]; simp_rw [fpCov_def]; rw [quadForm_sampleCov_eq univ]
  rcases lt_or_ge (Fintype.card ι) 2 with hlt | hge
  · interval_cases hc : Fintype.card ι; · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hc; simp
    · simp
  · exact div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _)
      (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ Fintype.card ι)))

private lemma fpCov_sub_left {ι : Type*} [Fintype ι] (q₁ q₂ r : ι → ℝ) :
    fpCov (fun i ↦ q₁ i - q₂ i) r = fpCov q₁ r - fpCov q₂ r := by
  rw [fpCov_def, fpCov_def, fpCov_def, ← sub_div]; congr 1; rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ ↦ by rw [fpMean_sub]; ring

private lemma fpCov_sum_left {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : κ → ℝ) (q : κ → ι → ℝ) (r : ι → ℝ) :
    fpCov (fun i ↦ ∑ k : κ, u k * q k i) r = ∑ k : κ, u k * fpCov (q k) r := by
  have hmean : fpMean (fun i ↦ ∑ k : κ, u k * q k i) = ∑ k : κ, u k * fpMean (q k) := by
    simp only [fpMean_def]; rw [sum_comm, sum_div]
    exact sum_congr rfl fun k _ ↦ by rw [← mul_sum, mul_div_assoc]
  simp only [fpCov_def]; simp_rw [← mul_div_assoc, mul_sum]; rw [← sum_div]; congr 1
  calc ∑ i : ι, ((∑ k : κ, u k * q k i) - fpMean (fun j ↦ ∑ k : κ, u k * q k j)) *
          (r i - fpMean r)
      = ∑ i : ι, ∑ k : κ, u k * ((q k i - fpMean (q k)) * (r i - fpMean r)) :=
        sum_congr rfl fun i _ ↦ by
          rw [hmean, ← sum_sub_distrib, sum_mul]; exact sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k : κ, ∑ i : ι, u k * ((q k i - fpMean (q k)) * (r i - fpMean r)) := sum_comm

private lemma popVarAx_decomp {ι : Type*} [Fintype ι] {K : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin K)) (hdet : IsUnit (covMatrixX x).det)
    (n₁ : ℕ) (q₁ q₀ : ι → ℝ) :
    let β : (ι → ℝ) → Fin K → ℝ := fun q ↦ (covMatrixX x)⁻¹ *ᵥ fpCovQX q x
    let P : (ι → ℝ) → ι → ℝ := fun q i ↦ ∑ k : Fin K, β q k * x i k
    let R : (ι → ℝ) → ι → ℝ := fun q i ↦ q i - P q i
    fpVarProj q₁ x / (n₁ : ℝ) + fpVarProj q₀ x / ((Fintype.card ι - n₁ : ℕ) : ℝ) -
        fpVarProj (fun i ↦ q₁ i - q₀ i) x / (Fintype.card ι : ℝ) =
      neymanVar n₁ (P q₁) (P q₀) ∧
      neymanVar n₁ q₁ q₀ -
        (fpVarProj q₁ x / (n₁ : ℝ) + fpVarProj q₀ x / ((Fintype.card ι - n₁ : ℕ) : ℝ) -
          fpVarProj (fun i ↦ q₁ i - q₀ i) x / (Fintype.card ι : ℝ)) =
        neymanVar n₁ (R q₁) (R q₀) := by
  intro β P R
  have hS_symm : (covMatrixX x)ᵀ = covMatrixX x :=
    Matrix.isHermitian_iff_isSymm.mp (covMatrixX_posSemidef x).isHermitian
  have hP_cov_x : ∀ q b, fpCov (P q) (fun i ↦ x i b) = fpCovQX q x b := fun q b ↦ by
    dsimp only [P]; rw [fpCov_sum_left]
    have hmul : (∑ k : Fin K, β q k * fpCov (fun i ↦ x i k) (fun i ↦ x i b)) =
        ((covMatrixX x) *ᵥ β q) b := by
      simp only [Matrix.mulVec, dotProduct]; refine sum_congr rfl fun k _ ↦ ?_
      rw [← covMatrixX_apply x k b, show covMatrixX x k b = covMatrixX x b k from
        congrFun (congrFun hS_symm b) k, mul_comm]
    rw [hmul]; dsimp only [β]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]
  have hcov_sum_r : ∀ (q : ι → ℝ) (u : Fin K → ℝ) (r : Fin K → ι → ℝ),
      fpCov q (fun i ↦ ∑ k : Fin K, u k * r k i) = ∑ k : Fin K, u k * fpCov q (r k) :=
    fun q u r ↦ by rw [fpCov_comm, fpCov_sum_left]; exact sum_congr rfl fun k _ ↦ by rw [fpCov_comm]
  have hP_var : ∀ q, fpVar (P q) = fpVarProj q x := fun q ↦ by
    rw [fpVar_def]; dsimp only [P]; rw [hcov_sum_r]
    rw [sum_congr rfl fun k _ ↦ by rw [hP_cov_x q k], fpVarProj_def]
    simp only [dotProduct]; exact sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h_decomp : ∀ q, fpVar q = fpVarProj q x + fpVar (R q) := fun q ↦ by
    have h1 : ∀ u v w : ι → ℝ, fpCov (fun i ↦ u i + v i) w = fpCov u w + fpCov v w := fun u v w ↦ by
      have hneg : fpCov (fun i ↦ -v i) w = -fpCov v w := by
        rw [show (fun i ↦ -v i) = (-1 : ℝ) • v by ext; simp, fpCov_smul_left]; ring
      simpa [sub_neg_eq_add, hneg] using fpCov_sub_left u (fun i ↦ -v i) w
    have h2 : ∀ u v w : ι → ℝ, fpCov u (fun i ↦ v i + w i) = fpCov u v + fpCov u w :=
      fun u v w ↦ by rw [fpCov_comm, h1, fpCov_comm v u, fpCov_comm w u]
    have hRP : fpCov (R q) (P q) = 0 := by
      dsimp only [R, P]; rw [hcov_sum_r]; exact sum_eq_zero fun b _ ↦ by
        rw [fpCov_sub_left, ← fpCovQX_apply q x b, hP_cov_x q b, sub_self, mul_zero]
    rw [fpVar_def]; conv_lhs => rw [show q = fun i ↦ P q i + R q i from funext fun i ↦ by
      dsimp only [R]; ring]
    rw [h1, h2, h2, fpCov_comm (P q) (R q), hRP, ← fpVar_def, ← fpVar_def, hP_var]; ring
  have hP_sub : (fun i ↦ P q₁ i - P q₀ i) = P (fun i ↦ q₁ i - q₀ i) := by
    ext i; dsimp only [P, β]
    rw [show fpCovQX (fun j ↦ q₁ j - q₀ j) x = fpCovQX q₁ x - fpCovQX q₀ x from
      funext fun k ↦ by simp only [fpCovQX_apply, Pi.sub_apply, fpCov_sub_left],
      Matrix.mulVec_sub]
    simp only [Pi.sub_apply, sub_mul, sum_sub_distrib]
  have hR_sub : (fun i ↦ R q₁ i - R q₀ i) = R (fun i ↦ q₁ i - q₀ i) := by
    ext i; dsimp only [R]; rw [← hP_sub]; ring
  constructor
  · rw [neymanVar_def, hP_var q₁, hP_var q₀, hP_sub, hP_var]
  · rw [neymanVar_def, neymanVar_def, h_decomp q₁, h_decomp q₀, h_decomp (fun i ↦ q₁ i - q₀ i),
      ← hR_sub]; ring

/-- Nonnegativity of `popVarAx n₁ x Y₁ Y₀ W₁ W₀` whenever `0 < n₁ < Fintype.card ι`. -/
theorem popVarAx_nonneg {ι : Type*} [Fintype ι] {K : ℕ} {n₁ : ℕ} (hn₁ : 0 < n₁)
    (hn₀ : n₁ < Fintype.card ι) (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ)
    (W₁ W₀ : ι → Bool) : 0 ≤ popVarAx n₁ x Y₁ Y₀ W₁ W₀ := by
  rw [popVarAx_def]
  by_cases hdet : IsUnit (covMatrixX x).det
  · rw [(popVarAx_decomp x hdet n₁ _ _).1]; exact neymanVar_nonneg hn₁ hn₀ _ _
  · simp [fpVarProj_def, Matrix.nonsing_inv_apply_not_isUnit _ hdet]

/-- Projection variance domination: `popVarAx ≤ popVarA` whenever `0 < n₁ < Fintype.card ι`. -/
theorem popVarAx_le_popVarA {ι : Type*} [Fintype ι] {K : ℕ} {n₁ : ℕ} (hn₁ : 0 < n₁)
    (hn₀ : n₁ < Fintype.card ι) (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ)
    (W₁ W₀ : ι → Bool) : popVarAx n₁ x Y₁ Y₀ W₁ W₀ ≤ popVarA n₁ Y₁ Y₀ W₁ W₀ := by
  rw [popVarAx_def, popVarA_def]
  by_cases hdet : IsUnit (covMatrixX x).det
  · set A₁ := adjPot Y₁ W₁ (complierLATE Y₁ Y₀ W₁ W₀)
    set A₀ := adjPot Y₀ W₀ (complierLATE Y₁ Y₀ W₁ W₀)
    linarith [(popVarAx_decomp x hdet n₁ A₁ A₀).2, neymanVar_nonneg hn₁ hn₀
      (fun i ↦ A₁ i - ∑ k, ((covMatrixX x)⁻¹ *ᵥ fpCovQX A₁ x) k * x i k)
      (fun i ↦ A₀ i - ∑ k, ((covMatrixX x)⁻¹ *ᵥ fpCovQX A₀ x) k * x i k)]
  · simp only [fpVarProj_def, Matrix.nonsing_inv_apply_not_isUnit _ hdet, Matrix.zero_mulVec,
      dotProduct_zero, zero_div, add_zero, sub_zero]; exact neymanVar_nonneg hn₁ hn₀ _ _

/-- Squared multiple correlation `popR2A n₁ x Y₁ Y₀ W₁ W₀` lies in `[0, 1]`. -/
theorem popR2A_mem_Icc {ι : Type*} [Fintype ι] {K : ℕ} {n₁ : ℕ} (hn₁ : 0 < n₁)
    (hn₀ : n₁ < Fintype.card ι) (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ)
    (W₁ W₀ : ι → Bool) : popR2A n₁ x Y₁ Y₀ W₁ W₀ ∈ Icc (0 : ℝ) 1 := by
  rw [popR2A_def]
  have hnn_a := popVarA_nonneg hn₁ hn₀ Y₁ Y₀ W₁ W₀
  refine ⟨div_nonneg (popVarAx_nonneg hn₁ hn₀ x Y₁ Y₀ W₁ W₀) hnn_a, ?_⟩
  rcases eq_or_lt_of_le hnn_a with ha0 | hapos
  · simp [← ha0]
  · exact (div_le_one hapos).mpr (popVarAx_le_popVarA hn₁ hn₀ x Y₁ Y₀ W₁ W₀)

/-- `NonDegenerateResidualVarA` implies `NonDegenerateVarA` when `0 < n₁ n < Fintype.card (ι n)`
eventually. -/
theorem NonDegenerateResidualVarA.to_nonDegenerateVarA {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hres : NonDegenerateResidualVarA n₁ x Y₁ Y₀ W₁ W₀)
    (hn₁ : ∀ᶠ n in atTop, 0 < n₁ n) (hn₀ : ∀ᶠ n in atTop, n₁ n < Fintype.card (ι n)) :
    NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀ := by
  obtain ⟨δ, hδ, hev⟩ := (NonDegenerateResidualVarA_def n₁ x Y₁ Y₀ W₁ W₀).mp hres
  refine (NonDegenerateVarA_def n₁ Y₁ Y₀ W₁ W₀).mpr ⟨δ, hδ, ?_⟩
  filter_upwards [hev, hn₁, hn₀] with n hdn h1n h0n
  exact hdn.trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (popVarAx_nonneg h1n h0n (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
    (Nat.cast_nonneg _))

/-- Lemma S4: `Condition3` together with the repaired non-degeneracy
guard `NonDegenerateVarA` implies `Condition2` as `Fintype.card (ι n) → ∞`. -/
theorem Condition3.toCondition2 {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ} {n₁ : ℕ → ℕ}
    {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool}
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hnd : NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) : Condition2 n₁ Y₁ Y₀ W₁ W₀ := by
  obtain ⟨p₁, hp₁, hprop_lim⟩ := hc3.prop_limit; obtain ⟨s₁, hs₁⟩ := hc3.var_A₁_limit
  obtain ⟨s₀, hs₀⟩ := hc3.var_A₀_limit; obtain ⟨sd, hsd⟩ := hc3.var_Adiff_limit
  obtain ⟨δ, hδ, hnd_ev⟩ := (NonDegenerateVarA_def n₁ Y₁ Y₀ W₁ W₀).mp hnd
  have hn₁ := tendsto_mul_card_atTop n₁ hnN hp₁.1 hprop_lim
  have hn₀ := tendsto_mul_card_atTop _ hnN (sub_pos.mpr hp₁.2)
    (tendsto_prop_control hnN hle hprop_lim)
  have h1_pos := hn₁.eventually (eventually_ge_atTop 1)
  have h0_pos := hn₀.eventually (eventually_ge_atTop 1)
  have hN_pos := hnN.eventually (eventually_ge_atTop 1)
  have hratm : Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) /
      ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ)) atTop (𝓝 (min p₁ (1 - p₁))⁻¹) := by
    have hmin : Tendsto (fun n ↦ ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) /
        (Fintype.card (ι n) : ℝ)) atTop (𝓝 (min p₁ (1 - p₁))) := by
      refine (hprop_lim.min (tendsto_prop_control hnN hle hprop_lim)).congr' ?_
      filter_upwards [hN_pos] with n hNn
      rw [Nat.cast_min, min_div_div_right (Nat.cast_pos.mpr hNn).le]
    exact (hmin.inv₀ (lt_min hp₁.1 (sub_pos.mpr hp₁.2)).ne').congr fun _ ↦ inv_div _ _
  have hvar_lim : Tendsto (fun n ↦
      (Fintype.card (ι n) : ℝ) * popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
      atTop (𝓝 (p₁⁻¹ * s₁ + (1 - p₁)⁻¹ * s₀ - sd)) := by
    refine (((((hprop_lim.inv₀ hp₁.1.ne').congr fun _ ↦ inv_div _ _).mul hs₁).add
      ((((tendsto_prop_control hnN hle hprop_lim).inv₀ (sub_pos.mpr hp₁.2).ne').congr fun _ ↦
        inv_div _ _).mul hs₀)).sub hsd).congr' ?_
    filter_upwards [hN_pos] with n hNn
    dsimp only; rw [popVarA_def, neymanVar_def]; field_simp [(Nat.cast_pos.mpr hNn).ne']
  have hvar_pos : ∀ᶠ n in atTop, 0 < popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) :=
    (hnd_ev.and hN_pos).mono fun _ ⟨hdn, hNn⟩ ↦
      pos_of_mul_pos_right (hδ.trans_le hdn) (Nat.cast_nonneg _)
  have hlind : ∀ (A : ∀ n, ι n → ℝ),
      Tendsto (fun n ↦ fpMaxSq (fun i ↦ A n i - fpMean (A n)) / (Fintype.card (ι n) : ℝ))
        atTop (𝓝 0) →
      Tendsto (fun n ↦ fpMaxSq (fun i ↦ A n i - fpMean (A n)) /
        (((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) ^ 2 *
          popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) atTop (𝓝 0) := by
    intro A hmax
    refine squeeze_zero'
      (hvar_pos.mono fun _ hvp ↦ div_nonneg (fpMaxSq_nonneg _) (mul_nonneg (sq_nonneg _) hvp.le))
      ?_ (by simpa [mul_zero, zero_div] using (((hratm.pow 2).mul hmax).div_const δ))
    filter_upwards [h1_pos, h0_pos, hN_pos, hnd_ev] with n h1n h0n hNn hdn
    have hm_pos : (0 : ℝ) < ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_min h1n h0n)
    have hN_r : (0 : ℝ) < (Fintype.card (ι n) : ℝ) := Nat.cast_pos.mpr hNn
    rw [show ((Fintype.card (ι n) : ℝ) /
          min (n₁ n : ℝ) ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) ^ 2 *
          (fpMaxSq (fun i ↦ A n i - fpMean (A n)) / (Fintype.card (ι n) : ℝ)) / δ =
        fpMaxSq (fun i ↦ A n i - fpMean (A n)) /
          (((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) ^ 2 *
            (δ / (Fintype.card (ι n) : ℝ))) by
      rw [← Nat.cast_min]; field_simp [hm_pos.ne', hN_r.ne', hδ.ne']]
    exact div_le_div_of_nonneg_left (fpMaxSq_nonneg _)
      (mul_pos (sq_pos_of_pos hm_pos) (div_pos hδ hN_r))
      (mul_le_mul_of_nonneg_left ((div_le_iff₀ hN_r).mpr (by linarith)) (sq_nonneg _))
  exact ⟨⟨p₁, hp₁, hprop_lim⟩,
    ⟨_, ((tendsto_order.1 hvar_lim).2 _ (lt_add_one _)).mono fun _ hn ↦ hn.le⟩, hvar_pos,
    hlind (fun n ↦ adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
      hc3.max_A₁_decay,
    hlind (fun n ↦ adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
      hc3.max_A₀_decay⟩

end Papers.arxiv_2409_13300

end

end
