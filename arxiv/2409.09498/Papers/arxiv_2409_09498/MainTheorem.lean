module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamedou Ould-Haye, Anne Philippe,
   "Asymptotics for irregularly observed long memory processes", arXiv:2409.09498v1,
   https://arxiv.org/abs/2409.09498v1, DOI: https://doi.org/10.1016/j.spa.2025.104631. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09498.RandomVarianceContinuity
public import Papers.arxiv_2409_09498.VarianceRatioAlphaOne
public import Papers.arxiv_2409_09498.VarianceRatioCritical
public import Papers.arxiv_2409_09498.VarianceRatioIntermediate
public import Papers.arxiv_2409_09498.VarianceRatioSummable

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky

/-!
# Main Theorem: Self-Normalized Central Limit Theorem, NVM Limit, and Continuity

Assembles Theorem 1 (`\label{them1}`, `\label{clt1}`, `\label{clt11}`, `\label{moments_problem}`,
`\label{continuity}`) and the $(d, \alpha)$ phase diagram (`subsampling.tex:405-440`) of Ould-Haye
and Philippe (`arXiv:2409.09498`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Measurability, variance positivity, and Slutsky transfer**:
   - `measurable_sampledLinearSelfNormalizedSum`, `variance_sampledLinearSum_pos`,
     `tendstoInDistribution_selfNormalized_of_ratio_tendstoInMeasure`.
2. **Theorem 1(i) (`\label{clt1}`, Gaussian CLT)**:
   - Individual regime theorems `theorem1_part_i_finite_mean`, `theorem1_part_i_lt_one_sub_two_d`,
     `theorem1_part_i_critical_summable`, `theorem1_part_i_critical_nonsummable`, and
     `theorem1_part_i_alpha_one`, unified in `theorem1_part_i_heavyTail` and the literal
     discrete-tail formulation `theorem1_part_i`.
3. **Theorem 1(ii) (`\label{clt11}`, Normal Variance Mixture)**:
   - `theorem1_part_ii`, `theorem1_part_ii_canonical`, and `theorem1_part_ii_discrete`
     showing $S_n(X, T) \xrightarrow{\mathcal{D}} \sqrt{Z(\alpha, d)}\, N$ with
     $\mathrm{Law}(\sqrt{Z(\alpha, d)}\, N) \ne \mathcal{N}(0, 1)$.
4. **Theorem 1(iii) and Phase Diagram**:
   - `theorem1_part_iii` (Carleman moment determinacy, $Z(\alpha, d) \xrightarrow{P} 1$, and
     weak convergence of `nvmLimitLaw` to $\mathcal{N}(0, 1)$ at $\alpha \downarrow 1 - 2d$ and
     $\alpha \uparrow 1$) and `LimitRegime` / `phaseDiagram_classification`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2409_09498

/-! ### 1. Measurability, Variance Positivity, and Slutsky Factorization Transfer -/

section SelfNormalizedTransfer

/-- Ambient measurability of the self-normalized sampled partial sum `S_n(X, T)`. -/
lemma measurable_sampledLinearSelfNormalizedSum {Ω : Type*} [MeasurableSpace Ω] (a : ℕ → ℝ)
    {ε : ℤ → Ω → ℝ} (hε_meas : ∀ j : ℤ, Measurable (ε j)) {τ : ℕ → Ω → ℕ}
    (hτ_meas : ∀ i, Measurable (τ i)) (P : Measure Ω) (n : ℕ) :
    Measurable (sampledLinearSelfNormalizedSum a ε τ P n) := by
  rw [sampledLinearSelfNormalizedSum_def, detRenewalSum_comp_eq a ε τ n]
  exact measurable_const.mul ((measurable_detRenewalSum a n).comp
    ((measurable_pi_iff.mpr hτ_meas).prodMk (measurable_pi_iff.mpr hε_meas)))

/-- Unconditional strict positivity `0 < Var[sampledLinearSum a ε τ n; P]` for `n ≥ 1`, positive
innovation variance `0 < σSq`, causal long-memory filter `a`, and positive integer interarrivals
`τ_i ≥ 1`. -/
theorem variance_sampledLinearSum_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : ℕ → ℝ} {d C_d : ℝ} (ha : IsLongMemoryFilter a d C_d)
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {σSq : ℝ} (hσ : 0 < σSq) (hε_var : Var[ε 0; P] = σSq)
    {τ : ℕ → Ω → ℕ} (hτ_pos : ∀ i ω, 1 ≤ τ i ω) (hτ_meas : ∀ i, Measurable (τ i))
    (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P) {n : ℕ} (hn : 1 ≤ n) :
    0 < Var[sampledLinearSum a ε τ n; P] := by
  classical
  obtain ⟨I₀, _, hpos⟩ := ha.eventually_pos
  have hex : ∃ i : ℕ, a i ≠ 0 := ⟨I₀, (hpos I₀ le_rfl).ne'⟩
  let i₀ : ℕ := Nat.find hex
  have ha0 : a i₀ ≠ 0 := Nat.find_spec hex
  have ha_lt : ∀ m < i₀, a m = 0 := fun m hm ↦ not_not.mp (Nat.find_min hex hm)
  have hS_mem := memLp_two_sampledLinearSum ha.summable_sq hε_indep hε_ident hε_meas hε_mem
    hε_mean hτ_meas hτε n
  have hce0 := condExp_sampledLinearSum_ae_eq_zero ha.summable_sq hε_indep hε_ident hε_meas
    hε_mem hε_mean hτ_meas hτε n
  have hmean0 : ∫ ω, sampledLinearSum a ε τ n ω ∂P = 0 := by
    rw [← integral_condExp (renewalSigma_le hτ_meas), integral_congr_ae hce0]; simp
  have hsq_eq : (fun ω ↦ sampledLinearSum a ε τ n ω ^ 2) =ᵐ[P] fun ω ↦
      (sampledLinearSum a ε τ n ω - P[sampledLinearSum a ε τ n | renewalSigma τ] ω) ^ 2 := by
    filter_upwards [hce0] with ω h0; rw [h0, Pi.zero_apply, sub_zero]
  have hvar_eq : Var[sampledLinearSum a ε τ n; P] =
      ∫ ω, (Var[sampledLinearSum a ε τ n; P | renewalSigma τ]) ω ∂P := by
    rw [variance_eq_integral hS_mem.aemeasurable, hmean0]
    simp_rw [sub_zero]
    rw [integral_congr_ae hsq_eq, ← integral_condExp (renewalSigma_le hτ_meas)]; rfl
  have hle_pt : ∀ ω, σSq * (a i₀) ^ 2 ≤ Var[ε 0; P] * sampledLinearWeightSqSum a τ n ω :=
      fun ω ↦ by
    let j₀ : ℤ := (linearRenewalTime τ n ω : ℤ) - i₀
    have hw_eq : sampledLinearWeight a τ n j₀ ω = a i₀ := by
      rw [sampledLinearWeight_apply, Finset.sum_eq_single (n - 1)]
      · rw [show n - 1 + 1 = n by omega,
          show (linearRenewalTime τ n ω : ℤ) - j₀ = i₀ by dsimp only [j₀]; ring, coeffAt_natCast]
      · intro k hk hne
        rw [Finset.mem_range] at hk
        have hlt := linearRenewalTime_strictMono_of_pos hτ_pos (by omega : k + 1 < n) ω
        rw [coeffAt_def]; split_ifs with hu
        · exact ha_lt _ (by zify; rw [Int.toNat_of_nonneg hu]; dsimp only [j₀]; omega)
        · rfl
      · exact fun h0 ↦ absurd (Finset.mem_range.mpr (by omega : n - 1 < n)) h0
    have hsq_le : (a i₀) ^ 2 ≤ sampledLinearWeightSqSum a τ n ω := by
      rw [sampledLinearWeightSqSum_apply, ← hw_eq]
      exact (summable_detWeight_sq ha.summable_sq
        (fun k ↦ (linearRenewalTime τ (k + 1) ω : ℤ)) n).le_tsum j₀ fun _ _ ↦ sq_nonneg _
    rw [hε_var]; exact mul_le_mul_of_nonneg_left hsq_le hσ.le
  have hae_le : (fun _ : Ω ↦ σSq * (a i₀) ^ 2) ≤ᵐ[P]
      Var[sampledLinearSum a ε τ n; P | renewalSigma τ] :=
    (condVariance_sampledLinearSum_ae_eq_mul_weightSqSum ha.summable_sq hε_indep hε_ident hε_meas
      hε_mem hε_mean hτ_meas hτε n).mono fun ω hω ↦ hω ▸ hle_pt ω
  have hconst_pos : 0 < σSq * (a i₀) ^ 2 := mul_pos hσ (sq_pos_of_ne_zero ha0)
  rw [hvar_eq]
  refine hconst_pos.trans_le ((by simp : σSq * (a i₀) ^ 2 = ∫ _ : Ω, σSq * (a i₀) ^ 2 ∂P).trans_le
    (integral_mono_ae (integrable_const _) integrable_condVar hae_le))

private lemma abs_sqrt_sub_one_le_abs_sub_one (x : ℝ) : |√x - 1| ≤ |x - 1| := by
  rcases le_or_gt x 0 with hx | hx
  · rw [Real.sqrt_eq_zero_of_nonpos hx, zero_sub, abs_neg, abs_one]
    exact (by linarith : (1 : ℝ) ≤ 1 - x).trans (le_abs_self _ |>.trans (by rw [abs_sub_comm]))
  · have hpos : 1 ≤ √x + 1 := by linarith [Real.sqrt_nonneg x]
    have hid : (√x - 1) * (√x + 1) = x - 1 := by nlinarith [Real.sq_sqrt hx.le]
    calc |√x - 1|
        ≤ |√x - 1| * (√x + 1) := le_mul_of_one_le_right (abs_nonneg _) hpos
      _ = |√x - 1| * |√x + 1| := by rw [abs_of_pos (zero_lt_one.trans_le hpos)]
      _ = |x - 1| := by rw [← abs_mul, hid]

/-- General Slutsky transfer from `R_n(T) →^P 1` and `S'_n(X, T) →^d Z` to `S_n(X, T) →^d Z`. -/
theorem tendstoInDistribution_selfNormalized_of_ratio_tendstoInMeasure
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {a : ℕ → ℝ} {d C_d : ℝ} (ha : IsLongMemoryFilter a d C_d)
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {σSq : ℝ} (hσ : 0 < σSq) (hε_var : Var[ε 0; P] = σSq)
    {τ : ℕ → Ω → ℕ} (hτ_pos : ∀ i ω, 1 ≤ τ i ω) (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i))
    (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P)
    (hR : TendstoInMeasure P (sampledVarianceRatio a ε τ P) atTop (fun _ ↦ (1 : ℝ)))
    {Z : Ω' → ℝ}
    (hS' : TendstoInDistribution (sampledLinearNormalizedSum a ε τ P) atTop Z (fun _ ↦ P) P') :
    TendstoInDistribution (sampledLinearSelfNormalizedSum a ε τ P) atTop Z (fun _ ↦ P) P' := by
  let W : ℕ → Ω → ℝ := fun n ω ↦ √(sampledVarianceRatio a ε τ P n ω)
  have hW_aem (n : ℕ) : AEMeasurable (W n) P :=
    (measurable_sampledVarianceRatio_of_measurable a ε hτ_meas P n).sqrt.aemeasurable
  have hWc (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤ dist (W n ω) 1}) atTop (𝓝 0) := by
    have hR' := (tendstoInMeasure_iff_measureReal_norm.mp hR) δ hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR'
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, Real.dist_eq, Real.norm_eq_abs, W] at hω ⊢
    exact hω.trans (abs_sqrt_sub_one_le_abs_sub_one _)
  have hprod := hS'.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (g := fun p : ℝ × ℝ ↦ p.2 * p.1) (by fun_prop) hW_aem hWc
  have hprod' : TendstoInDistribution (fun n ω ↦ W n ω * sampledLinearNormalizedSum a ε τ P n ω)
      atTop Z (fun _ ↦ P) P' := by
    simpa only [one_mul] using hprod
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hprod'
    (fun n ↦ (measurable_sampledLinearSelfNormalizedSum a hε_meas hτ_meas P n).aemeasurable)
    fun δ hδ ↦ tendsto_const_nhds.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  have hv := variance_sampledLinearSum_pos ha hε_indep hε_ident hε_meas hε_mem hε_mean hσ hε_var
    hτ_pos hτ_meas hτε hn
  have hae := sampledLinearSelfNormalizedSum_ae_eq_sqrt_ratio_mul ha.summable_sq hε_indep hε_ident
    hε_meas hε_mem hε_mean hτ_pos hτ_indep hτ_ident hτ_meas hτε hv
  have h0 : P.real {ω | δ ≤ dist (sampledLinearSelfNormalizedSum a ε τ P n ω)
      (W n ω * sampledLinearNormalizedSum a ε τ P n ω)} = P.real (∅ : Set Ω) :=
    measureReal_congr (hae.mono fun ω hω ↦ by
      change δ ≤ dist (_ : ℝ) _ ↔ False
      simp only [W, hω, dist_self, iff_false, not_le]
      exact hδ)
  exact (h0.trans measureReal_empty).symm

end SelfNormalizedTransfer

/-! ### 2. Theorem 1(i): Gaussian CLT Across All Five Regimes (`\label{clt1}`) -/

section Theorem1PartI

/-- **Theorem 1(i), Finite-Mean Regime** (`\label{clt1}`): if `𝔼[τ₀] < ∞`, then
$S_n(X, T) \xrightarrow{\mathcal{D}} \mathcal{N}(0, 1)$. -/
theorem theorem1_part_i_finite_mean {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {a : ℕ → ℝ} {d C_d : ℝ} (ha : IsLongMemoryFilter a d C_d)
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {σSq : ℝ} (hσ : 0 < σSq) (hε_var : Var[ε 0; P] = σSq)
    {τ : ℕ → Ω → ℕ} (hτ_pos : ∀ i ω, 1 ≤ τ i ω) (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i))
    (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P)
    (hτ_int : Integrable (fun ω ↦ (τ 0 ω : ℝ)) P)
    {N_lim : Ω' → ℝ} (hN_law : HasLaw N_lim (gaussianReal 0 1) P') :
    TendstoInDistribution (sampledLinearSelfNormalizedSum a ε τ P) atTop N_lim (fun _ ↦ P) P' :=
  tendstoInDistribution_selfNormalized_of_ratio_tendstoInMeasure ha hε_indep hε_ident hε_meas
    hε_mem hε_mean hσ hε_var hτ_pos hτ_indep hτ_ident hτ_meas hτε
    (tendstoInMeasure_sampledVarianceRatio_finite_mean ha hε_indep hε_ident hε_meas hε_mem
      hε_mean hσ hε_var hτ_pos hτ_indep hτ_ident hτ_meas hτε hτ_int)
    (tendstoInDistribution_sampledNormalizedSum ha hε_indep hε_ident hε_meas hε_mem hε_mean
      hσ hε_var hτ_pos hτ_indep hτ_ident hτ_meas hτε hN_law)

/-- **Theorem 1(i), Extreme Heavy-Tail Regime** (`\label{clt1}`): if `0 < α < 1 - 2d`, then
$S_n(X, T) \xrightarrow{\mathcal{D}} \mathcal{N}(0, 1)$. -/
theorem theorem1_part_i_lt_one_sub_two_d {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {a : ℕ → ℝ} {d C_d : ℝ} (ha : IsLongMemoryFilter a d C_d)
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {σSq : ℝ} (hσ : 0 < σSq) (hε_var : Var[ε 0; P] = σSq)
    {τ : ℕ → Ω → ℕ} (hτ_pos : ∀ i ω, 1 ≤ τ i ω) (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i))
    (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P)
    {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ} (hτ_law : HasLaw (fun ω ↦ (τ 0 ω : ℝ)) μ P)
    (hht : HasHeavyTail μ α ℓ) (hα : α < 1 - 2 * d)
    {N_lim : Ω' → ℝ} (hN_law : HasLaw N_lim (gaussianReal 0 1) P') :
    TendstoInDistribution (sampledLinearSelfNormalizedSum a ε τ P) atTop N_lim (fun _ ↦ P) P' :=
  tendstoInDistribution_selfNormalized_of_ratio_tendstoInMeasure ha hε_indep hε_ident hε_meas
    hε_mem hε_mean hσ hε_var hτ_pos hτ_indep hτ_ident hτ_meas hτε
    (tendstoInMeasure_sampledVarianceRatio_of_lt_one_sub_two_d ha hε_indep hε_ident hε_meas
      hε_mem hε_mean hσ hε_var hτ_pos hτ_indep hτ_ident hτ_meas hτε hτ_law hht hα)
    (tendstoInDistribution_sampledNormalizedSum ha hε_indep hε_ident hε_meas hε_mem hε_mean
      hσ hε_var hτ_pos hτ_indep hτ_ident hτ_meas hτε hN_law)

/-- **Theorem 1(i), Critical Summable Boundary** (`\label{clt1}`): if `α = 1 - 2d` and
`∑_{h=1}^∞ b_h^{-(1 - 2d)} < ∞`, then $S_n(X, T) \xrightarrow{\mathcal{D}} \mathcal{N}(0, 1)$. -/
theorem theorem1_part_i_critical_summable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {a : ℕ → ℝ} {d C_d : ℝ} (ha : IsLongMemoryFilter a d C_d)
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {σSq : ℝ} (hσ : 0 < σSq) (hε_var : Var[ε 0; P] = σSq)
    {τ : ℕ → Ω → ℕ} (hτ_pos : ∀ i ω, 1 ≤ τ i ω) (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i))
    (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P)
    {μ : Measure ℝ} {ℓ : ℝ → ℝ} (hτ_law : HasLaw (fun ω ↦ (τ 0 ω : ℝ)) μ P)
    (hht : HasHeavyTail μ (1 - 2 * d) ℓ)
    (hb_summ : Summable (fun h : ℕ ↦ (renewalQuantile μ h) ^ (-(1 - 2 * d))))
    {N_lim : Ω' → ℝ} (hN_law : HasLaw N_lim (gaussianReal 0 1) P') :
    TendstoInDistribution (sampledLinearSelfNormalizedSum a ε τ P) atTop N_lim (fun _ ↦ P) P' :=
  tendstoInDistribution_selfNormalized_of_ratio_tendstoInMeasure ha hε_indep hε_ident hε_meas
    hε_mem hε_mean hσ hε_var hτ_pos hτ_indep hτ_ident hτ_meas hτε
    (tendstoInMeasure_sampledVarianceRatio_critical_summable ha hε_indep hε_ident hε_meas hε_mem
      hε_mean hσ hε_var hτ_pos hτ_indep hτ_ident hτ_meas hτε hτ_law hht hb_summ)
    (tendstoInDistribution_sampledNormalizedSum ha hε_indep hε_ident hε_meas hε_mem hε_mean
      hσ hε_var hτ_pos hτ_indep hτ_ident hτ_meas hτε hN_law)

/-- **Theorem 1(i), Critical Non-Summable Boundary** (`\label{clt1}`): if `α = 1 - 2d` and
`∑_{h=1}^∞ b_h^{-(1 - 2d)} = ∞`, then $S_n(X, T) \xrightarrow{\mathcal{D}} \mathcal{N}(0, 1)$. -/
theorem theorem1_part_i_critical_nonsummable {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {a : ℕ → ℝ} {d C_d : ℝ} (ha : IsLongMemoryFilter a d C_d)
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {σSq : ℝ} (hσ : 0 < σSq) (hε_var : Var[ε 0; P] = σSq)
    {τ : ℕ → Ω → ℕ} (hτ_pos : ∀ i ω, 1 ≤ τ i ω) (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i))
    (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P) {ℓ : ℝ → ℝ}
    (hht : HasHeavyTail (P.map fun ω ↦ (τ 0 ω : ℝ)) (1 - 2 * d) ℓ)
    (hnot : ¬ Summable (fun h : ℕ ↦
      (renewalQuantile (P.map fun ω ↦ (τ 0 ω : ℝ)) h) ^ (-(1 - 2 * d))))
    {N_lim : Ω' → ℝ} (hN_law : HasLaw N_lim (gaussianReal 0 1) P') :
    TendstoInDistribution (sampledLinearSelfNormalizedSum a ε τ P) atTop N_lim (fun _ ↦ P) P' :=
  tendstoInDistribution_selfNormalized_of_ratio_tendstoInMeasure ha hε_indep hε_ident hε_meas
    hε_mem hε_mean hσ hε_var hτ_pos hτ_indep hτ_ident hτ_meas hτε
    (by
      have hfun : sampledVarianceRatio a ε τ P = fun n ω ↦
          (Var[sampledLinearSum a ε τ n; P | renewalSigma τ]) ω /
            Var[sampledLinearSum a ε τ n; P] := by
        ext n ω; exact sampledVarianceRatio_apply a ε τ P n ω
      rw [hfun]
      exact tendstoInMeasure_condVarRatio_critical_nonsummable ha hε_indep hε_ident hε_meas hε_mem
        hε_mean hσ hε_var hτ_indep hτ_meas hτ_ident hτ_pos hτε hht hnot)
    (tendstoInDistribution_sampledNormalizedSum ha hε_indep hε_ident hε_meas hε_mem hε_mean
      hσ hε_var hτ_pos hτ_indep hτ_ident hτ_meas hτε hN_law)

/-- **Theorem 1(i), Harmonic Boundary** (`\label{clt1}`): if `α = 1` with `𝔼[τ₀] = ∞`, then
$S_n(X, T) \xrightarrow{\mathcal{D}} \mathcal{N}(0, 1)$. -/
theorem theorem1_part_i_alpha_one {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {a : ℕ → ℝ} {d C_d : ℝ} (ha : IsLongMemoryFilter a d C_d)
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {σSq : ℝ} (hσ : 0 < σSq) (hε_var : Var[ε 0; P] = σSq)
    {τ : ℕ → Ω → ℕ} (hτ_pos : ∀ i ω, 1 ≤ τ i ω) (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i))
    (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P)
    {μ : Measure ℝ} {ℓ : ℝ → ℝ} (hτ_law : HasLaw (fun ω ↦ (τ 0 ω : ℝ)) μ P)
    (hht : HasHeavyTail μ 1 ℓ) (hnot : ¬ Integrable id μ)
    {N_lim : Ω' → ℝ} (hN_law : HasLaw N_lim (gaussianReal 0 1) P') :
    TendstoInDistribution (sampledLinearSelfNormalizedSum a ε τ P) atTop N_lim (fun _ ↦ P) P' :=
  tendstoInDistribution_selfNormalized_of_ratio_tendstoInMeasure ha hε_indep hε_ident hε_meas
    hε_mem hε_mean hσ hε_var hτ_pos hτ_indep hτ_ident hτ_meas hτε
    (tendstoInMeasure_sampledVarianceRatio_alpha_one ha hε_indep hε_ident hε_meas hε_mem hε_mean
      hσ hε_var hτ_pos hτ_indep hτ_ident hτ_meas hτε hτ_law hht hnot)
    (tendstoInDistribution_sampledNormalizedSum ha hε_indep hε_ident hε_meas hε_mem hε_mean
      hσ hε_var hτ_pos hτ_indep hτ_ident hτ_meas hτε hN_law)

/-- **Theorem 1(i), Unified Heavy-Tail Formulation** (`\label{clt1}`): combines the finite-mean
regime and all infinite-mean Gaussian heavy-tail regimes (`0 < α ≤ 1 - 2d` or `α = 1`) into a
single statement. -/
theorem theorem1_part_i_heavyTail {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {a : ℕ → ℝ} {d C_d : ℝ} (ha : IsLongMemoryFilter a d C_d)
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {σSq : ℝ} (hσ : 0 < σSq) (hε_var : Var[ε 0; P] = σSq)
    {τ : ℕ → Ω → ℕ} (hτ_pos : ∀ i ω, 1 ≤ τ i ω) (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i))
    (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P)
    (hreg : Integrable (fun ω ↦ (τ 0 ω : ℝ)) P ∨
      ∃ (α : ℝ) (ℓ : ℝ → ℝ),
        HasHeavyTail (P.map fun ω ↦ (τ 0 ω : ℝ)) α ℓ ∧ (0 < α ∧ α ≤ 1 - 2 * d ∨ α = 1))
    {N_lim : Ω' → ℝ} (hN_law : HasLaw N_lim (gaussianReal 0 1) P') :
    TendstoInDistribution (sampledLinearSelfNormalizedSum a ε τ P) atTop N_lim (fun _ ↦ P) P' := by
  by_cases hint : Integrable (fun ω ↦ (τ 0 ω : ℝ)) P
  · exact theorem1_part_i_finite_mean ha hε_indep hε_ident hε_meas hε_mem hε_mean hσ hε_var
      hτ_pos hτ_indep hτ_ident hτ_meas hτε hint hN_law
  · rcases hreg with hbad | ⟨α, ℓ, hht, hα⟩
    · exact absurd hbad hint
    · let τ₀ : Ω → ℝ := fun ω ↦ (τ 0 ω : ℝ)
      have hτ₀_meas : Measurable τ₀ := Measurable.of_discrete.comp (hτ_meas 0)
      have hτ_law : HasLaw τ₀ (P.map τ₀) P := ⟨hτ₀_meas.aemeasurable, rfl⟩
      rcases hα with ⟨hα0, hα_le⟩ | rfl
      · rcases lt_or_eq_of_le hα_le with hα_lt | rfl
        · exact theorem1_part_i_lt_one_sub_two_d ha hε_indep hε_ident hε_meas hε_mem hε_mean hσ
            hε_var hτ_pos hτ_indep hτ_ident hτ_meas hτε hτ_law hht hα_lt hN_law
        · by_cases hb_summ : Summable (fun h : ℕ ↦ (renewalQuantile (P.map τ₀) h) ^ (-(1 - 2 * d)))
          · exact theorem1_part_i_critical_summable ha hε_indep hε_ident hε_meas hε_mem hε_mean
              hσ hε_var hτ_pos hτ_indep hτ_ident hτ_meas hτε hτ_law hht hb_summ hN_law
          · exact theorem1_part_i_critical_nonsummable ha hε_indep hε_ident hε_meas hε_mem
              hε_mean hσ hε_var hτ_pos hτ_indep hτ_ident hτ_meas hτε hht hb_summ hN_law
      · have hnot_id : ¬ Integrable id (P.map τ₀) := fun hid ↦ hint <|
          (integrable_map_measure aestronglyMeasurable_id hτ₀_meas.aemeasurable).mp hid
        exact theorem1_part_i_alpha_one ha hε_indep hε_ident hε_meas hε_mem hε_mean hσ hε_var
          hτ_pos hτ_indep hτ_ident hτ_meas hτε hτ_law hht hnot_id hN_law

/-- **Theorem 1(i), Literal Discrete-Tail Formulation** (`\label{clt1}`, `subsampling.tex:376`):
for a causal long-memory linear process (`IsLongMemoryFilter a d C_d`, `0 < d < 1 / 2`) with
two-sided i.i.d. centered `L²` innovations `ε_j` (`Var[ε₀] = σ² > 0`) and independent positive
integer renewal interarrivals `τ_i ≥ 1`, if either `𝔼[τ₀] < ∞` or `P(τ₀ > k) = k^{-α} ℓ₀(k)`
(`k ≥ 1`) for some slowly varying function `ℓ₀` with `0 < α ≤ 1 - 2d` or `α = 1`, then
$S_n(X, T) \xrightarrow{\mathcal{D}} \mathcal{N}(0, 1)$. -/
theorem theorem1_part_i {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {a : ℕ → ℝ} {d C_d : ℝ} (ha : IsLongMemoryFilter a d C_d)
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {σSq : ℝ} (hσ : 0 < σSq) (hε_var : Var[ε 0; P] = σSq)
    {τ : ℕ → Ω → ℕ} (hτ_pos : ∀ i ω, 1 ≤ τ i ω) (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i))
    (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P)
    (hreg : Integrable (fun ω ↦ (τ 0 ω : ℝ)) P ∨
      ∃ (α : ℝ) (ℓ₀ : ℝ → ℝ), IsSlowlyVarying ℓ₀ ∧ (0 < α ∧ α ≤ 1 - 2 * d ∨ α = 1) ∧
        ∀ k : ℕ, 1 ≤ k → P.real {ω | (k : ℝ) < (τ 0 ω : ℝ)} = (k : ℝ) ^ (-α) * ℓ₀ k)
    {N_lim : Ω' → ℝ} (hN_law : HasLaw N_lim (gaussianReal 0 1) P') :
    TendstoInDistribution (sampledLinearSelfNormalizedSum a ε τ P) atTop N_lim (fun _ ↦ P) P' := by
  refine theorem1_part_i_heavyTail ha hε_indep hε_ident hε_meas hε_mem hε_mean hσ hε_var hτ_pos
    hτ_indep hτ_ident hτ_meas hτε (hreg.imp id fun ⟨α, ℓ₀, hℓ₀, hα, htail⟩ ↦ ?_) hN_law
  have hα0 : 0 < α := hα.elim (fun h ↦ h.1) (fun h ↦ by linarith)
  have hα1 : α ≤ 1 := hα.elim (fun h ↦ by linarith [ha.1]) (fun h ↦ h.le)
  have hτ₀_meas : Measurable (fun ω ↦ (τ 0 ω : ℝ)) := Measurable.of_discrete.comp (hτ_meas 0)
  exact ⟨α, tailFactor (P.map fun ω ↦ (τ 0 ω : ℝ)) α,
    (HasHeavyTail.of_discrete_Ioi_unconditional hτ₀_meas
      (ae_of_all _ fun ω ↦ ⟨τ 0 ω, hτ_pos 0 ω, rfl⟩) hα0 hα1 hℓ₀ htail).1, hα⟩

end Theorem1PartI

/-! ### 3. Theorem 1(ii): Normal Variance Mixture Limit (`\label{clt11}`) -/

section Theorem1PartII

/-- **Theorem 1(ii), Heavy-Tail Formulation** (`\label{clt11}`): when `1 - 2d < α < 1`,
$S_n(X, T) \xrightarrow{\mathcal{D}} \sqrt{Z(\alpha, d)}\, N$ for any independent
$Z_{\lim} \sim Z(\alpha, d)$ (realized via any unit-Laplace $\alpha$-stable subordinator $L$)
and $N_{\lim} \sim \mathcal{N}(0, 1)$, and the limit law is strictly non-Gaussian
(`nvmLimitLaw α d ≠ gaussianReal 0 1`). -/
theorem theorem1_part_ii {Ω Ω' Ω'' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace Ω''] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {P'' : Measure Ω''} {L : ℝ → Ω'' → ℝ}
    {a : ℕ → ℝ} {d C_d : ℝ} (ha : IsLongMemoryFilter a d C_d)
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {σSq : ℝ} (hσ : 0 < σSq) (hε_var : Var[ε 0; P] = σSq)
    {τ : ℕ → Ω → ℕ} (hτ_pos : ∀ i ω, 1 ≤ τ i ω) (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i))
    (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P)
    {α : ℝ} {ℓ : ℝ → ℝ} (hht : HasHeavyTail (P.map fun ω ↦ (τ 0 ω : ℝ)) α ℓ)
    (hrα : 1 - 2 * d < α) (hα1 : α < 1) (hL : IsUnitAlphaStableSubordinator P'' L α)
    {Z_lim N_lim : Ω' → ℝ} (hZ_law : HasLaw Z_lim (P''.map (randomVarianceZ L α d)) P')
    (hN_law : HasLaw N_lim (gaussianReal 0 1) P') (hIndep : IndepFun Z_lim N_lim P') :
    TendstoInDistribution (sampledLinearSelfNormalizedSum a ε τ P) atTop
      (fun ω' ↦ √(Z_lim ω') * N_lim ω') (fun _ ↦ P) P' ∧
      nvmLimitLaw α d ≠ gaussianReal 0 1 := by
  have hid := hL.identDistrib_randomVarianceZ
    (isUnitAlphaStableSubordinator_stableSubordinator hL.alpha_pos hL.alpha_lt_one) ha.2.1 hrα
  have hZ_can :
      HasLaw Z_lim ((stableSubordinatorProb α).map (canonicalRandomVarianceZ α d)) P' := by
    refine ⟨hZ_law.aemeasurable, hZ_law.map_eq.trans ?_⟩
    simpa only [canonicalRandomVarianceZ_def] using hid.map_eq
  have hjoint := (tendstoInDistribution_condVarRatio_prod_normalizedSum ha hε_indep hε_ident
    hε_meas hε_mem hε_mean hσ hε_var hτ_pos hτ_indep hτ_ident hτ_meas hτε hht hrα hα1 hZ_can
    hN_law hIndep).continuous_comp (g := fun p : ℝ × ℝ ↦ √p.1 * p.2) (by fun_prop)
  refine ⟨tendstoInDistribution_of_tendsto_measure_dist_ge hjoint
    (fun n ↦ (measurable_sampledLinearSelfNormalizedSum a hε_meas hτ_meas P n).aemeasurable)
    (fun δ hδ ↦ tendsto_const_nhds.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)),
    nvmLimitLaw_ne_gaussianReal_std ha.2.1 hrα hα1⟩
  have hv := variance_sampledLinearSum_pos ha hε_indep hε_ident hε_meas hε_mem hε_mean hσ hε_var
    hτ_pos hτ_meas hτε hn
  have hae := sampledLinearSelfNormalizedSum_ae_eq_sqrt_ratio_mul ha.summable_sq hε_indep hε_ident
    hε_meas hε_mem hε_mean hτ_pos hτ_indep hτ_ident hτ_meas hτε hv
  have h0 : P.real {ω | δ ≤ dist (sampledLinearSelfNormalizedSum a ε τ P n ω)
      (((fun p : ℝ × ℝ ↦ √p.1 * p.2) ∘ fun ω ↦
        ((Var[sampledLinearSum a ε τ n; P | renewalSigma τ]) ω /
          Var[sampledLinearSum a ε τ n; P],
         sampledLinearNormalizedSum a ε τ P n ω)) ω)} = P.real (∅ : Set Ω) :=
    measureReal_congr (hae.mono fun ω hω ↦ by
      change δ ≤ dist (_ : ℝ) _ ↔ False
      simp only [Function.comp_def, ← sampledVarianceRatio_apply, hω, dist_self, iff_false, not_le]
      exact hδ)
  exact (h0.trans measureReal_empty).symm

/-- **Theorem 1(ii), Canonical Weak-Convergence Form** (`\label{clt11}`): when `1 - 2d < α < 1`,
the law of `S_n(X, T)` converges weakly as a `ProbabilityMeasure ℝ` to the strictly non-Gaussian
limit law `nvmLimitLaw α d`. -/
theorem theorem1_part_ii_canonical {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : ℕ → ℝ} {d C_d : ℝ} (ha : IsLongMemoryFilter a d C_d)
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {σSq : ℝ} (hσ : 0 < σSq) (hε_var : Var[ε 0; P] = σSq)
    {τ : ℕ → Ω → ℕ} (hτ_pos : ∀ i ω, 1 ≤ τ i ω) (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i))
    (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P)
    {α : ℝ} {ℓ : ℝ → ℝ} (hht : HasHeavyTail (P.map fun ω ↦ (τ 0 ω : ℝ)) α ℓ)
    (hrα : 1 - 2 * d < α) (hα1 : α < 1) :
    TendstoInDistribution (sampledLinearSelfNormalizedSum a ε τ P) atTop
      (fun ω' : Measure (ℝ × ℝ) × ℝ ↦ √(canonicalRandomVarianceZ α d ω'.1) * ω'.2)
      (fun _ ↦ P) ((stableSubordinatorProb α).prod (gaussianReal 0 1)) ∧
      Tendsto (fun n : ℕ ↦ (P.map (sampledLinearSelfNormalizedSum a ε τ P n)).toProbabilityMeasure)
        atTop (𝓝 (nvmLimitLaw α d).toProbabilityMeasure) ∧
      nvmLimitLaw α d ≠ gaussianReal 0 1 := by
  have hjoint := (tendstoInDistribution_condVarRatio_prod_normalizedSum_canonical ha hε_indep
    hε_ident hε_meas hε_mem hε_mean hσ hε_var hτ_pos hτ_indep hτ_ident hτ_meas hτε hht hrα
    hα1).continuous_comp (g := fun p : ℝ × ℝ ↦ √p.1 * p.2) (by fun_prop)
  have htd : TendstoInDistribution (sampledLinearSelfNormalizedSum a ε τ P) atTop
      (fun ω' : Measure (ℝ × ℝ) × ℝ ↦ √(canonicalRandomVarianceZ α d ω'.1) * ω'.2)
      (fun _ ↦ P) ((stableSubordinatorProb α).prod (gaussianReal 0 1)) := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hjoint
      (fun n ↦ (measurable_sampledLinearSelfNormalizedSum a hε_meas hτ_meas P n).aemeasurable)
      (fun δ hδ ↦ tendsto_const_nhds.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_))
    have hv := variance_sampledLinearSum_pos ha hε_indep hε_ident hε_meas hε_mem hε_mean hσ hε_var
      hτ_pos hτ_meas hτε hn
    have hae := sampledLinearSelfNormalizedSum_ae_eq_sqrt_ratio_mul ha.summable_sq hε_indep
      hε_ident hε_meas hε_mem hε_mean hτ_pos hτ_indep hτ_ident hτ_meas hτε hv
    have h0 : P.real {ω | δ ≤ dist (sampledLinearSelfNormalizedSum a ε τ P n ω)
        (((fun p : ℝ × ℝ ↦ √p.1 * p.2) ∘ fun ω ↦
          ((Var[sampledLinearSum a ε τ n; P | renewalSigma τ]) ω /
            Var[sampledLinearSum a ε τ n; P],
           sampledLinearNormalizedSum a ε τ P n ω)) ω)} = P.real (∅ : Set Ω) :=
      measureReal_congr (hae.mono fun ω hω ↦ by
        change δ ≤ dist (_ : ℝ) _ ↔ False
        simp only [Function.comp_def, ← sampledVarianceRatio_apply, hω, dist_self, iff_false,
          not_le]
        exact hδ)
    exact (h0.trans measureReal_empty).symm
  refine ⟨htd, ?_, nvmLimitLaw_ne_gaussianReal_std ha.2.1 hrα hα1⟩
  have hmap_eq : (((stableSubordinatorProb α).prod (gaussianReal 0 1)).map
        (fun ω' : Measure (ℝ × ℝ) × ℝ ↦ √(canonicalRandomVarianceZ α d ω'.1) * ω'.2)) =
      nvmLimitLaw α d := (nvmLimitLaw_def α d).symm
  have h_pm := htd.tendsto
  have h_lim : (⟨((stableSubordinatorProb α).prod (gaussianReal 0 1)).map
      (fun ω' : Measure (ℝ × ℝ) × ℝ ↦ √(canonicalRandomVarianceZ α d ω'.1) * ω'.2),
      inferInstance⟩ : ProbabilityMeasure ℝ) = (nvmLimitLaw α d).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective hmap_eq
  rwa [h_lim] at h_pm

/-- **Theorem 1(ii), Literal Discrete-Tail Formulation** (`\label{clt11}`, `subsampling.tex:380`):
if `P(τ₀ > k) = k^{-α} ℓ₀(k)` (`k ≥ 1`) for a slowly varying function `ℓ₀` with `1 - 2d < α < 1`,
then `S_n(X, T)` converges in distribution to `nvmLimitLaw α d ≠ gaussianReal 0 1`. -/
theorem theorem1_part_ii_discrete {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : ℕ → ℝ} {d C_d : ℝ} (ha : IsLongMemoryFilter a d C_d)
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {σSq : ℝ} (hσ : 0 < σSq) (hε_var : Var[ε 0; P] = σSq)
    {τ : ℕ → Ω → ℕ} (hτ_pos : ∀ i ω, 1 ≤ τ i ω) (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i))
    (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P)
    {α : ℝ} {ℓ₀ : ℝ → ℝ} (hℓ₀ : IsSlowlyVarying ℓ₀) (hrα : 1 - 2 * d < α) (hα1 : α < 1)
    (htail : ∀ k : ℕ, 1 ≤ k → P.real {ω | (k : ℝ) < (τ 0 ω : ℝ)} = (k : ℝ) ^ (-α) * ℓ₀ k) :
    TendstoInDistribution (sampledLinearSelfNormalizedSum a ε τ P) atTop
      (fun ω' : Measure (ℝ × ℝ) × ℝ ↦ √(canonicalRandomVarianceZ α d ω'.1) * ω'.2)
      (fun _ ↦ P) ((stableSubordinatorProb α).prod (gaussianReal 0 1)) ∧
      Tendsto (fun n : ℕ ↦ (P.map (sampledLinearSelfNormalizedSum a ε τ P n)).toProbabilityMeasure)
        atTop (𝓝 (nvmLimitLaw α d).toProbabilityMeasure) ∧
      nvmLimitLaw α d ≠ gaussianReal 0 1 := by
  have hα0 : 0 < α := by linarith [ha.2.1]
  have hτ₀_meas : Measurable (fun ω ↦ (τ 0 ω : ℝ)) := Measurable.of_discrete.comp (hτ_meas 0)
  have hht := (HasHeavyTail.of_discrete_Ioi_unconditional hτ₀_meas
    (ae_of_all _ fun ω ↦ ⟨τ 0 ω, hτ_pos 0 ω, rfl⟩) hα0 hα1.le hℓ₀ htail).1
  exact theorem1_part_ii_canonical ha hε_indep hε_ident hε_meas hε_mem hε_mean hσ hε_var hτ_pos
    hτ_indep hτ_ident hτ_meas hτε hht hrα hα1

end Theorem1PartII

/-! ### 4. Theorem 1(iii) and Phase Diagram Classification -/

section Theorem1PartIIIAndPhaseDiagram

/-- **Theorem 1(iii)** (`\label{them1}` (iii), `\label{moments_problem}`, `\label{continuity}`):
for `0 < d < 1 / 2` and `1 - 2d < α < 1`, the random variance `Z(α, d)` satisfies Carleman's
series divergence and is uniquely determined by its moments; moreover `Z(α, d) →^P 1` and
`nvmLimitLaw α d →^d N(0, 1)` as `α ↓ 1 - 2d` and as `α ↑ 1`. -/
theorem theorem1_part_iii {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) :
    (∀ {α : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ → Ω → ℝ},
      1 - 2 * d < α → ∀ hsub : IsUnitAlphaStableSubordinator P L α,
        ¬ Summable (fun k : ℕ ↦
          (∫ ω, (randomVarianceZ L α d ω) ^ (k + 1) ∂P) ^ (-(1 : ℝ) / ((k : ℝ) + 1))) ∧
        IsMomentDeterminate
          (⟨P.map (randomVarianceZ L α d),
            (Measure.isProbabilityMeasure_map_iff
              (hsub.measurable_randomVarianceZ d).aemeasurable).mpr
                hsub.isProbabilityMeasure⟩ :
            ProbabilityMeasure ℝ)) ∧
    (∀ {Ω : ℝ → Type*} [∀ α, MeasurableSpace (Ω α)] (P : ∀ α, Measure (Ω α))
      (L : ∀ α, ℝ → Ω α → ℝ),
      (∀ᶠ α in 𝓝[>] (1 - 2 * d), IsUnitAlphaStableSubordinator (P α) (L α) α) →
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun α ↦ P α {ω | ε ≤ |randomVarianceZ (L α) α d ω - 1|})
          (𝓝[>] (1 - 2 * d)) (𝓝 0)) ∧
    (∀ {Ω : ℝ → Type*} [∀ α, MeasurableSpace (Ω α)] (P : ∀ α, Measure (Ω α))
      (L : ∀ α, ℝ → Ω α → ℝ),
      (∀ᶠ α in 𝓝[<] (1 : ℝ), IsUnitAlphaStableSubordinator (P α) (L α) α) →
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun α ↦ P α {ω | ε ≤ |randomVarianceZ (L α) α d ω - 1|}) (𝓝[<] 1) (𝓝 0)) ∧
    Tendsto (fun α : ℝ ↦ (nvmLimitLaw α d).toProbabilityMeasure)
      (𝓝[>] (1 - 2 * d)) (𝓝 (gaussianReal 0 1).toProbabilityMeasure) ∧
    Tendsto (fun α : ℝ ↦ (nvmLimitLaw α d).toProbabilityMeasure)
      (𝓝[<] 1) (𝓝 (gaussianReal 0 1).toProbabilityMeasure) :=
  ⟨fun hrα hsub ↦ ⟨hsub.not_summable_rpow_neg_integral_pow_randomVarianceZ hd1 hrα,
      hsub.isMomentDeterminate_randomVarianceZ hd1 hrα⟩,
    fun P L hL _ hε ↦ tendsto_measure_randomVarianceZ_sub_one_nhdsWithin_Ioi hd0 hd1 P L hL hε,
    fun P L hL _ hε ↦ tendsto_measure_randomVarianceZ_sub_one_nhdsWithin_Iio hd0 hd1 P L hL hε,
    tendsto_nvmLimitLaw_nhdsWithin_Ioi hd0 hd1,
    tendsto_nvmLimitLaw_nhdsWithin_Iio hd0 hd1⟩

/-- Asymptotic regime of the self-normalized partial sum $S_n(X, T)$ across the $(d, \alpha)$
phase diagram (`subsampling.tex:405-440`). -/
inductive LimitRegime : Type
  | gaussian : LimitRegime
  | normalVarianceMixture (α d : ℝ) : LimitRegime
  deriving DecidableEq

/-- Canonical limit distribution associated to a `LimitRegime`. -/
@[expose] def LimitRegime.measure : LimitRegime → Measure ℝ
  | .gaussian => gaussianReal 0 1
  | .normalVarianceMixture α d => nvmLimitLaw α d

/-- Definitional simplification for `LimitRegime.gaussian.measure`. -/
@[simp] lemma LimitRegime.measure_gaussian : LimitRegime.gaussian.measure = gaussianReal 0 1 :=
  rfl

/-- Definitional simplification for `(LimitRegime.normalVarianceMixture α d).measure`. -/
@[simp] lemma LimitRegime.measure_normalVarianceMixture (α d : ℝ) :
    (LimitRegime.normalVarianceMixture α d).measure = nvmLimitLaw α d := rfl

/-- Canonical limit `ProbabilityMeasure ℝ` associated to a `LimitRegime`. -/
@[expose] def LimitRegime.probMeasure : LimitRegime → ProbabilityMeasure ℝ
  | .gaussian => (gaussianReal 0 1).toProbabilityMeasure
  | .normalVarianceMixture α d => (nvmLimitLaw α d).toProbabilityMeasure

/-- Definitional simplification for `LimitRegime.gaussian.probMeasure`. -/
@[simp] lemma LimitRegime.probMeasure_gaussian :
    LimitRegime.gaussian.probMeasure = (gaussianReal 0 1).toProbabilityMeasure := rfl

/-- Definitional simplification for `(LimitRegime.normalVarianceMixture α d).probMeasure`. -/
@[simp] lemma LimitRegime.probMeasure_normalVarianceMixture (α d : ℝ) :
    (LimitRegime.normalVarianceMixture α d).probMeasure = (nvmLimitLaw α d).toProbabilityMeasure :=
  rfl

/-- Coercion from `LimitRegime.probMeasure` back to `Measure ℝ` recovers `LimitRegime.measure`. -/
@[simp] lemma LimitRegime.coe_probMeasure (reg : LimitRegime) :
    (reg.probMeasure : Measure ℝ) = reg.measure := by
  cases reg <;> rfl

/-- Classification function on the `(d, α)` phase diagram (`subsampling.tex:405-440`) distinguishing
the Gaussian regions (`𝔼[τ₀] < ∞`, `0 < α ≤ 1 - 2d`, and `α = 1`) from the open intermediate
Normal Variance Mixture wedge (`1 - 2d < α < 1` with `𝔼[τ₀] = ∞`). -/
@[expose] def phaseDiagramRegime {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ₀ : Ω → ℕ) (α d : ℝ) : LimitRegime :=
  @ite LimitRegime (Integrable (fun ω ↦ (τ₀ ω : ℝ)) P ∨ α ≤ 1 - 2 * d ∨ α = 1)
    (Classical.propDecidable _) .gaussian (.normalVarianceMixture α d)

/-- Simplification of `phaseDiagramRegime` on the Gaussian regions. -/
@[simp] lemma phaseDiagramRegime_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ₀ : Ω → ℕ} {α d : ℝ} (h : Integrable (fun ω ↦ (τ₀ ω : ℝ)) P ∨ α ≤ 1 - 2 * d ∨ α = 1) :
    phaseDiagramRegime P τ₀ α d = .gaussian := by
  unfold phaseDiagramRegime
  cases Classical.propDecidable (Integrable (fun ω ↦ (τ₀ ω : ℝ)) P ∨ α ≤ 1 - 2 * d ∨ α = 1) with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

/-- Simplification of `phaseDiagramRegime` on the Normal Variance Mixture wedge. -/
@[simp] lemma phaseDiagramRegime_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ₀ : Ω → ℕ} {α d : ℝ}
    (h : ¬ (Integrable (fun ω ↦ (τ₀ ω : ℝ)) P ∨ α ≤ 1 - 2 * d ∨ α = 1)) :
    phaseDiagramRegime P τ₀ α d = .normalVarianceMixture α d := by
  unfold phaseDiagramRegime
  cases Classical.propDecidable (Integrable (fun ω ↦ (τ₀ ω : ℝ)) P ∨ α ≤ 1 - 2 * d ∨ α = 1) with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

/-- **Phase-diagram soundness** (`subsampling.tex:405-440`): for every `(α, d)` and positive
integer heavy-tail renewal distribution `τ` (`0 < d < 1 / 2`, `α > 0`, with `α ≤ 1` when infinite
mean holds), `phaseDiagramRegime P (τ 0) α d` selects the true weak limit law of `S_n(X, T)`, and
distinct regime labels produce distinct limit laws (`nvmLimitLaw α d ≠ gaussianReal 0 1`). -/
theorem phaseDiagram_classification {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : ℕ → ℝ} {d C_d : ℝ} (ha : IsLongMemoryFilter a d C_d)
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {σSq : ℝ} (hσ : 0 < σSq) (hε_var : Var[ε 0; P] = σSq)
    {τ : ℕ → Ω → ℕ} (hτ_pos : ∀ i ω, 1 ≤ τ i ω) (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i))
    (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P)
    {α : ℝ} (hα0 : 0 < α)
    (hmodel : Integrable (fun ω ↦ (τ 0 ω : ℝ)) P ∨
      ∃ ℓ₀ : ℝ → ℝ, IsSlowlyVarying ℓ₀ ∧ α ≤ 1 ∧
        ∀ k : ℕ, 1 ≤ k → P.real {ω | (k : ℝ) < (τ 0 ω : ℝ)} = (k : ℝ) ^ (-α) * ℓ₀ k) :
    let reg := phaseDiagramRegime P (τ 0) α d
    (reg = .gaussian ↔
      Integrable (fun ω ↦ (τ 0 ω : ℝ)) P ∨ α ≤ 1 - 2 * d ∨ α = 1) ∧
    (reg = .normalVarianceMixture α d ↔
      ¬ Integrable (fun ω ↦ (τ 0 ω : ℝ)) P ∧ 1 - 2 * d < α ∧ α < 1) ∧
    Tendsto (fun n : ℕ ↦ (P.map (sampledLinearSelfNormalizedSum a ε τ P n)).toProbabilityMeasure)
      atTop (𝓝 reg.probMeasure) ∧
    (reg = .normalVarianceMixture α d → reg.measure ≠ gaussianReal 0 1) := by
  intro reg
  by_cases hcond : Integrable (fun ω ↦ (τ 0 ω : ℝ)) P ∨ α ≤ 1 - 2 * d ∨ α = 1
  · have hreg : reg = .gaussian := phaseDiagramRegime_pos hcond
    have hgauss := theorem1_part_i ha hε_indep hε_ident hε_meas hε_mem hε_mean hσ hε_var hτ_pos
      hτ_indep hτ_ident hτ_meas hτε (by
        rcases hmodel with hint | ⟨ℓ₀, hℓ₀, hα1, htail⟩
        · exact Or.inl hint
        · rcases hcond with hint | hle | rfl
          · exact Or.inl hint
          · exact Or.inr ⟨α, ℓ₀, hℓ₀, Or.inl ⟨hα0, hle⟩, htail⟩
          · exact Or.inr ⟨1, ℓ₀, hℓ₀, Or.inr rfl, htail⟩) (HasLaw.id (μ := gaussianReal 0 1))
    refine ⟨by simp [hreg, hcond], ?_, ?_, fun hbad ↦ by simp [hreg] at hbad⟩
    · simp only [hreg, reduceCtorEq, false_iff, not_and, not_lt]
      intro hint hlt
      rcases hcond with h1 | h2 | rfl
      · exact absurd h1 hint
      · exact absurd hlt (not_lt.mpr h2)
      · exact le_rfl
    · have h_pm := hgauss.tendsto
      have h_lim : (⟨(gaussianReal 0 1).map id, inferInstance⟩ : ProbabilityMeasure ℝ) =
          reg.probMeasure := by
        apply ProbabilityMeasure.toMeasure_injective
        rw [LimitRegime.coe_probMeasure, hreg, LimitRegime.measure_gaussian]
        change Measure.map id (gaussianReal 0 1) = gaussianReal 0 1
        exact Measure.map_id
      rwa [h_lim] at h_pm
  · have hreg : reg = .normalVarianceMixture α d := phaseDiagramRegime_neg hcond
    have hnot_int : ¬ Integrable (fun ω ↦ (τ 0 ω : ℝ)) P := fun h ↦ hcond (Or.inl h)
    rcases hmodel with hint | ⟨ℓ₀, hℓ₀, hα1, htail⟩
    · exact absurd hint hnot_int
    · have hrα : 1 - 2 * d < α := lt_of_not_ge fun hle ↦ hcond (Or.inr (Or.inl hle))
      have hα_lt1 : α < 1 := lt_of_le_of_ne hα1 fun heq ↦ hcond (Or.inr (Or.inr heq))
      have hnvm := theorem1_part_ii_discrete ha hε_indep hε_ident hε_meas hε_mem hε_mean hσ hε_var
        hτ_pos hτ_indep hτ_ident hτ_meas hτε hℓ₀ hrα hα_lt1 htail
      refine ⟨by simp [hreg, hcond], by simp [hreg, hnot_int, hrα, hα_lt1], ?_, ?_⟩
      · simpa [hreg] using hnvm.2.1
      · intro _; simpa [hreg] using hnvm.2.2

end Theorem1PartIIIAndPhaseDiagram

end Papers.arxiv_2409_09498

end
