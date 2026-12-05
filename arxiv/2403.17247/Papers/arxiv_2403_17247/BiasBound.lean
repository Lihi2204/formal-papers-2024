module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolò Dal Fabbro, Arman Adibi, H. Vincent
   Poor, Sanjeev R. Kulkarni, Aritra Mitra, George J. Pappas, "DASA: Delay-Adaptive Multi-Agent
   Stochastic Approximation", arXiv:2403.17247 (v1), https://arxiv.org/abs/2403.17247. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_17247.BiasBoundSteps
public import Papers.arxiv_2403_17247.BiasBoundKbar
public import PaperLib.Statistics.Bayesian.MeanSquareError

/-!
# Stochastic-Markov Bias Inner-Product Bound (Lemma 5) for `DASA`

Formalizes Lemma 5 (`\label{lemma:psik}`, eq. 20) of Dal Fabbro et al. (`arXiv:2403.17247v1`) in
both weighted (`bound_psi_k_weighted`) and unweighted (`bound_psi_k`) forms for every step
$k \in \mathbb{N}$ without any $\tau_{\max}$ or burn-in step restriction, chaining
`MarkovProperties` (`integral_inner_deltaG_le`), `MomentBounds` (`bounds_grouped_weighted`),
`BiasBoundSteps` (`bound_K1_of_active`, `bound_K21_K23_step`, `bound_K22_barK1_step`,
`bound_K22_barK2_step`), and `BiasBoundKbar` (`bound_psi_k_Kbar1_weighted`,
`bound_psi_k_Kbar2_weighted`) to obtain
$\mathbb{E}[w \mathcal{X}_k \psi_k] \le 469 \alpha \tau_{\mathrm{mix}} L^2
\mathbb{E}[w \delta_k^2] + 575 \alpha \tau_{\mathrm{mix}} D_{\mathrm{gen}} \mathbb{E}[w]$.

## Main declarations

* `Papers.«arxiv-2403.17247».bound_psi_k_weighted`: weighted Lemma 5 (`\label{lemma:psik}`).
* `Papers.«arxiv-2403.17247».bound_psi_k`: unweighted Lemma 5 (`\label{lemma:psik}`, eq. 20).
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal InnerProductSpace

namespace Papers.arxiv_2403_17247

/-! ### Helper Measurability and Weighted Term-by-Term Expectation Bounds for Lemma 5 -/

private lemma bound_psi_k_K21_weighted {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (gbar : E → E)
    (θStar : E) {L σ α : ℝ} {τMix : ℕ}
    (hg : IsLipschitzNoisyOperator g L σ)
    (hg_meas : Measurable (Function.uncurry g))
    (hlip_gbar : ∀ θ₁ θ₂ : E, ‖gbar θ₁ - gbar θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hroot_norm : ‖θStar‖ ≤ σ)
    (hL_ge1 : 1 ≤ L) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hτ : 1 ≤ τMix)
    (hα_small : 768 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 ≤ 1)
    (hα_past : 25 * α * L ^ 2 * (τMix : ℝ) ≤ 1 / 4)
    {o : Fin N → ℤ → Ω → 𝒪} {ℱ : Fin N → Filtration ℕ mΩ} {κ : Fin N → Kernel 𝒪 𝒪}
    [∀ i, IsMarkovKernel (κ i)]
    (hobs : IsDasaMarkovObservations P g gbar o ℱ κ α σ τMix)
    (τ : Fin N → ℕ → ℕ) (θ₀ : Ω → E)
    (hθ0_meas : StronglyMeasurable[jointFiltration ℱ 0] θ₀)
    (hinit_norm : ∀ ω, ‖θ₀ ω‖ ≤ σ)
    (k : ℕ)
    (w : Ω → ℝ) (hw_meas : Measurable[jointFiltration ℱ k] w)
    (hw_nonneg : ∀ ω, 0 ≤ w ω) (hw_le : ∀ ω, w ω ≤ 1)
    (i : Fin N) :
    let θ := fun ω ↦ dasaIterate hN g α (fun l j ↦ o l j ω) τ (θ₀ ω)
    let T1 : Ω → ℝ := fun ω ↦
      if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 ∧
        i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then
        ⟪θ ω k - θStar,
          gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) -
            gbar (θ ω ((k : ℤ) - (τ i k : ℤ)))⟫_ℝ else 0
    Integrable T1 P ∧
    ∫ ω, w ω * T1 ω ∂P ≤
      49 * α * (τMix : ℝ) * L ^ 2 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        54 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P) := by
  intro θ T1
  let τMax : ℕ := Finset.univ.sup (fun j : Fin N ↦ τ j k)
  have hτ_le : ∀ j : Fin N, τ j k ≤ τMax :=
    fun j ↦ Finset.le_sup (f := fun l : Fin N ↦ τ l k) (Finset.mem_univ j)
  have hL : 0 < L := by linarith
  have ho_meas := ho_jointFiltration_measurable hobs
  have hm_k : jointFiltration ℱ k ≤ mΩ := (jointFiltration ℱ).le k
  have hw_meas_mΩ : Measurable w := hw_meas.mono ((jointFiltration ℱ).le k) le_rfl
  have hw_aem : AEStronglyMeasurable w P := hw_meas_mΩ.aestronglyMeasurable
  have hw_bdd : ∀ᵐ ω ∂P, ‖w ω‖ ≤ 1 := Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (hw_nonneg ω)]; exact hw_le ω
  obtain ⟨hact_set, hmem_set⟩ :=
    activeSet_jointFiltration_measurableSet hN hg_meas α ho_meas τ θ₀ hθ0_meas k
  have hcont_gbar : Continuous gbar :=
    Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / L, div_pos hε hL, fun y hy ↦ by
      rw [dist_eq_norm] at hy ⊢
      exact lt_of_le_of_lt (hlip_gbar y x) ((lt_div_iff₀' hL).mp hy)⟩
  let τi : Ω → ℕ := fun ω ↦
    if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 ∧
      i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then τ i k else 0
  have hτi_meas : Measurable[jointFiltration ℱ k] τi :=
    Measurable.ite (hact_set.inter (hmem_set i)) measurable_const measurable_const
  have hτi_le : ∀ ω, τi ω ≤ τMax := fun ω ↦ by
    dsimp [τi]; split_ifs
    · exact hτ_le i
    · exact Nat.zero_le _
  have hτi_stale : ∀ ω, driftError (θ ω) k (τi ω) ≤ dasaThreshold α N := fun ω ↦ by
    dsimp [τi]; split_ifs with hc
    · have hst := staleness_le_threshold_of_mem_activeSet hN (θ ω) τ α k hc.1 hc.2
      simpa [stalenessVec_apply, driftError_def, norm_sub_rev] using hst
    · rw [driftError_def]; simp [dasaThreshold_nonneg (le_of_lt hα₀) N]
  have hgrpi := bounds_grouped_weighted P hN hg hg_meas hobs hroot_norm hL_ge1 hα₀ hα₁
    hα_small hα_past τ θ₀ hθ0_meas hinit_norm k τMax τi hτi_meas hτi_le hτi_stale
    w hw_meas hw_nonneg hw_le
  let θ' : ℤ → Ω → E := fun j ω ↦ Real.sqrt (w ω) • θ ω j + ((1 : ℝ) - Real.sqrt (w ω)) • θStar
  let Δ₁ : Ω → E := fun ω ↦
    if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 ∧
      i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then
      Real.sqrt (w ω) • (gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) -
        gbar (θ ω ((k : ℤ) - (τ i k : ℤ))))
    else 0
  have hθ'_sub_star : ∀ j ω, θ' j ω - θStar = Real.sqrt (w ω) • (θ ω j - θStar) := by
    intro j ω; dsimp [θ']
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hθ'_diff : ∀ t₁ t₂ ω, θ' t₁ ω - θ' t₂ ω = Real.sqrt (w ω) • (θ ω t₁ - θ ω t₂) := by
    intro t₁ t₂ ω; dsimp [θ']
    rw [smul_sub]
    abel
  have hT1_eq : (fun ω ↦ w ω * T1 ω) = fun ω ↦ ⟪θ' k ω - θStar, Δ₁ ω⟫_ℝ := by
    ext ω; dsimp [T1, Δ₁]
    rw [hθ'_sub_star]
    split_ifs
    · rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
        Real.mul_self_sqrt (hw_nonneg ω)]
    · simp
  have hlip_Δ₁ : ∀ ω, ‖Δ₁ ω‖ ≤ L * driftError (fun j ↦ θ' j ω) ((k : ℤ) - (τi ω : ℤ)) τMix := by
    intro ω
    dsimp [Δ₁, τi]
    rw [driftError_def, hθ'_diff, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    split_ifs with hc
    · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_sub_rev]
      have hl := hlip_gbar (θ ω ((k : ℤ) - (τ i k : ℤ))) (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
      nlinarith [Real.sqrt_nonneg (w ω)]
    · rw [norm_zero]
      exact mul_nonneg (le_of_lt hL) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hint_T1 : Integrable T1 P := by
    obtain ⟨C₀, _, hB₀⟩ :=
      dasaIterate_norm_sub_bound hN hg (le_of_lt hα₀) o τ θ₀ θStar hroot_norm hinit_norm k
    obtain ⟨C₁, _, hB₁⟩ :=
      dasaIterate_int_norm_le hN hg (le_of_lt hα₀) o τ θ₀ θStar hroot_norm hinit_norm
        ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))
    obtain ⟨C₂, _, hB₂⟩ :=
      dasaIterate_int_norm_le hN hg (le_of_lt hα₀) o τ θ₀ θStar hroot_norm hinit_norm
        ((k : ℤ) - (τ i k : ℤ))
    have hsub_m : AEStronglyMeasurable
        (fun ω ↦ gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) -
          gbar (θ ω ((k : ℤ) - (τ i k : ℤ)))) P :=
      ((hcont_gbar.comp_stronglyMeasurable
        ((dasaIterate_int_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas
          ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))).mono ((jointFiltration ℱ).le _))).sub
        (hcont_gbar.comp_stronglyMeasurable
        ((dasaIterate_int_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas
          ((k : ℤ) - (τ i k : ℤ))).mono ((jointFiltration ℱ).le _)))).aestronglyMeasurable
    have hcur_m : AEStronglyMeasurable (fun ω ↦ θ ω k - θStar) P :=
      (((dasaIterate_int_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas (k : ℤ)).sub
        (stronglyMeasurable_const (b := θStar))).mono hm_k).aestronglyMeasurable
    have hset : MeasurableSet[mΩ] {ω |
        dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 ∧
          i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k)} :=
      hm_k _ ((hact_set.inter (hmem_set i)))
    have hbase_int : Integrable (fun ω ↦
        ⟪θ ω k - θStar,
          gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) -
            gbar (θ ω ((k : ℤ) - (τ i k : ℤ)))⟫_ℝ) P := by
      refine (memLp_two_of_norm_le (hcur_m.inner hsub_m)
        (C := C₀ * (L * (C₁ + C₂))) fun ω ↦ ?_).integrable one_le_two
      have h1 : ‖gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) -
          gbar (θ ω ((k : ℤ) - (τ i k : ℤ)))‖ ≤ L * (C₁ + C₂) :=
        le_trans (hlip_gbar _ _)
          (mul_le_mul_of_nonneg_left
            (le_trans (norm_sub_le _ _) (add_le_add (hB₁ ω) (hB₂ ω))) (le_of_lt hL))
      exact le_trans (abs_real_inner_le_norm _ _)
        (mul_le_mul (hB₀ (k : ℤ) ω le_rfl) h1 (norm_nonneg _) (by positivity))
    have hind_eq : T1 = {ω |
        dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 ∧
          i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k)}.indicator
        (fun ω ↦ ⟪θ ω k - θStar,
          gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) -
            gbar (θ ω ((k : ℤ) - (τ i k : ℤ)))⟫_ℝ) := by
      ext ω; simp [T1, Set.indicator]
    rw [hind_eq]
    exact hbase_int.indicator hset
  have hint_curr : Integrable (fun ω ↦ iterError (θ ω) θStar k ^ 2) P := by
    simp_rw [iterError_def]
    exact integrable_dasaIterate_sub_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
      τ θ₀ θStar hθ0_meas hroot_norm hinit_norm (k : ℤ)
  have hint_sub_d : Integrable (fun ω ↦ driftError (θ ω) ((k : ℤ) - (τi ω : ℤ)) τMix ^ 2) P := by
    refine integrable_piecewise_nat hm_k hτi_meas hτi_le
      (fun d ω ↦ driftError (θ ω) ((k : ℤ) - (d : ℤ)) τMix ^ 2) fun d _ ↦ ?_
    simp_rw [driftError_def]
    exact integrable_dasaIterate_diff_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
      τ θ₀ θStar hθ0_meas hroot_norm hinit_norm
      ((k : ℤ) - (d : ℤ)) ((k : ℤ) - (d : ℤ) - (τMix : ℤ))
  have herr_eq : (fun ω ↦ iterError (fun j ↦ θ' j ω) θStar k ^ 2) =
      fun ω ↦ w ω * iterError (θ ω) θStar k ^ 2 := by
    ext ω; rw [iterError_def, iterError_def, hθ'_sub_star, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw_nonneg ω)]
  have hdrift_eq : (fun ω ↦ driftError (fun j ↦ θ' j ω) ((k : ℤ) - (τi ω : ℤ)) τMix ^ 2) =
      fun ω ↦ w ω * driftError (θ ω) ((k : ℤ) - (τi ω : ℤ)) τMix ^ 2 := by
    ext ω; rw [driftError_def, driftError_def, hθ'_diff, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw_nonneg ω)]
  refine ⟨hint_T1, ?_⟩
  have hint_wT1 : Integrable (fun ω ↦ ⟪θ' k ω - θStar, Δ₁ ω⟫_ℝ) P := by
    rw [← hT1_eq]
    exact hint_T1.bdd_mul hw_aem hw_bdd
  rw [hT1_eq]
  have hstep := bound_K21_K23_step P θ' θStar hL hα₀ hτ k τi Δ₁
    (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) (∫ ω, w ω ∂P)
    (by rw [herr_eq]) hlip_Δ₁ (by rw [hdrift_eq]; exact hgrpi.1)
    hint_wT1 (by rw [herr_eq]; exact hint_curr.bdd_mul hw_aem hw_bdd)
    (by rw [hdrift_eq]; exact hint_sub_d.bdd_mul hw_aem hw_bdd)
  exact hstep

private lemma bound_psi_k_K23_weighted {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (gbar : E → E)
    (θStar : E) {L σ α : ℝ} {τMix : ℕ}
    (hg : IsLipschitzNoisyOperator g L σ)
    (hg_meas : Measurable (Function.uncurry g))
    (hroot_norm : ‖θStar‖ ≤ σ)
    (hL_ge1 : 1 ≤ L) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hτ : 1 ≤ τMix)
    (hα_small : 768 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 ≤ 1)
    (hα_past : 25 * α * L ^ 2 * (τMix : ℝ) ≤ 1 / 4)
    {o : Fin N → ℤ → Ω → 𝒪} {ℱ : Fin N → Filtration ℕ mΩ} {κ : Fin N → Kernel 𝒪 𝒪}
    [∀ i, IsMarkovKernel (κ i)]
    (hobs : IsDasaMarkovObservations P g gbar o ℱ κ α σ τMix)
    (τ : Fin N → ℕ → ℕ) (θ₀ : Ω → E)
    (hθ0_meas : StronglyMeasurable[jointFiltration ℱ 0] θ₀)
    (hinit_norm : ∀ ω, ‖θ₀ ω‖ ≤ σ)
    (k : ℕ)
    (w : Ω → ℝ) (hw_meas : Measurable[jointFiltration ℱ k] w)
    (hw_nonneg : ∀ ω, 0 ≤ w ω) (hw_le : ∀ ω, w ω ≤ 1)
    (i : Fin N) :
    let θ := fun ω ↦ dasaIterate hN g α (fun l j ↦ o l j ω) τ (θ₀ ω)
    let T3 : Ω → ℝ := fun ω ↦
      if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 ∧
        i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then
        ⟪θ ω k - θStar,
          g (θ ω ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω) -
            g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω)⟫_ℝ
      else 0
    Integrable T3 P ∧
    ∫ ω, w ω * T3 ω ∂P ≤
      49 * α * (τMix : ℝ) * L ^ 2 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        54 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P) := by
  intro θ T3
  let τMax : ℕ := Finset.univ.sup (fun j : Fin N ↦ τ j k)
  have hτ_le : ∀ j : Fin N, τ j k ≤ τMax :=
    fun j ↦ Finset.le_sup (f := fun l : Fin N ↦ τ l k) (Finset.mem_univ j)
  have hL : 0 < L := by linarith
  have ho_meas := ho_jointFiltration_measurable hobs
  have hm_k : jointFiltration ℱ k ≤ mΩ := (jointFiltration ℱ).le k
  have hw_meas_mΩ : Measurable w := hw_meas.mono ((jointFiltration ℱ).le k) le_rfl
  have hw_aem : AEStronglyMeasurable w P := hw_meas_mΩ.aestronglyMeasurable
  have hw_bdd : ∀ᵐ ω ∂P, ‖w ω‖ ≤ 1 := Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (hw_nonneg ω)]; exact hw_le ω
  obtain ⟨hact_set, hmem_set⟩ :=
    activeSet_jointFiltration_measurableSet hN hg_meas α ho_meas τ θ₀ hθ0_meas k
  let τi : Ω → ℕ := fun ω ↦
    if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 ∧
      i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then τ i k else 0
  have hτi_meas : Measurable[jointFiltration ℱ k] τi :=
    Measurable.ite (hact_set.inter (hmem_set i)) measurable_const measurable_const
  have hτi_le : ∀ ω, τi ω ≤ τMax := fun ω ↦ by
    dsimp [τi]; split_ifs
    · exact hτ_le i
    · exact Nat.zero_le _
  have hτi_stale : ∀ ω, driftError (θ ω) k (τi ω) ≤ dasaThreshold α N := fun ω ↦ by
    dsimp [τi]; split_ifs with hc
    · have hst := staleness_le_threshold_of_mem_activeSet hN (θ ω) τ α k hc.1 hc.2
      simpa [stalenessVec_apply, driftError_def, norm_sub_rev] using hst
    · rw [driftError_def]; simp [dasaThreshold_nonneg (le_of_lt hα₀) N]
  have hgrpi := bounds_grouped_weighted P hN hg hg_meas hobs hroot_norm hL_ge1 hα₀ hα₁
    hα_small hα_past τ θ₀ hθ0_meas hinit_norm k τMax τi hτi_meas hτi_le hτi_stale
    w hw_meas hw_nonneg hw_le
  let θ' : ℤ → Ω → E := fun j ω ↦ Real.sqrt (w ω) • θ ω j + ((1 : ℝ) - Real.sqrt (w ω)) • θStar
  let Δ₃ : Ω → E := fun ω ↦
    if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 ∧
      i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then
      Real.sqrt (w ω) • (g (θ ω ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω) -
        g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω))
    else 0
  have hθ'_sub_star : ∀ j ω, θ' j ω - θStar = Real.sqrt (w ω) • (θ ω j - θStar) := by
    intro j ω; dsimp [θ']
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hθ'_diff : ∀ t₁ t₂ ω, θ' t₁ ω - θ' t₂ ω = Real.sqrt (w ω) • (θ ω t₁ - θ ω t₂) := by
    intro t₁ t₂ ω; dsimp [θ']
    rw [smul_sub]
    abel
  have hT3_eq : (fun ω ↦ w ω * T3 ω) = fun ω ↦ ⟪θ' k ω - θStar, Δ₃ ω⟫_ℝ := by
    ext ω; dsimp [T3, Δ₃]
    rw [hθ'_sub_star]
    split_ifs
    · rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
        Real.mul_self_sqrt (hw_nonneg ω)]
    · simp
  have hlip_Δ₃ : ∀ ω, ‖Δ₃ ω‖ ≤ L * driftError (fun j ↦ θ' j ω) ((k : ℤ) - (τi ω : ℤ)) τMix := by
    intro ω
    dsimp [Δ₃, τi]
    rw [driftError_def, hθ'_diff, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    split_ifs with hc
    · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hl := hg.lip (θ ω ((k : ℤ) - (τ i k : ℤ)))
        (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω)
      nlinarith [Real.sqrt_nonneg (w ω)]
    · rw [norm_zero]
      exact mul_nonneg (le_of_lt hL) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hint_T3 : Integrable T3 P := by
    obtain ⟨C₀, _, hB₀⟩ :=
      dasaIterate_norm_sub_bound hN hg (le_of_lt hα₀) o τ θ₀ θStar hroot_norm hinit_norm k
    obtain ⟨C₁, _, hB₁⟩ :=
      dasaIterate_int_norm_le hN hg (le_of_lt hα₀) o τ θ₀ θStar hroot_norm hinit_norm
        ((k : ℤ) - (τ i k : ℤ))
    obtain ⟨C₂, _, hB₂⟩ :=
      dasaIterate_int_norm_le hN hg (le_of_lt hα₀) o τ θ₀ θStar hroot_norm hinit_norm
        ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))
    have ho_m := Measurable.mono (ho_meas i ((k : ℤ) - (τ i k : ℤ)))
      ((jointFiltration ℱ).le _) le_rfl
    have h1_m := ((dasaIterate_int_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas
      ((k : ℤ) - (τ i k : ℤ))).mono ((jointFiltration ℱ).le _)).measurable
    have h2_m := ((dasaIterate_int_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas
      ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))).mono ((jointFiltration ℱ).le _)).measurable
    have hsub_m : AEStronglyMeasurable
        (fun ω ↦ g (θ ω ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω) -
          g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω)) P :=
      ((hg_meas.comp (h1_m.prodMk ho_m)).aestronglyMeasurable).sub
        ((hg_meas.comp (h2_m.prodMk ho_m)).aestronglyMeasurable)
    have hcur_m : AEStronglyMeasurable (fun ω ↦ θ ω k - θStar) P :=
      (((dasaIterate_int_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas (k : ℤ)).sub
        (stronglyMeasurable_const (b := θStar))).mono hm_k).aestronglyMeasurable
    have hset : MeasurableSet[mΩ] {ω |
        dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 ∧
          i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k)} :=
      hm_k _ ((hact_set.inter (hmem_set i)))
    have hbase_int : Integrable (fun ω ↦
        ⟪θ ω k - θStar,
          g (θ ω ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω) -
            g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω)⟫_ℝ) P := by
      refine (memLp_two_of_norm_le (hcur_m.inner hsub_m)
        (C := C₀ * (L * (C₁ + C₂))) fun ω ↦ ?_).integrable one_le_two
      have h1 : ‖g (θ ω ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω) -
          g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ≤
          L * (C₁ + C₂) :=
        le_trans (hg.lip _ _ _)
          (mul_le_mul_of_nonneg_left
            (le_trans (norm_sub_le _ _) (add_le_add (hB₁ ω) (hB₂ ω))) (le_of_lt hL))
      exact le_trans (abs_real_inner_le_norm _ _)
        (mul_le_mul (hB₀ (k : ℤ) ω le_rfl) h1 (norm_nonneg _) (by positivity))
    have hind_eq : T3 = {ω |
        dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 ∧
          i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k)}.indicator
        (fun ω ↦ ⟪θ ω k - θStar,
          g (θ ω ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω) -
            g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω)⟫_ℝ) := by
      ext ω; simp [T3, Set.indicator]
    rw [hind_eq]
    exact hbase_int.indicator hset
  have hint_curr : Integrable (fun ω ↦ iterError (θ ω) θStar k ^ 2) P := by
    simp_rw [iterError_def]
    exact integrable_dasaIterate_sub_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
      τ θ₀ θStar hθ0_meas hroot_norm hinit_norm (k : ℤ)
  have hint_sub_d : Integrable (fun ω ↦ driftError (θ ω) ((k : ℤ) - (τi ω : ℤ)) τMix ^ 2) P := by
    refine integrable_piecewise_nat hm_k hτi_meas hτi_le
      (fun d ω ↦ driftError (θ ω) ((k : ℤ) - (d : ℤ)) τMix ^ 2) fun d _ ↦ ?_
    simp_rw [driftError_def]
    exact integrable_dasaIterate_diff_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
      τ θ₀ θStar hθ0_meas hroot_norm hinit_norm
      ((k : ℤ) - (d : ℤ)) ((k : ℤ) - (d : ℤ) - (τMix : ℤ))
  have herr_eq : (fun ω ↦ iterError (fun j ↦ θ' j ω) θStar k ^ 2) =
      fun ω ↦ w ω * iterError (θ ω) θStar k ^ 2 := by
    ext ω; rw [iterError_def, iterError_def, hθ'_sub_star, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw_nonneg ω)]
  have hdrift_eq : (fun ω ↦ driftError (fun j ↦ θ' j ω) ((k : ℤ) - (τi ω : ℤ)) τMix ^ 2) =
      fun ω ↦ w ω * driftError (θ ω) ((k : ℤ) - (τi ω : ℤ)) τMix ^ 2 := by
    ext ω; rw [driftError_def, driftError_def, hθ'_diff, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw_nonneg ω)]
  refine ⟨hint_T3, ?_⟩
  have hint_wT3 : Integrable (fun ω ↦ ⟪θ' k ω - θStar, Δ₃ ω⟫_ℝ) P := by
    rw [← hT3_eq]
    exact hint_T3.bdd_mul hw_aem hw_bdd
  rw [hT3_eq]
  exact bound_K21_K23_step P θ' θStar hL hα₀ hτ k τi Δ₃
    (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) (∫ ω, w ω ∂P)
    (by rw [herr_eq]) hlip_Δ₃ (by rw [hdrift_eq]; exact hgrpi.1)
    hint_wT3 (by rw [herr_eq]; exact hint_curr.bdd_mul hw_aem hw_bdd)
    (by rw [hdrift_eq]; exact hint_sub_d.bdd_mul hw_aem hw_bdd)

/-! ### Main Theorems of Lemma 5 (`\label{lemma:psik}`, eq. 20) -/

/-- Weighted Lemma 5 (`\label{lemma:psik}`, eq. 20): for every step $k \in \mathbb{N}$ and any
measurable weight $w : \Omega \to [0, 1]$ satisfying `IsQuorumAdaptedAtMixWeighted`,
$\mathbb{E}[w \mathcal{X}_k \psi_k] \le 469 \alpha \tau_{\mathrm{mix}} L^2
\mathbb{E}[w \delta_k^2] + 575 \alpha \tau_{\mathrm{mix}} D_{\mathrm{gen}} \mathbb{E}[w]$. -/
theorem bound_psi_k_weighted {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (gbar : E → E)
    (θStar : E) {L σ α : ℝ} {τMix : ℕ}
    (hg : IsLipschitzNoisyOperator g L σ)
    (hg_meas : Measurable (Function.uncurry g))
    (hlip_gbar : ∀ θ₁ θ₂ : E, ‖gbar θ₁ - gbar θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hroot : gbar θStar = 0)
    (hroot_norm : ‖θStar‖ ≤ σ)
    (hL_ge1 : 1 ≤ L) (hσ_ge1 : 1 ≤ σ) (hα₀ : 0 < α) (hαN : α * (N : ℝ) ≤ 1) (hτ : 1 ≤ τMix)
    (hα_small : 768 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 ≤ 1)
    (hα_past : 25 * α * L ^ 2 * (τMix : ℝ) ≤ 1 / 4)
    {o : Fin N → ℤ → Ω → 𝒪} {ℱ : Fin N → Filtration ℕ mΩ} {κ : Fin N → Kernel 𝒪 𝒪}
    [∀ i, IsMarkovKernel (κ i)]
    (hobs : IsDasaMarkovObservations P g gbar o ℱ κ α σ τMix)
    (τ : Fin N → ℕ → ℕ) (θ₀ : Ω → E)
    (hθ0_meas : StronglyMeasurable[jointFiltration ℱ 0] θ₀)
    (hinit_norm : ∀ ω, ‖θ₀ ω‖ ≤ σ)
    (k : ℕ)
    (w : Ω → ℝ) (hw_meas : Measurable[jointFiltration ℱ k] w)
    (hw_nonneg : ∀ ω, 0 ≤ w ω) (hw_le : ∀ ω, w ω ≤ 1)
    (hquorum_meas : IsQuorumAdaptedAtMixWeighted hN g α τMix o ℱ τ θ₀ θStar k w) :
    ∫ ω, w ω * dasaActiveBiasInner hN g gbar α
      (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω))
      (fun i j ↦ o i j ω) τ θStar k ∂P ≤
      469 * α * (τMix : ℝ) * L ^ 2 *
        (∫ ω, w ω * iterError (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) θStar k ^ 2 ∂P) +
        575 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P) := by
  let θ := fun ω ↦ dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)
  let θ_anchor : Ω → E := fun ω ↦ θ ω (dasaMixAnchor (θ ω) τ τMix k)
  have hL : 0 < L := by linarith
  have hL_sq_ge1 : 1 ≤ L ^ 2 := one_le_pow₀ hL_ge1
  have hσ_sq_ge1 : 1 ≤ σ ^ 2 := one_le_pow₀ hσ_ge1
  have hτ_ge1 : (1 : ℝ) ≤ τMix := Nat.one_le_cast.mpr hτ
  have hD_nonneg : 0 ≤ dasaNoiseConstantGeneral L σ α N :=
    dasaNoiseConstantGeneral_nonneg L σ α N
  have hw_meas_mΩ : Measurable w := hw_meas.mono ((jointFiltration ℱ).le k) le_rfl
  have hw_aem : AEStronglyMeasurable w P := hw_meas_mΩ.aestronglyMeasurable
  have hw_int : Integrable w P :=
    Integrable.of_bound hw_aem 1 (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hw_nonneg ω)]; exact hw_le ω)
  have hw_bdd : ∀ᵐ ω ∂P, ‖w ω‖ ≤ 1 := Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (hw_nonneg ω)]; exact hw_le ω
  have hw_int_nn : 0 ≤ ∫ ω, w ω ∂P := integral_nonneg hw_nonneg
  have hα₁ : α ≤ 1 := by
    have : α * 1 ≤ α * (N : ℝ) := mul_le_mul_of_nonneg_left (Nat.one_le_cast.mpr hN) (le_of_lt hα₀)
    linarith
  have ho_meas := ho_jointFiltration_measurable hobs
  have hint_curr : Integrable (fun ω ↦ iterError (θ ω) θStar k ^ 2) P := by
    simp_rw [iterError_def]
    exact integrable_dasaIterate_sub_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
      τ θ₀ θStar hθ0_meas hroot_norm hinit_norm (k : ℤ)
  let T1 : Fin N → Ω → ℝ := fun i ω ↦
    if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 ∧
      i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then
      ⟪θ ω k - θStar,
        gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) -
          gbar (θ ω ((k : ℤ) - (τ i k : ℤ)))⟫_ℝ else 0
  let T2 : Fin N → Ω → ℝ := fun i ω ↦
    if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 ∧
      i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then
      -⟪θ_anchor ω - θStar,
        dasaDeltaG g gbar (θ ω) (fun l j ↦ o l j ω) τ τMix k i⟫_ℝ else 0
  let T3 : Fin N → Ω → ℝ := fun i ω ↦
    if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 ∧
      i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then
      ⟪θ ω k - θStar,
        g (θ ω ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω) -
          g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω)⟫_ℝ
    else 0
  let Kbar2Act : Ω → ℝ := fun ω ↦
    if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 then
      -⟪θ ω k - θ_anchor ω, ((dasaQuota N : ℝ)⁻¹) •
        ∑ i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k),
          dasaDeltaG g gbar (θ ω) (fun l j ↦ o l j ω) τ τMix k i⟫_ℝ else 0
  have hK21_all := fun i ↦ bound_psi_k_K21_weighted P hN g gbar θStar hg hg_meas hlip_gbar
    hroot_norm
    hL_ge1 hα₀ hα₁ hτ hα_small hα_past hobs τ θ₀ hθ0_meas hinit_norm k w hw_meas hw_nonneg hw_le i
  have hK23_all := fun i ↦ bound_psi_k_K23_weighted P hN g gbar θStar hg hg_meas hroot_norm
    hL_ge1 hα₀ hα₁ hτ hα_small hα_past hobs τ θ₀ hθ0_meas hinit_norm k w hw_meas hw_nonneg hw_le i
  have hKbar1_all := fun i ↦ bound_psi_k_Kbar1_weighted P hN g gbar θStar hg hg_meas hlip_gbar
    hroot_norm hL_ge1 hσ_ge1 hα₀ hα₁ hτ hα_small hα_past hobs τ θ₀ hθ0_meas hinit_norm k
    w hw_meas hw_nonneg hw_le hquorum_meas i
  have hKbar2 := bound_psi_k_Kbar2_weighted P hN g gbar θStar hg hg_meas hlip_gbar hroot hroot_norm
    hL_ge1 hσ_ge1 hα₀ hαN hτ hα_small hα_past hobs τ θ₀ hθ0_meas hinit_norm k
    w hw_meas hw_nonneg hw_le
  have hK1_const : L ^ 2 * α ^ 2 / 4 + L ^ 2 * α / (2 * (N : ℝ)) ≤
      α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N := by
    have h1 : L ^ 2 * α ^ 2 / 4 + L ^ 2 * α / (2 * (N : ℝ)) ≤
        α * dasaNoiseConstantGeneral L σ α N := by
      rw [dasaNoiseConstantGeneral_def]
      have ha : L ^ 2 * α ^ 2 / 4 ≤ α * (L ^ 2 * σ ^ 2) := by
        have hstep : α ≤ 4 * σ ^ 2 := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left hstep (show 0 ≤ L ^ 2 * α by positivity)
        linarith
      have hb : L ^ 2 * α / (2 * (N : ℝ)) ≤ α * (L ^ 2 * σ ^ 2) := by
        rw [div_le_iff₀ (by positivity)]
        have h1N : (1 : ℝ) ≤ 2 * (N : ℝ) := by
          have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
          linarith
        have hstep : 1 ≤ 2 * (N : ℝ) * σ ^ 2 := by nlinarith
        have hmul := mul_le_mul_of_nonneg_right hstep (show 0 ≤ L ^ 2 * α by positivity)
        linarith
      have hc : 0 ≤ 12 * L ^ 2 * dasaThreshold α N ^ 2 := by positivity
      calc
        L ^ 2 * α ^ 2 / 4 + L ^ 2 * α / (2 * (N : ℝ))
            ≤ α * (L ^ 2 * σ ^ 2) + α * (L ^ 2 * σ ^ 2) := add_le_add ha hb
        _ = α * (2 * L ^ 2 * σ ^ 2) := by ring
        _ ≤ α * (48 * L ^ 2 * σ ^ 2 + 12 * L ^ 2 * dasaThreshold α N ^ 2) := by
              have : 0 ≤ L ^ 2 * σ ^ 2 := by positivity
              nlinarith
    calc
      L ^ 2 * α ^ 2 / 4 + L ^ 2 * α / (2 * (N : ℝ))
          ≤ 1 * (α * dasaNoiseConstantGeneral L σ α N) := by linarith
      _ ≤ (τMix : ℝ) * (α * dasaNoiseConstantGeneral L σ α N) :=
        mul_le_mul_of_nonneg_right hτ_ge1 (by positivity)
      _ = α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N := by ring
  have hpsi_pt : ∀ ω,
      w ω * dasaActiveBiasInner hN g gbar α (θ ω) (fun i j ↦ o i j ω) τ θStar k ≤
        α * (τMix : ℝ) * L ^ 2 * (w ω * iterError (θ ω) θStar k ^ 2) +
          (L ^ 2 * α ^ 2 / 4 + L ^ 2 * α / (2 * (N : ℝ))) * w ω +
          ((dasaQuota N : ℝ)⁻¹) * ∑ i : Fin N, w ω * (T1 i ω + T2 i ω + T3 i ω) +
          w ω * Kbar2Act ω := by
    intro ω
    by_cases hact : dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1
    · rw [dasaActiveBiasInner_def, ite_eq_left hact, dasaBiasInner_def]
      set I := dasaActiveSet N (stalenessVec (θ ω) τ k)
      have hlip_neg : ∀ θ₁ θ₂ : E, ‖-gbar θ₁ - (-gbar θ₂)‖ ≤ L * ‖θ₁ - θ₂‖ := by
        intro θ₁ θ₂
        have heq : -gbar θ₁ - (-gbar θ₂) = -(gbar θ₁ - gbar θ₂) := by abel
        rw [heq, norm_neg]
        exact hlip_gbar θ₁ θ₂
      have hK1 := bound_K1_of_active hN (fun x ↦ -gbar x) (by positivity) hα₀ hlip_neg
        (θ ω) τ θStar k hact
      have hK1_id : -gbar (θ ω k) - dasaAvgActiveDrift (fun x ↦ -gbar x) (θ ω) τ k =
          dasaAvgActiveDrift gbar (θ ω) τ k - gbar (θ ω k) := by
        rw [dasaAvgActiveDrift_def, dasaAvgActiveDrift_def]
        simp only [Finset.sum_neg_distrib, smul_neg]
        abel
      rw [hK1_id] at hK1
      have hK1_tau : ⟪dasaAvgActiveDrift gbar (θ ω) τ k - gbar (θ ω k),
          θ ω k - θStar⟫_ℝ ≤
          α * (τMix : ℝ) * L ^ 2 * iterError (θ ω) θStar k ^ 2 +
            (L ^ 2 * α ^ 2 / 4 + L ^ 2 * α / (2 * (N : ℝ))) := by
        have hτL : 1 ≤ (τMix : ℝ) * L ^ 2 := one_le_mul_of_one_le_of_one_le hτ_ge1 hL_sq_ge1
        have h1 : α * iterError (θ ω) θStar k ^ 2 ≤
            α * (τMix : ℝ) * L ^ 2 * iterError (θ ω) θStar k ^ 2 := by
          calc
            α * iterError (θ ω) θStar k ^ 2
                = (α * iterError (θ ω) θStar k ^ 2) * 1 := by ring
            _ ≤ (α * iterError (θ ω) θStar k ^ 2) * ((τMix : ℝ) * L ^ 2) :=
                mul_le_mul_of_nonneg_left hτL (by positivity)
            _ = α * (τMix : ℝ) * L ^ 2 * iterError (θ ω) θStar k ^ 2 := by ring
        linarith
      have hdir := dasaDirection_of_indicator_eq_one hN g α (θ ω) (fun i j ↦ o i j ω) τ k hact
      have hvec_split :
          dasaDirection hN g α (θ ω) (fun i j ↦ o i j ω) τ k - gbar (θ ω k) =
          (dasaAvgActiveDrift gbar (θ ω) τ k - gbar (θ ω k)) +
            (((dasaQuota N : ℝ)⁻¹) • ∑ i ∈ I,
              (gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) -
                gbar (θ ω ((k : ℤ) - (τ i k : ℤ))))) +
            (-(((dasaQuota N : ℝ)⁻¹) • ∑ i ∈ I,
              dasaDeltaG g gbar (θ ω) (fun i j ↦ o i j ω) τ τMix k i)) +
            (((dasaQuota N : ℝ)⁻¹) • ∑ i ∈ I,
              (g (θ ω ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω) -
                g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω))) := by
        rw [hdir, dasaAvgActiveDrift_def]
        have hsum_all :
            (∑ i ∈ I, gbar (θ ω ((k : ℤ) - (τ i k : ℤ)))) +
              (∑ i ∈ I, (gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) -
                gbar (θ ω ((k : ℤ) - (τ i k : ℤ))))) +
              (-(∑ i ∈ I, dasaDeltaG g gbar (θ ω) (fun i j ↦ o i j ω) τ τMix k i)) +
              (∑ i ∈ I, (g (θ ω ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω) -
                g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω))) =
            ∑ i ∈ I, g (θ ω ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω) := by
          rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [dasaDeltaG_def]
          abel
        calc
          ((dasaQuota N : ℝ)⁻¹) • ∑ i ∈ I, g (θ ω ((k : ℤ) - (τ i k : ℤ)))
              (o i ((k : ℤ) - (τ i k : ℤ)) ω) - gbar (θ ω k)
              = ((dasaQuota N : ℝ)⁻¹) •
                  ((∑ i ∈ I, gbar (θ ω ((k : ℤ) - (τ i k : ℤ)))) +
                    (∑ i ∈ I, (gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) -
                      gbar (θ ω ((k : ℤ) - (τ i k : ℤ))))) +
                    (-(∑ i ∈ I, dasaDeltaG g gbar (θ ω) (fun i j ↦ o i j ω) τ τMix k i)) +
                    (∑ i ∈ I, (g (θ ω ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω) -
                      g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
                        (o i ((k : ℤ) - (τ i k : ℤ)) ω)))) - gbar (θ ω k) := by
                  rw [hsum_all]
          _ = _ := by
                  simp only [smul_add, smul_neg]
                  abel
      have hinner_split :
          ⟪dasaDirection hN g α (θ ω) (fun i j ↦ o i j ω) τ k - gbar (θ ω k),
            θ ω k - θStar⟫_ℝ =
          ⟪dasaAvgActiveDrift gbar (θ ω) τ k - gbar (θ ω k), θ ω k - θStar⟫_ℝ +
            ((dasaQuota N : ℝ)⁻¹) * ∑ i : Fin N, (T1 i ω + T2 i ω + T3 i ω) + Kbar2Act ω := by
        rw [hvec_split, inner_add_left, inner_add_left, inner_add_left]
        have hI_eq_univ : ∀ f : Fin N → ℝ,
            ∑ i ∈ I, f i =
              ∑ i : Fin N,
                if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 ∧
                  i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then f i else 0 := by
          intro f
          rw [← Finset.sum_filter]
          congr 1
          ext i
          simp [I, hact]
        have ht1 : ⟪((dasaQuota N : ℝ)⁻¹) • ∑ i ∈ I,
              (gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) -
                gbar (θ ω ((k : ℤ) - (τ i k : ℤ)))),
              θ ω k - θStar⟫_ℝ = ((dasaQuota N : ℝ)⁻¹) * ∑ i : Fin N, T1 i ω := by
          rw [real_inner_smul_left, sum_inner, hI_eq_univ]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp [T1]
          split_ifs
          · exact real_inner_comm _ _
          · rfl
        have ht2 : ⟪-(((dasaQuota N : ℝ)⁻¹) • ∑ i ∈ I,
              dasaDeltaG g gbar (θ ω) (fun i j ↦ o i j ω) τ τMix k i),
              θ ω k - θStar⟫_ℝ =
            ((dasaQuota N : ℝ)⁻¹) * ∑ i : Fin N, T2 i ω + Kbar2Act ω := by
          have hanc_split : θ ω k - θStar =
              (θ_anchor ω - θStar) + (θ ω k - θ_anchor ω) := by abel
          rw [inner_neg_left, real_inner_smul_left, sum_inner]
          have hsum_split : ∑ i ∈ I,
              ⟪dasaDeltaG g gbar (θ ω) (fun i j ↦ o i j ω) τ τMix k i, θ ω k - θStar⟫_ℝ =
              (∑ i ∈ I, ⟪dasaDeltaG g gbar (θ ω) (fun i j ↦ o i j ω) τ τMix k i,
                θ_anchor ω - θStar⟫_ℝ) +
              (∑ i ∈ I, ⟪dasaDeltaG g gbar (θ ω) (fun i j ↦ o i j ω) τ τMix k i,
                θ ω k - θ_anchor ω⟫_ℝ) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← inner_add_right, ← hanc_split]
          rw [hsum_split, mul_add]
          have h1' : -(((dasaQuota N : ℝ)⁻¹) * ∑ i ∈ I,
              ⟪dasaDeltaG g gbar (θ ω) (fun i j ↦ o i j ω) τ τMix k i,
                θ_anchor ω - θStar⟫_ℝ) = ((dasaQuota N : ℝ)⁻¹) * ∑ i : Fin N, T2 i ω := by
            rw [← mul_neg, ← Finset.sum_neg_distrib, hI_eq_univ]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp [T2]
            split_ifs
            · congr 1
              exact real_inner_comm _ _
            · rfl
          have h2' : -(((dasaQuota N : ℝ)⁻¹) * ∑ i ∈ I,
              ⟪dasaDeltaG g gbar (θ ω) (fun i j ↦ o i j ω) τ τMix k i,
                θ ω k - θ_anchor ω⟫_ℝ) = Kbar2Act ω := by
            dsimp [Kbar2Act]
            rw [ite_eq_left hact, real_inner_comm, real_inner_smul_left, sum_inner]
          linarith
        have ht3 : ⟪((dasaQuota N : ℝ)⁻¹) • ∑ i ∈ I,
              (g (θ ω ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω) -
                g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω)),
              θ ω k - θStar⟫_ℝ = ((dasaQuota N : ℝ)⁻¹) * ∑ i : Fin N, T3 i ω := by
          rw [real_inner_smul_left, sum_inner, hI_eq_univ]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp [T3]
          split_ifs
          · exact real_inner_comm _ _
          · rfl
        have hsum123 : ∑ i : Fin N, (T1 i ω + T2 i ω + T3 i ω) =
            (∑ i : Fin N, T1 i ω) + (∑ i : Fin N, T2 i ω) + (∑ i : Fin N, T3 i ω) := by
          simp only [Finset.sum_add_distrib]
        rw [ht1, ht2, ht3, hsum123]
        ring
      have hstep_pt : ⟪dasaDirection hN g α (θ ω) (fun i j ↦ o i j ω) τ k - gbar (θ ω k),
          θ ω k - θStar⟫_ℝ ≤
          α * (τMix : ℝ) * L ^ 2 * iterError (θ ω) θStar k ^ 2 +
            (L ^ 2 * α ^ 2 / 4 + L ^ 2 * α / (2 * (N : ℝ))) +
            ((dasaQuota N : ℝ)⁻¹) * ∑ i : Fin N, (T1 i ω + T2 i ω + T3 i ω) + Kbar2Act ω := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hstep_pt (hw_nonneg ω)
      have heq_rhs : w ω * (α * (τMix : ℝ) * L ^ 2 * iterError (θ ω) θStar k ^ 2 +
          (L ^ 2 * α ^ 2 / 4 + L ^ 2 * α / (2 * (N : ℝ))) +
          ((dasaQuota N : ℝ)⁻¹) * ∑ i : Fin N, (T1 i ω + T2 i ω + T3 i ω) + Kbar2Act ω) =
          α * (τMix : ℝ) * L ^ 2 * (w ω * iterError (θ ω) θStar k ^ 2) +
            (L ^ 2 * α ^ 2 / 4 + L ^ 2 * α / (2 * (N : ℝ))) * w ω +
            ((dasaQuota N : ℝ)⁻¹) * ∑ i : Fin N, w ω * (T1 i ω + T2 i ω + T3 i ω) +
            w ω * Kbar2Act ω := by
        simp_rw [mul_add, Finset.mul_sum]
        exact congrArg₂ (· + ·)
          (congrArg₂ (· + ·) (congrArg₂ (· + ·) (by ring) (by ring))
            (Finset.sum_congr rfl fun i _ ↦ by ring))
          rfl
      linarith
    · rw [dasaActiveBiasInner_def, ite_eq_right hact, mul_zero]
      have hzero_T : ∀ i : Fin N, w ω * (T1 i ω + T2 i ω + T3 i ω) = 0 := by
        intro i; dsimp [T1, T2, T3]; simp [hact]
      simp_rw [hzero_T]
      have hzero_K : w ω * Kbar2Act ω = 0 := by
        dsimp [Kbar2Act]; rw [ite_eq_right hact, mul_zero]
      rw [hzero_K]
      simp only [Finset.sum_const_zero, mul_zero, add_zero]
      have h1 : 0 ≤ α * (τMix : ℝ) * L ^ 2 * (w ω * iterError (θ ω) θStar k ^ 2) :=
        mul_nonneg (by positivity) (mul_nonneg (hw_nonneg ω) (sq_nonneg _))
      have h2 : 0 ≤ (L ^ 2 * α ^ 2 / 4 + L ^ 2 * α / (2 * (N : ℝ))) * w ω :=
        mul_nonneg (by positivity) (hw_nonneg ω)
      linarith
  have heq_T2 : ∀ i : Fin N, (fun ω ↦ w ω * T2 i ω) =
      fun ω ↦ if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 ∧
        i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then
        w ω * -⟪θ_anchor ω - θStar,
          dasaDeltaG g gbar (θ ω) (fun l j ↦ o l j ω) τ τMix k i⟫_ℝ else 0 := by
    intro i; ext ω; dsimp [T2]; split_ifs <;> ring
  have h123_int : ∀ i : Fin N, Integrable (fun ω ↦ w ω * (T1 i ω + T2 i ω + T3 i ω)) P := by
    intro i
    have hwT1 : Integrable (fun ω ↦ w ω * T1 i ω) P := (hK21_all i).1.bdd_mul hw_aem hw_bdd
    have hwT2 : Integrable (fun ω ↦ w ω * T2 i ω) P := by rw [heq_T2 i]; exact (hKbar1_all i).1
    have hwT3 : Integrable (fun ω ↦ w ω * T3 i ω) P := (hK23_all i).1.bdd_mul hw_aem hw_bdd
    have hsplit_i : (fun ω ↦ w ω * (T1 i ω + T2 i ω + T3 i ω)) =
        (fun ω ↦ w ω * T1 i ω + w ω * T2 i ω + w ω * T3 i ω) := by ext ω; ring
    rw [hsplit_i]
    exact (hwT1.add hwT2).add hwT3
  have hsum_int : ∀ s : Finset (Fin N),
      Integrable (fun ω ↦ ∑ i ∈ s, w ω * (T1 i ω + T2 i ω + T3 i ω)) P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (h123_int a).add ih
  have hsum_eq : ∀ s : Finset (Fin N),
      ∫ ω, ∑ i ∈ s, w ω * (T1 i ω + T2 i ω + T3 i ω) ∂P =
        ∑ i ∈ s, ∫ ω, w ω * (T1 i ω + T2 i ω + T3 i ω) ∂P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (h123_int a) (hsum_int s), ih]
  have hsum_bound :
      ((dasaQuota N : ℝ)⁻¹) * (∫ ω, ∑ i : Fin N, w ω * (T1 i ω + T2 i ω + T3 i ω) ∂P) ≤
        212 * α * (τMix : ℝ) * L ^ 2 *
          (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
          224 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P) := by
    rw [hsum_eq]
    have herr_nonneg : 0 ≤ ∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P :=
      integral_nonneg fun ω ↦ mul_nonneg (hw_nonneg ω) (sq_nonneg _)
    have h_each : ∀ i : Fin N, ∫ ω, w ω * (T1 i ω + T2 i ω + T3 i ω) ∂P ≤
        106 * α * (τMix : ℝ) * L ^ 2 *
          (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
          112 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P) := by
      intro i
      have hwT1 : Integrable (fun ω ↦ w ω * T1 i ω) P := (hK21_all i).1.bdd_mul hw_aem hw_bdd
      have hwT2 : Integrable (fun ω ↦ w ω * T2 i ω) P := by rw [heq_T2 i]; exact (hKbar1_all i).1
      have hwT3 : Integrable (fun ω ↦ w ω * T3 i ω) P := (hK23_all i).1.bdd_mul hw_aem hw_bdd
      have hwT12 : Integrable (fun ω ↦ w ω * T1 i ω + w ω * T2 i ω) P := hwT1.add hwT2
      have hsplit_i : (fun ω ↦ w ω * (T1 i ω + T2 i ω + T3 i ω)) =
          (fun ω ↦ w ω * T1 i ω + w ω * T2 i ω + w ω * T3 i ω) := by
        ext ω; ring
      rw [hsplit_i, integral_add hwT12 hwT3, integral_add hwT1 hwT2]
      have h1 := (hK21_all i).2
      have h2 : ∫ ω, w ω * T2 i ω ∂P ≤
          8 * α * L ^ 2 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
            4 * α * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P) := by
        rw [heq_T2 i]; exact (hKbar1_all i).2
      have h3 := (hK23_all i).2
      have h2a : 8 * α * L ^ 2 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) ≤
          8 * α * (τMix : ℝ) * L ^ 2 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) := by
        calc
          8 * α * L ^ 2 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P)
              = (8 * α * L ^ 2 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P)) * 1 := by ring
          _ ≤ (8 * α * L ^ 2 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P)) *
                (τMix : ℝ) := mul_le_mul_of_nonneg_left hτ_ge1 (by positivity)
          _ = 8 * α * (τMix : ℝ) * L ^ 2 *
                (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) := by ring
      have h2b : 4 * α * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P) ≤
          4 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P) := by
        calc
          4 * α * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P)
              = (4 * α * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P)) * 1 := by ring
          _ ≤ (4 * α * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P)) * (τMix : ℝ) :=
              mul_le_mul_of_nonneg_left hτ_ge1 (by positivity)
          _ = 4 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P) := by ring
      linarith
    have hN_div_M : (N : ℝ) * ((dasaQuota N : ℝ)⁻¹) ≤ 2 := by
      have h2M : (N : ℝ) ≤ 2 * (dasaQuota N : ℝ) := by exact_mod_cast two_mul_dasaQuota_ge N
      have hM_ne : (dasaQuota N : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := dasaQuota_pos hN; omega)
      calc
        (N : ℝ) * ((dasaQuota N : ℝ)⁻¹) ≤ (2 * (dasaQuota N : ℝ)) * ((dasaQuota N : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right h2M (by positivity)
        _ = 2 := by field_simp
    calc
      ((dasaQuota N : ℝ)⁻¹) * ∑ i : Fin N, ∫ ω, w ω * (T1 i ω + T2 i ω + T3 i ω) ∂P
          ≤ ((dasaQuota N : ℝ)⁻¹) * ∑ _i : Fin N,
              (106 * α * (τMix : ℝ) * L ^ 2 *
                (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
                112 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ h_each i) (by positivity)
      _ = ((N : ℝ) * ((dasaQuota N : ℝ)⁻¹)) *
            (106 * α * (τMix : ℝ) * L ^ 2 *
              (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
              112 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
      _ ≤ 2 * (106 * α * (τMix : ℝ) * L ^ 2 *
            (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
            112 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P)) := by
            have hnonneg : 0 ≤ 106 * α * (τMix : ℝ) * L ^ 2 *
                (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
                112 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P) := by
              positivity
            exact mul_le_mul_of_nonneg_right hN_div_M hnonneg
      _ = 212 * α * (τMix : ℝ) * L ^ 2 *
            (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
            224 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P) := by ring
  have hint_psi : Integrable (fun ω ↦
      dasaActiveBiasInner hN g gbar α (θ ω) (fun i j ↦ o i j ω) τ θStar k) P :=
    integrable_dasaActiveBiasInner P hN hg hg_meas hlip_gbar hroot hroot_norm hα₀ o ℱ ho_meas
      τ θ₀ hθ0_meas hinit_norm k
  have hrhs_int : Integrable (fun ω ↦
      α * (τMix : ℝ) * L ^ 2 * (w ω * iterError (θ ω) θStar k ^ 2) +
        (L ^ 2 * α ^ 2 / 4 + L ^ 2 * α / (2 * (N : ℝ))) * w ω +
        ((dasaQuota N : ℝ)⁻¹) * ∑ i : Fin N, w ω * (T1 i ω + T2 i ω + T3 i ω) +
        w ω * Kbar2Act ω) P :=
    ((((hint_curr.bdd_mul hw_aem hw_bdd).const_mul _).add (hw_int.const_mul _)).add
      ((hsum_int Finset.univ).const_mul _)).add (hKbar2.1.bdd_mul hw_aem hw_bdd)
  have hK1_w := mul_le_mul_of_nonneg_right hK1_const hw_int_nn
  calc
    ∫ ω, w ω * dasaActiveBiasInner hN g gbar α (θ ω) (fun i j ↦ o i j ω) τ θStar k ∂P
        ≤ ∫ ω, (α * (τMix : ℝ) * L ^ 2 * (w ω * iterError (θ ω) θStar k ^ 2) +
            (L ^ 2 * α ^ 2 / 4 + L ^ 2 * α / (2 * (N : ℝ))) * w ω +
            ((dasaQuota N : ℝ)⁻¹) * ∑ i : Fin N, w ω * (T1 i ω + T2 i ω + T3 i ω) +
            w ω * Kbar2Act ω) ∂P :=
          integral_mono (hint_psi.bdd_mul hw_aem hw_bdd) hrhs_int hpsi_pt
    _ = α * (τMix : ℝ) * L ^ 2 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
          (L ^ 2 * α ^ 2 / 4 + L ^ 2 * α / (2 * (N : ℝ))) * (∫ ω, w ω ∂P) +
          ((dasaQuota N : ℝ)⁻¹) * (∫ ω, ∑ i : Fin N, w ω * (T1 i ω + T2 i ω + T3 i ω) ∂P) +
          (∫ ω, w ω * Kbar2Act ω ∂P) := by
          have h12 : Integrable (fun ω ↦
              α * (τMix : ℝ) * L ^ 2 * (w ω * iterError (θ ω) θStar k ^ 2) +
                (L ^ 2 * α ^ 2 / 4 + L ^ 2 * α / (2 * (N : ℝ))) * w ω) P :=
            ((hint_curr.bdd_mul hw_aem hw_bdd).const_mul _).add (hw_int.const_mul _)
          have h123 : Integrable (fun ω ↦
              α * (τMix : ℝ) * L ^ 2 * (w ω * iterError (θ ω) θStar k ^ 2) +
                (L ^ 2 * α ^ 2 / 4 + L ^ 2 * α / (2 * (N : ℝ))) * w ω +
                ((dasaQuota N : ℝ)⁻¹) * ∑ i : Fin N, w ω * (T1 i ω + T2 i ω + T3 i ω)) P :=
            h12.add ((hsum_int Finset.univ).const_mul _)
          rw [integral_add h123 (hKbar2.1.bdd_mul hw_aem hw_bdd),
            integral_add h12 ((hsum_int Finset.univ).const_mul _),
            integral_add ((hint_curr.bdd_mul hw_aem hw_bdd).const_mul _) (hw_int.const_mul _),
            integral_const_mul, integral_const_mul, integral_const_mul]
    _ ≤ 469 * α * (τMix : ℝ) * L ^ 2 *
          (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
          575 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P) := by
          have hKb2 := hKbar2.2
          linarith

/-- Lemma 5 (`\label{lemma:psik}`, eq. 20): expected update-gated stochastic-Markov bias
inner-product bound $\mathbb{E}[\mathcal{X}_k \psi_k] \le 469 \alpha \tau_{\mathrm{mix}} L^2
\mathbb{E}[\delta_k^2] + 575 \alpha \tau_{\mathrm{mix}} D_{\mathrm{gen}}$, holding for every
step $k \in \mathbb{N}$ without assuming $k \ge 2\tau_{\mathrm{mix}} + \tau_{\max}$. -/
theorem bound_psi_k {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (gbar : E → E)
    (θStar : E) {L σ α : ℝ} {τMix : ℕ}
    (hg : IsLipschitzNoisyOperator g L σ)
    (hg_meas : Measurable (Function.uncurry g))
    (hlip_gbar : ∀ θ₁ θ₂ : E, ‖gbar θ₁ - gbar θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hroot : gbar θStar = 0)
    (hroot_norm : ‖θStar‖ ≤ σ)
    (hL_ge1 : 1 ≤ L) (hσ_ge1 : 1 ≤ σ) (hα₀ : 0 < α) (hαN : α * (N : ℝ) ≤ 1) (hτ : 1 ≤ τMix)
    (hα_small : 768 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 ≤ 1)
    (hα_past : 25 * α * L ^ 2 * (τMix : ℝ) ≤ 1 / 4)
    {o : Fin N → ℤ → Ω → 𝒪} {ℱ : Fin N → Filtration ℕ mΩ} {κ : Fin N → Kernel 𝒪 𝒪}
    [∀ i, IsMarkovKernel (κ i)]
    (hobs : IsDasaMarkovObservations P g gbar o ℱ κ α σ τMix)
    (τ : Fin N → ℕ → ℕ) (θ₀ : Ω → E)
    (hθ0_meas : StronglyMeasurable[jointFiltration ℱ 0] θ₀)
    (hinit_norm : ∀ ω, ‖θ₀ ω‖ ≤ σ)
    (k : ℕ)
    (hquorum_meas : IsQuorumAdaptedAtMix hN g α τMix o ℱ τ θ₀ θStar k) :
    ∫ ω, dasaActiveBiasInner hN g gbar α
      (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω))
      (fun i j ↦ o i j ω) τ θStar k ∂P ≤
      469 * α * (τMix : ℝ) * L ^ 2 *
        (∫ ω, iterError (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) θStar k ^ 2 ∂P) +
        575 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N := by
  have hw := bound_psi_k_weighted P hN g gbar θStar hg hg_meas hlip_gbar hroot hroot_norm
    hL_ge1 hσ_ge1 hα₀ hαN hτ hα_small hα_past hobs τ θ₀ hθ0_meas hinit_norm k
    (fun _ ↦ 1) measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
    (fun j ↦ by have hj := hquorum_meas j; simpa only [one_smul] using hj)
  simpa only [one_mul, integral_const, probReal_univ, one_smul, mul_one] using hw

end Papers.arxiv_2403_17247
