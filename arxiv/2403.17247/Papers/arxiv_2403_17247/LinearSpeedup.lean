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

public import Papers.arxiv_2403_17247.Defs
public import Papers.arxiv_2403_17247.UpdateCount
public import Papers.arxiv_2403_17247.MarkovProperties
public import Papers.arxiv_2403_17247.MomentBounds
public import Papers.arxiv_2403_17247.BiasBoundSteps
public import Papers.arxiv_2403_17247.BiasBoundKbar
public import Papers.arxiv_2403_17247.Convergence
public import Papers.arxiv_2403_17247.FixedQuorumDrift
public import Papers.arxiv_2403_17247.FixedQuorumBias

/-!
# Theorem 1 (`\label{th:main}`) and $N$-Fold Linear Speedup (`eq. 359`)

Combines the fixed-quorum bias bound (`bound_psi_k_fixed_quorum_weighted`) and update-direction
second-moment bound (`bound_vk_sq`) to establish the $1/N$-deflated one-step contraction
(`one_step_expected_contraction_fixed_quorum_weighted`), finite-time mean-square convergence
(`dasa_convergence`, Theorem 1 `\label{th:main}`), and $N$-fold linear convergence speedup
(`dasa_linear_speedup`, `mainv2.tex` eq. 359) when the active quorum $\mathcal{I}_k = S_k$ is
almost surely deterministic at each step $k < T$, without any maximum-delay $\tau_{\max}$ or
deterministic-schedule assumptions.

## Main declarations

* `Papers.«arxiv-2403.17247».one_step_expected_contraction_fixed_quorum_weighted`: weighted
  one-step mean-square contraction (`\label{eq:outOneStep}`) with `dasaNoiseConstant L σ α N`.
* `Papers.«arxiv-2403.17247».dasa_convergence`: Theorem 1 (`\label{th:main}`), finite-time
  mean-square convergence with $1/N$-deflated noise ball and exponential decay rate
  $\exp(-\frac{\alpha\mu T}{8(\tau_{\mathrm{avg}} + 1)})$ independent of $\tau_{\max}$.
* `Papers.«arxiv-2403.17247».dasa_linear_speedup`: $N$-fold linear speedup corollary (eq. 359)
  under $\alpha = \frac{8(\tau_{\mathrm{avg}} + 1)\log(N T)}{\mu T}$.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped InnerProductSpace

namespace Papers.arxiv_2403_17247

/-- Weighted one-step mean-square contraction (`\label{eq:outOneStep}`, eq. 11) under a fixed
active quorum $\mathcal{I}_m = S_m$ almost surely for $m \le k$, incorporating the $1/N$-deflated
noise constant `dasaNoiseConstant L σ α N`. -/
theorem one_step_expected_contraction_fixed_quorum_weighted {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (gbar : E → E) (θStar : E)
    {L σ α μ : ℝ} {τMix : ℕ}
    (hg : IsLipschitzNoisyOperator g L σ)
    (hg_meas : Measurable (Function.uncurry g))
    (hlip_gbar : ∀ θ₁ θ₂ : E, ‖gbar θ₁ - gbar θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hmono : IsStrongMonotoneDrift gbar θStar μ)
    (hroot_norm : ‖θStar‖ ≤ σ)
    (hL_ge1 : 1 ≤ L) (hσ_ge1 : 1 ≤ σ) (hα₀ : 0 < α) (hαN : α * (N : ℝ) ≤ 1) (hτ : 1 ≤ τMix)
    (hα_step : 960 * α * (τMix : ℝ) * L ^ 2 ≤ μ)
    (hα_small : 768 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 ≤ 1)
    (hα_past : 25 * α * L ^ 2 * (τMix : ℝ) ≤ 1 / 4)
    {o : Fin N → ℤ → Ω → 𝒪} {ℱ : Fin N → Filtration ℕ mΩ} {κ : Fin N → Kernel 𝒪 𝒪}
    [∀ i, IsMarkovKernel (κ i)]
    (hobs : IsDasaMarkovObservations P g gbar o ℱ κ α σ τMix)
    (τ : Fin N → ℕ → ℕ) (θ₀ : Ω → E)
    (hθ0_meas : StronglyMeasurable[jointFiltration ℱ 0] θ₀)
    (hinit_norm : ∀ ω, ‖θ₀ ω‖ ≤ σ)
    (k : ℕ)
    (hS_all : ∀ m ≤ k, ∃ S : Finset (Fin N), ∀ᵐ ω ∂P,
      dasaActiveSet N (stalenessVec
        (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) τ m) = S)
    (w : Ω → ℝ) (hw_meas : Measurable[jointFiltration ℱ k] w)
    (hw_nonneg : ∀ ω, 0 ≤ w ω) (hw_le : ∀ ω, w ω ≤ 1)
    (hquorum_meas : IsQuorumAdaptedAtMixWeighted hN g α τMix o ℱ τ θ₀ θStar k w) :
    let θ := fun ω ↦ dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)
    let wAct : Ω → ℝ := fun ω ↦
      if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 then w ω else 0
    ∫ ω, wAct ω * (iterError (θ ω) θStar (k + 1 : ℕ) ^ 2 -
      Real.exp (-α * μ) * iterError (θ ω) θStar k ^ 2) ∂P ≤
      1151 * α ^ 2 * (τMix : ℝ) * dasaNoiseConstant L σ α N + 8 * α ^ 4 * σ ^ 2 := by
  intro θ wAct
  obtain ⟨S, hS_k⟩ := hS_all k le_rfl
  obtain ⟨ω₀, hω₀⟩ := hS_k.exists
  have hS_card : S.card = dasaQuota N := by rw [← hω₀, card_dasaActiveSet hN]
  have hτ_ge1 : (1 : ℝ) ≤ τMix := Nat.one_le_cast.mpr hτ
  have hD_nonneg : 0 ≤ dasaNoiseConstant L σ α N := dasaNoiseConstant_nonneg L σ α N
  have ho_meas := ho_jointFiltration_measurable hobs
  obtain ⟨hact_set, _⟩ :=
    activeSet_jointFiltration_measurableSet hN hg_meas α ho_meas τ θ₀ hθ0_meas k
  have hwAct_meas : Measurable[jointFiltration ℱ k] wAct :=
    Measurable.ite hact_set hw_meas measurable_const
  have hwAct_nonneg : ∀ ω, 0 ≤ wAct ω := fun ω ↦ by
    dsimp [wAct]; split_ifs
    · exact hw_nonneg ω
    · exact le_rfl
  have hwAct_le : ∀ ω, wAct ω ≤ 1 := fun ω ↦ by
    dsimp [wAct]; split_ifs
    · exact hw_le ω
    · exact zero_le_one
  have hwAct_meas_mΩ : Measurable wAct := hwAct_meas.mono ((jointFiltration ℱ).le k) le_rfl
  have hwAct_aem : AEStronglyMeasurable wAct P := hwAct_meas_mΩ.aestronglyMeasurable
  have hwAct_bdd : ∀ᵐ ω ∂P, ‖wAct ω‖ ≤ 1 := Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (hwAct_nonneg ω)]; exact hwAct_le ω
  have hquorum_act : IsQuorumAdaptedAtMixWeighted hN g α τMix o ℱ τ θ₀ θStar k wAct := by
    intro i
    have heq : (fun ω ↦
        if dasaIndicator hN (dasaThreshold α N)
            (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k) = 1 ∧
          i ∈ dasaActiveSet N
            (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k) then
          wAct ω • -(dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)
            (dasaMixAnchor (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ τMix k) -
            θStar)
        else 0) =
        fun ω ↦
          if dasaIndicator hN (dasaThreshold α N)
              (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k) = 1 ∧
            i ∈ dasaActiveSet N
              (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k) then
            w ω • -(dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)
              (dasaMixAnchor (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ τMix k) -
              θStar)
          else 0 := by
      ext ω; dsimp [wAct, θ]; split_ifs with h1 h2
      · rfl
      · exact False.elim (h2 h1.1)
      · rfl
    rw [heq]
    exact hquorum_meas i
  have hint_next : Integrable (fun ω ↦ iterError (θ ω) θStar (k + 1 : ℕ) ^ 2) P := by
    simp_rw [iterError_def]
    exact integrable_dasaIterate_sub_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
      τ θ₀ θStar hθ0_meas hroot_norm hinit_norm ((k + 1 : ℕ) : ℤ)
  have hint_curr : Integrable (fun ω ↦ iterError (θ ω) θStar k ^ 2) P := by
    simp_rw [iterError_def]
    exact integrable_dasaIterate_sub_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
      τ θ₀ θStar hθ0_meas hroot_norm hinit_norm (k : ℤ)
  have hint_psi : Integrable (fun ω ↦ dasaActiveBiasInner hN g gbar α
      (θ ω) (fun i j ↦ o i j ω) τ θStar k) P :=
    integrable_dasaActiveBiasInner P hN hg hg_meas hlip_gbar hmono.root hroot_norm hα₀
      o ℱ ho_meas τ θ₀ hθ0_meas hinit_norm k
  have hint_v : Integrable (fun ω ↦ ‖dasaDirection hN g α
      (θ ω) (fun i j ↦ o i j ω) τ k‖ ^ 2) P :=
    integrable_dasaDirection_sq (P := P) hN hg hg_meas hα₀ o ℱ ho_meas τ θ₀ θStar
      hθ0_meas hroot_norm hinit_norm k
  have hvk_sq : ∫ ω, wAct ω * ‖dasaDirection hN g α (θ ω) (fun i j ↦ o i j ω) τ k‖ ^ 2 ∂P ≤
      12 * L ^ 2 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        dasaNoiseConstant L σ α N := by
    have hL_nn : 0 ≤ L := le_of_lt hg.L_pos
    have hσ_nn : 0 ≤ σ := le_trans zero_le_one hg.sigma_ge_one
    have hM_le : (S.card : ℝ) ≤ (N : ℝ) := by
      rw [hS_card]; exact Nat.cast_le.mpr (dasaQuota_le hN)
    have hint_root_S : Integrable
        (fun ω ↦ ‖∑ i ∈ S, g θStar (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ^ 2) P := by
      have hm_S : AEStronglyMeasurable
          (fun ω ↦ ∑ i ∈ S, g θStar (o i ((k : ℤ) - (τ i k : ℤ)) ω)) P := by
        refine Finset.aestronglyMeasurable_fun_sum S fun i _ ↦ ?_
        have ho_i := Measurable.mono (ho_meas i ((k : ℤ) - (τ i k : ℤ)))
          ((jointFiltration ℱ).le _) le_rfl
        exact (hg_meas.comp (measurable_const.prodMk ho_i)).aestronglyMeasurable
      refine integrable_sq_of_norm_le hm_S (C := (N : ℝ) * (2 * L * σ)) (by positivity) fun ω ↦ ?_
      calc
        _ ≤ ∑ i ∈ S, ‖g θStar (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ S, (2 * L * σ) := Finset.sum_le_sum fun i _ ↦ by
            have hb := hg.norm_le θStar (o i ((k : ℤ) - (τ i k : ℤ)) ω); nlinarith
        _ ≤ (N : ℝ) * (2 * L * σ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hM_le (by positivity)
    have hae_v : (fun ω ↦ wAct ω * ‖dasaDirection hN g α (θ ω) (fun i j ↦ o i j ω) τ k‖ ^ 2) ≤ᵐ[P]
        fun ω ↦ 12 * L ^ 2 * (wAct ω * iterError (θ ω) θStar k ^ 2) +
          (12 / (N : ℝ) ^ 2) * ‖∑ i ∈ S, g θStar (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ^ 2 +
          12 * L ^ 2 * dasaThreshold α N ^ 2 := by
      filter_upwards [hS_k] with ω hSω
      have hb := pathwise_vk_norm_sq_le (α := α) hN hg (θ ω) (fun i j ↦ o i j ω) τ θStar k
      rw [hSω] at hb
      have hmul := mul_le_mul_of_nonneg_left hb (hwAct_nonneg ω)
      have htail_nn : 0 ≤ (12 / (N : ℝ) ^ 2) *
          ‖∑ i ∈ S, g θStar (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ^ 2 +
          12 * L ^ 2 * dasaThreshold α N ^ 2 := by positivity
      have hw_tail := mul_le_of_le_one_left htail_nn (hwAct_le ω)
      linarith [show wAct ω * (12 * L ^ 2 * iterError (θ ω) θStar k ^ 2 +
        (12 / (N : ℝ) ^ 2) * ‖∑ i ∈ S, g θStar (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ^ 2 +
        12 * L ^ 2 * dasaThreshold α N ^ 2) =
        12 * L ^ 2 * (wAct ω * iterError (θ ω) θStar k ^ 2) +
          wAct ω * ((12 / (N : ℝ) ^ 2) *
            ‖∑ i ∈ S, g θStar (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ^ 2 +
            12 * L ^ 2 * dasaThreshold α N ^ 2) by ring]
    have hint_12 : Integrable (fun ω ↦
        12 * L ^ 2 * (wAct ω * iterError (θ ω) θStar k ^ 2) +
          (12 / (N : ℝ) ^ 2) * ‖∑ i ∈ S, g θStar (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ^ 2) P :=
      ((hint_curr.bdd_mul hwAct_aem hwAct_bdd).const_mul _).add (hint_root_S.const_mul _)
    have hm_int := integral_mono_ae (hint_v.bdd_mul hwAct_aem hwAct_bdd)
      (hint_12.add (integrable_const _)) hae_v
    simp only [Pi.add_apply] at hm_int
    rw [integral_add hint_12 (integrable_const _),
      integral_add ((hint_curr.bdd_mul hwAct_aem hwAct_bdd).const_mul _) (hint_root_S.const_mul _),
      integral_const_mul, integral_const_mul] at hm_int
    simp only [integral_const, probReal_univ, one_smul] at hm_int
    have hroot_b := fixed_quorum_root_noise_integral_le P hN hg hg_meas hmono.root hobs hroot_norm
      S hS_card (fun i ↦ (k : ℤ) - (τ i k : ℤ))
    rw [dasaNoiseConstant_def]
    linarith
  have hpsik_bound := bound_psi_k_fixed_quorum_weighted P hN g gbar θStar hg hg_meas hlip_gbar
    hmono.root hroot_norm hL_ge1 hσ_ge1 hα₀ hαN hτ hα_small hα_past hobs τ θ₀ hθ0_meas hinit_norm k
    hS_all wAct hwAct_meas hwAct_nonneg hwAct_le hquorum_act
  have hpt : ∀ ω,
      wAct ω * (iterError (θ ω) θStar (k + 1 : ℕ) ^ 2 -
        Real.exp (-α * μ) * iterError (θ ω) θStar k ^ 2) ≤
      (1 - 2 * α * μ - Real.exp (-α * μ)) * (wAct ω * iterError (θ ω) θStar k ^ 2) +
        2 * α * (wAct ω * dasaActiveBiasInner hN g gbar α
          (θ ω) (fun i j ↦ o i j ω) τ θStar k) +
        α ^ 2 * (wAct ω * ‖dasaDirection hN g α (θ ω) (fun i j ↦ o i j ω) τ k‖ ^ 2) := by
    intro ω
    by_cases hact : dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1
    · have h1 := one_step_error_mono_bound hN g gbar (le_of_lt hα₀)
        (fun i j ↦ o i j ω) τ (θ₀ ω) θStar hmono k
      rw [dasaActiveBiasInner_def, ite_eq_left hact]
      have hmul := mul_le_mul_of_nonneg_left (show iterError (θ ω) θStar (k + 1 : ℕ) ^ 2 -
        Real.exp (-α * μ) * iterError (θ ω) θStar k ^ 2 ≤
        (1 - 2 * α * μ - Real.exp (-α * μ)) * iterError (θ ω) θStar k ^ 2 +
          2 * α * dasaBiasInner hN g gbar α (θ ω) (fun i j ↦ o i j ω) τ θStar k +
          α ^ 2 * ‖dasaDirection hN g α (θ ω) (fun i j ↦ o i j ω) τ k‖ ^ 2 by linarith)
        (hwAct_nonneg ω)
      linarith [show wAct ω * ((1 - 2 * α * μ - Real.exp (-α * μ)) * iterError (θ ω) θStar k ^ 2 +
          2 * α * dasaBiasInner hN g gbar α (θ ω) (fun i j ↦ o i j ω) τ θStar k +
          α ^ 2 * ‖dasaDirection hN g α (θ ω) (fun i j ↦ o i j ω) τ k‖ ^ 2) =
        (1 - 2 * α * μ - Real.exp (-α * μ)) * (wAct ω * iterError (θ ω) θStar k ^ 2) +
          2 * α * (wAct ω * dasaBiasInner hN g gbar α (θ ω) (fun i j ↦ o i j ω) τ θStar k) +
          α ^ 2 * (wAct ω * ‖dasaDirection hN g α (θ ω) (fun i j ↦ o i j ω) τ k‖ ^ 2) by ring]
    · have hw0 : wAct ω = 0 := ite_eq_right hact
      simp [hw0]
  have hrhs_int : Integrable (fun ω ↦
      (1 - 2 * α * μ - Real.exp (-α * μ)) * (wAct ω * iterError (θ ω) θStar k ^ 2) +
        2 * α * (wAct ω * dasaActiveBiasInner hN g gbar α
          (θ ω) (fun i j ↦ o i j ω) τ θStar k) +
        α ^ 2 * (wAct ω * ‖dasaDirection hN g α (θ ω) (fun i j ↦ o i j ω) τ k‖ ^ 2)) P :=
    (((hint_curr.bdd_mul hwAct_aem hwAct_bdd).const_mul _).add
      ((hint_psi.bdd_mul hwAct_aem hwAct_bdd).const_mul _)).add
      ((hint_v.bdd_mul hwAct_aem hwAct_bdd).const_mul _)
  have hint_step : ∫ ω, wAct ω * (iterError (θ ω) θStar (k + 1 : ℕ) ^ 2 -
      Real.exp (-α * μ) * iterError (θ ω) θStar k ^ 2) ∂P ≤
      (1 - 2 * α * μ - Real.exp (-α * μ) +
        938 * α ^ 2 * (τMix : ℝ) * L ^ 2 + 12 * α ^ 2 * L ^ 2) *
        (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        (1150 * α ^ 2 * (τMix : ℝ) + α ^ 2) *
          dasaNoiseConstant L σ α N + 8 * α ^ 4 * σ ^ 2 := by
    calc
      _ ≤ ∫ ω, ((1 - 2 * α * μ - Real.exp (-α * μ)) * (wAct ω * iterError (θ ω) θStar k ^ 2) +
            2 * α * (wAct ω * dasaActiveBiasInner hN g gbar α
              (θ ω) (fun i j ↦ o i j ω) τ θStar k) +
            α ^ 2 * (wAct ω * ‖dasaDirection hN g α
              (θ ω) (fun i j ↦ o i j ω) τ k‖ ^ 2)) ∂P :=
          integral_mono ((hint_next.sub (hint_curr.const_mul _)).bdd_mul hwAct_aem hwAct_bdd)
            hrhs_int hpt
      _ = (1 - 2 * α * μ - Real.exp (-α * μ)) *
            (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
            2 * α * (∫ ω, wAct ω * dasaActiveBiasInner hN g gbar α
              (θ ω) (fun i j ↦ o i j ω) τ θStar k ∂P) +
            α ^ 2 * (∫ ω, wAct ω * ‖dasaDirection hN g α
              (θ ω) (fun i j ↦ o i j ω) τ k‖ ^ 2 ∂P) := by
          have h12 : Integrable (fun ω ↦
              (1 - 2 * α * μ - Real.exp (-α * μ)) * (wAct ω * iterError (θ ω) θStar k ^ 2) +
                2 * α * (wAct ω * dasaActiveBiasInner hN g gbar α
                  (θ ω) (fun i j ↦ o i j ω) τ θStar k)) P :=
            ((hint_curr.bdd_mul hwAct_aem hwAct_bdd).const_mul _).add
              ((hint_psi.bdd_mul hwAct_aem hwAct_bdd).const_mul _)
          rw [integral_add h12 ((hint_v.bdd_mul hwAct_aem hwAct_bdd).const_mul _),
            integral_add ((hint_curr.bdd_mul hwAct_aem hwAct_bdd).const_mul _)
              ((hint_psi.bdd_mul hwAct_aem hwAct_bdd).const_mul _),
            integral_const_mul, integral_const_mul, integral_const_mul]
      _ ≤ (1 - 2 * α * μ - Real.exp (-α * μ)) *
            (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
            2 * α * (469 * α * (τMix : ℝ) * L ^ 2 *
              (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
              575 * α * (τMix : ℝ) * dasaNoiseConstant L σ α N +
              4 * α ^ 3 * σ ^ 2) +
            α ^ 2 * (12 * L ^ 2 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
              dasaNoiseConstant L σ α N) := by gcongr
      _ = _ := by ring
  have herr_nonneg : 0 ≤ ∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P :=
    integral_nonneg fun ω ↦ mul_nonneg (hwAct_nonneg ω) (sq_nonneg _)
  have hcoeff_le : 1 - 2 * α * μ - Real.exp (-α * μ) +
      938 * α ^ 2 * (τMix : ℝ) * L ^ 2 + 12 * α ^ 2 * L ^ 2 ≤ 0 := by
    have h1 : 12 * α ^ 2 * L ^ 2 ≤ 12 * α ^ 2 * (τMix : ℝ) * L ^ 2 := by
      calc
        12 * α ^ 2 * L ^ 2 = (12 * α ^ 2 * L ^ 2) * 1 := by ring
        _ ≤ (12 * α ^ 2 * L ^ 2) * (τMix : ℝ) :=
            mul_le_mul_of_nonneg_left hτ_ge1 (by positivity)
        _ = 12 * α ^ 2 * (τMix : ℝ) * L ^ 2 := by ring
    have h2 : 950 * α ^ 2 * (τMix : ℝ) * L ^ 2 ≤ α * μ := by
      have : 950 * α * (τMix : ℝ) * L ^ 2 ≤ μ := by nlinarith [sq_nonneg α, sq_nonneg L]
      nlinarith
    have hexp : 1 - α * μ ≤ Real.exp (-α * μ) := by
      have h := Real.add_one_le_exp (-α * μ)
      linarith
    linarith
  have hnoise_le : (1150 * α ^ 2 * (τMix : ℝ) + α ^ 2) * dasaNoiseConstant L σ α N ≤
      1151 * α ^ 2 * (τMix : ℝ) * dasaNoiseConstant L σ α N := by
    have ha2 : α ^ 2 ≤ α ^ 2 * (τMix : ℝ) := by
      calc
        α ^ 2 = α ^ 2 * 1 := by ring
        _ ≤ α ^ 2 * (τMix : ℝ) := mul_le_mul_of_nonneg_left hτ_ge1 (sq_nonneg α)
    have hsum : 1150 * α ^ 2 * (τMix : ℝ) + α ^ 2 ≤ 1151 * α ^ 2 * (τMix : ℝ) := by linarith
    exact mul_le_mul_of_nonneg_right hsum hD_nonneg
  have h1 := mul_nonpos_of_nonpos_of_nonneg hcoeff_le herr_nonneg
  linarith

/-- Theorem 1 (`\label{th:main}`): finite-time mean-square convergence of `DASA` under a fixed
active quorum $\mathcal{I}_k = S_k$ almost surely for $k < T$, with exponential decay rate
$\exp\!\left(-\frac{\alpha \mu T}{8(\tau_{\mathrm{avg}} + 1)}\right)$ independent of
$\tau_{\max}$ and $1/N$-deflated steady-state noise ball `dasaNoiseConstant L σ α N`. -/
theorem dasa_convergence {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (gbar : E → E) (θStar : E)
    {L σ α μ : ℝ} {τMix T : ℕ}
    (hg : IsLipschitzNoisyOperator g L σ)
    (hg_meas : Measurable (Function.uncurry g))
    (hlip_gbar : ∀ θ₁ θ₂ : E, ‖gbar θ₁ - gbar θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hmono : IsStrongMonotoneDrift gbar θStar μ)
    (hroot_norm : ‖θStar‖ ≤ σ)
    (hL_ge1 : 1 ≤ L) (hσ_ge1 : 1 ≤ σ) (hα₀ : 0 < α) (hμ₀ : 0 < μ) (hτ : 1 ≤ τMix)
    (hαN : α * (N : ℝ) ≤ 1)
    (hα_step : 960 * α * (τMix : ℝ) * L ^ 2 ≤ μ)
    (hα_small : 768 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 ≤ 1)
    (hα_past : 25 * α * L ^ 2 * (τMix : ℝ) ≤ 1 / 4)
    {o : Fin N → ℤ → Ω → 𝒪} {ℱ : Fin N → Filtration ℕ mΩ} {κ : Fin N → Kernel 𝒪 𝒪}
    [∀ i, IsMarkovKernel (κ i)]
    (hobs : IsDasaMarkovObservations P g gbar o ℱ κ α σ τMix)
    (τ : Fin N → ℕ → ℕ) (θ₀ : Ω → E)
    (hθ0_meas : StronglyMeasurable[jointFiltration ℱ 0] θ₀)
    (hinit_norm : ∀ ω, ‖θ₀ ω‖ ≤ σ)
    (hinit_dist : ∀ ω, ‖θ₀ ω - θStar‖ ≤ σ)
    (hS_all : ∀ k < T, ∃ S : Finset (Fin N), ∀ᵐ ω ∂P,
      dasaActiveSet N (stalenessVec
        (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) τ k) = S)
    (hquorum_meas : ∀ k < T, IsQuorumAdaptedAtMixWeighted hN g α τMix o ℱ τ θ₀ θStar k
      (fun ω ↦ dasaPotentialWeight hN g α μ (fun l t ↦ o l t ω) τ (θ₀ ω)
        (Nat.ceil ((T : ℝ) / (8 * (avgDelay τ T + 1)))) k)) :
    ∫ ω, iterError
      (fun j ↦ dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω) j) θStar T ^ 2 ∂P ≤
      Real.exp (-(α * μ * (T : ℝ)) / (8 * (avgDelay τ T + 1))) * σ ^ 2 +
        2302 * α * (τMix : ℝ) * dasaNoiseConstant L σ α N / μ +
        1151 * α ^ 2 * (T : ℝ) * (τMix : ℝ) * dasaNoiseConstant L σ α N +
        16 * α ^ 3 * σ ^ 2 / μ +
        8 * α ^ 4 * (T : ℝ) * σ ^ 2 := by
  let θ := fun ω ↦ dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)
  let E_sq : ℕ → ℝ := fun k ↦ ∫ ω, iterError (θ ω) θStar k ^ 2 ∂P
  have hσ_nonneg : 0 ≤ σ := le_trans (norm_nonneg θStar) hroot_norm
  have hD_nonneg : 0 ≤ dasaNoiseConstant L σ α N := dasaNoiseConstant_nonneg L σ α N
  have ho_meas := ho_jointFiltration_measurable hobs
  have hE0 : E_sq 0 ≤ σ ^ 2 := by
    have hint0 : Integrable (fun ω ↦ iterError (θ ω) θStar 0 ^ 2) P := by
      simp_rw [iterError_def]
      exact integrable_dasaIterate_sub_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
        τ θ₀ θStar hθ0_meas hroot_norm hinit_norm 0
    calc
      E_sq 0 ≤ ∫ _ω : Ω, σ ^ 2 ∂P := by
        refine integral_mono hint0 (integrable_const _) fun ω ↦ ?_
        rw [iterError_def]
        have heq0 : θ ω (0 : ℕ) = θ₀ ω := dasaIterate_zero hN g α _ τ (θ₀ ω)
        rw [heq0]
        exact sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hσ_nonneg]
          exact hinit_dist ω)
      _ = σ ^ 2 := by simp
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have hnoise0 : 0 ≤ 2302 * α * (τMix : ℝ) * dasaNoiseConstant L σ α N / μ +
        16 * α ^ 3 * σ ^ 2 / μ := by positivity
    change E_sq 0 ≤ _
    simp only [Nat.cast_zero, mul_zero, neg_zero, zero_div, Real.exp_zero, one_mul, zero_mul,
      add_zero]
    linarith
  · set r : ℝ := Real.exp (-α * μ)
    set γ : ℝ := 1151 * α ^ 2 * (τMix : ℝ) * dasaNoiseConstant L σ α N + 8 * α ^ 4 * σ ^ 2
    let Umin : ℕ := Nat.ceil ((T : ℝ) / (8 * (avgDelay τ T + 1)))
    have hr0 : 0 < r := Real.exp_pos _
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hr_le1 : r ≤ 1 := le_of_lt hr1
    have hγ0 : 0 ≤ γ := by positivity
    let u : ℕ → Ω → ℕ := fun k ω ↦ dasaCumUpdates hN g α (fun i j ↦ o i j ω) τ (θ₀ ω) k
    let V : ℕ → Ω → ℝ := fun k ω ↦ r ^ (Umin - min (u k ω) Umin) * iterError (θ ω) θStar k ^ 2
    let w : ℕ → Ω → ℝ := fun k ω ↦ dasaPotentialWeight hN g α μ (fun i j ↦ o i j ω) τ (θ₀ ω) Umin k
    let wAct : ℕ → Ω → ℝ := fun k ω ↦
      if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 then w k ω else 0
    have hu_meas : ∀ k, Measurable[jointFiltration ℱ k] (u k) := by
      intro k
      induction k with
      | zero =>
        have hz : u 0 = fun _ ↦ 0 := by
          ext ω; dsimp [u]; rw [dasaCumUpdates_def]
          exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun x _ ↦ Fin.elim0 x)
        rw [hz]; exact measurable_const
      | succ m ihm =>
        obtain ⟨hact_m, _⟩ :=
          activeSet_jointFiltration_measurableSet hN hg_meas α ho_meas τ θ₀ hθ0_meas m
        have ihm' : Measurable[jointFiltration ℱ (m + 1)] (u m) :=
          ihm.mono ((jointFiltration ℱ).mono (Nat.le_succ m)) le_rfl
        have hact_m' : MeasurableSet[jointFiltration ℱ (m + 1)]
            {ω | dasaIndicator hN (dasaThreshold α N)
              (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ m) = 1} :=
          (jointFiltration ℱ).mono (Nat.le_succ m) _ hact_m
        have heq : u (m + 1) = fun ω ↦ if dasaIndicator hN (dasaThreshold α N)
            (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ m) = 1 then
            u m ω + 1 else u m ω := by
          ext ω; dsimp [u]; rw [dasaCumUpdates_def, dasaCumUpdates_def]
          have hbij : ∀ s : ℕ, (dasaUpdateSteps hN g α (fun l t ↦ o l t ω) τ (θ₀ ω) s).card =
              ((Finset.range s).filter (fun j ↦ dasaIndicator hN (dasaThreshold α N)
                (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ j) =
                1)).card := by
            intro s
            refine Finset.card_bij (fun a _ ↦ a.1) ?_ ?_ ?_
            · intro a ha; rw [mem_dasaUpdateSteps] at ha
              simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨a.2, ha⟩
            · intro a₁ _ a₂ _ h; exact Fin.ext h
            · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj
              refine ⟨⟨j, hj.1⟩, ?_, rfl⟩; rw [mem_dasaUpdateSteps]; exact hj.2
          rw [hbij (m + 1), hbij m, Finset.range_add_one, Finset.filter_insert]
          split_ifs
          · exact Finset.card_insert_of_notMem (by simp)
          · rfl
        rw [heq]; exact Measurable.ite hact_m' (ihm'.add measurable_const) ihm'
    have hw_meas : ∀ k, Measurable[jointFiltration ℱ k] (w k) := fun k ↦
      (measurable_of_countable (fun n : ℕ ↦
        if n < Umin then Real.exp (-α * μ) ^ (Umin - 1 - n) else 1)).comp (hu_meas k)
    have hw_nonneg : ∀ k ω, 0 ≤ w k ω := by
      intro k ω; dsimp [w]; rw [dasaPotentialWeight_def]; split_ifs
      · exact pow_nonneg (le_of_lt hr0) _
      · exact zero_le_one
    have hw_le : ∀ k ω, w k ω ≤ 1 := by
      intro k ω; dsimp [w]; rw [dasaPotentialWeight_def]; split_ifs
      · exact pow_le_one₀ (le_of_lt hr0) hr_le1
      · exact le_rfl
    have hwAct_nonneg : ∀ k ω, 0 ≤ wAct k ω := fun k ω ↦ by
      dsimp [wAct]; split_ifs
      · exact hw_nonneg k ω
      · exact le_rfl
    have hwAct_le : ∀ k ω, wAct k ω ≤ 1 := fun k ω ↦ by
      dsimp [wAct]; split_ifs
      · exact hw_le k ω
      · exact zero_le_one
    have hwAct_meas_mΩ : ∀ k, Measurable (wAct k) := by
      intro k
      obtain ⟨hact_set, _⟩ :=
        activeSet_jointFiltration_measurableSet hN hg_meas α ho_meas τ θ₀ hθ0_meas k
      exact (Measurable.ite hact_set (hw_meas k) measurable_const).mono
        ((jointFiltration ℱ).le k) le_rfl
    have hint_err : ∀ k, Integrable (fun ω ↦ iterError (θ ω) θStar k ^ 2) P := by
      intro k; simp_rw [iterError_def]
      exact integrable_dasaIterate_sub_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
        τ θ₀ θStar hθ0_meas hroot_norm hinit_norm (k : ℤ)
    have hint_V : ∀ k, Integrable (V k) P := by
      intro k
      have hr_pow_meas : Measurable (fun ω ↦ r ^ (Umin - min (u k ω) Umin)) :=
        (measurable_of_countable (fun n : ℕ ↦ r ^ (Umin - min n Umin))).comp
          ((hu_meas k).mono ((jointFiltration ℱ).le k) le_rfl)
      exact (hint_err k).bdd_mul hr_pow_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (le_of_lt hr0) _)]
          exact pow_le_one₀ (le_of_lt hr0) hr_le1)
    have hu_succ : ∀ ω k, u (k + 1) ω =
        if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 then
          u k ω + 1 else u k ω := by
      intro ω k; dsimp [u, θ]; rw [dasaCumUpdates_def, dasaCumUpdates_def]
      have hbij : ∀ s : ℕ, (dasaUpdateSteps hN g α (fun l t ↦ o l t ω) τ (θ₀ ω) s).card =
          ((Finset.range s).filter (fun j ↦ dasaIndicator hN (dasaThreshold α N)
            (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ j) = 1)).card := by
        intro s
        refine Finset.card_bij (fun a _ ↦ a.1) ?_ ?_ ?_
        · intro a ha; rw [mem_dasaUpdateSteps] at ha
          simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨a.2, ha⟩
        · intro a₁ _ a₂ _ h; exact Fin.ext h
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj
          refine ⟨⟨j, hj.1⟩, ?_, rfl⟩; rw [mem_dasaUpdateSteps]; exact hj.2
      rw [hbij (k + 1), hbij k, Finset.range_add_one, Finset.filter_insert]
      split_ifs
      · exact Finset.card_insert_of_notMem (by simp)
      · rfl
    have hV_diff_le : ∀ k < T, ∀ ω,
        V (k + 1) ω - V k ω ≤
          wAct k ω * (iterError (θ ω) θStar (k + 1 : ℕ) ^ 2 -
            r * iterError (θ ω) θStar k ^ 2) := by
      intro k _ ω
      dsimp [V, wAct, w]; rw [dasaPotentialWeight_def]
      rw [hu_succ]
      set uk := u k ω
      split_ifs with hact hlt
      · change uk < Umin at hlt
        have hmin1 : min uk Umin = uk := Nat.min_eq_left (le_of_lt hlt)
        have hmin2 : min (uk + 1) Umin = uk + 1 := Nat.min_eq_left (by omega)
        have hexp : Umin - uk = (Umin - 1 - uk) + 1 := by omega
        have hsub_uk : Umin - (uk + 1) = Umin - 1 - uk := by omega
        have hpow : r ^ (Umin - uk) = r ^ (Umin - 1 - uk) * r := by
          rw [hexp, pow_succ']; ring
        rw [hmin1, hmin2, hsub_uk, hpow]
        dsimp [r]; ring_nf; exact le_rfl
      · change ¬uk < Umin at hlt
        have hmin1 : min uk Umin = Umin := Nat.min_eq_right (by omega)
        have hmin2 : min (uk + 1) Umin = Umin := Nat.min_eq_right (by omega)
        rw [hmin1, hmin2, Nat.sub_self, pow_zero, one_mul, one_mul]
        have hdelta_le : r * iterError (θ ω) θStar k ^ 2 ≤ iterError (θ ω) θStar k ^ 2 :=
          mul_le_of_le_one_left (sq_nonneg _) hr_le1
        linarith
      · have hzero : dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 0 := by
          rw [dasaIndicator_def] at hact ⊢
          split_ifs at hact ⊢ <;> simp_all
        have hinact : iterError (θ ω) θStar ((k + 1 : ℕ) : ℤ) ^ 2 = iterError (θ ω) θStar k ^ 2 :=
          one_step_error_inactive hN g α (fun i j ↦ o i j ω) τ (θ₀ ω) θStar k hzero
        push_cast at hinact
        rw [hinact]; ring_nf; exact le_rfl
    have hV_step : ∀ k < T, ∫ ω, V (k + 1) ω ∂P - ∫ ω, V k ω ∂P ≤ γ := by
      intro k hkT
      have hdiff_le_int : ∫ ω, (V (k + 1) ω - V k ω) ∂P ≤
          ∫ ω, wAct k ω * (iterError (θ ω) θStar (k + 1 : ℕ) ^ 2 -
            r * iterError (θ ω) θStar k ^ 2) ∂P := by
        refine integral_mono ((hint_V (k + 1)).sub (hint_V k)) ?_ (hV_diff_le k hkT)
        exact ((hint_err (k + 1)).sub ((hint_err k).const_mul r)).bdd_mul
          (hwAct_meas_mΩ k).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (hwAct_nonneg k ω)]; exact hwAct_le k ω)
      have hcontr := one_step_expected_contraction_fixed_quorum_weighted P hN g gbar θStar hg
        hg_meas hlip_gbar hmono hroot_norm hL_ge1 hσ_ge1 hα₀ hαN hτ hα_step hα_small hα_past
        hobs τ θ₀ hθ0_meas hinit_norm k (fun m hm ↦ hS_all m (by omega))
        (w k) (hw_meas k) (hw_nonneg k) (hw_le k) (hquorum_meas k hkT)
      rw [← integral_sub (hint_V (k + 1)) (hint_V k)]
      exact le_trans hdiff_le_int hcontr
    have hV_tele : ∫ ω, V T ω ∂P - ∫ ω, V 0 ω ∂P ≤ γ * (T : ℝ) := by
      have hsum_int : ∀ m ≤ T, ∫ ω, V m ω ∂P - ∫ ω, V 0 ω ∂P ≤ γ * (m : ℝ) := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          have h1 := ih (by omega)
          have h2 := hV_step m (by omega)
          rw [Nat.cast_add, Nat.cast_one]
          linarith
      exact hsum_int T le_rfl
    have hUmin_le_uT : ∀ ω, Umin ≤ u T ω := fun ω ↦ by
      have hden : 8 * (avgDelay τ T + 1) = 8 * avgDelay τ T + 8 := by ring
      dsimp [Umin, u]; rw [dasaCumUpdates_def]
      rw [hden]
      exact dasa_update_count_ge hN g α (le_of_lt hα₀) (fun i j ↦ o i j ω) τ (θ₀ ω) hT
    have hV0_eq : ∫ ω, V 0 ω ∂P = r ^ Umin * E_sq 0 := by
      have heq : V 0 = fun ω ↦ r ^ Umin * iterError (θ ω) θStar 0 ^ 2 := by
        ext ω; dsimp [V, u]; rw [dasaCumUpdates_def]
        have hz : (dasaUpdateSteps hN g α (fun i j ↦ o i j ω) τ (θ₀ ω) 0).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun x _ ↦ Fin.elim0 x)
        rw [hz]; simp
      rw [heq, integral_const_mul]; rfl
    have hVT_eq : ∫ ω, V T ω ∂P = E_sq T := by
      have heq : V T = fun ω ↦ iterError (θ ω) θStar T ^ 2 := by
        ext ω; dsimp [V]
        rw [Nat.min_eq_right (hUmin_le_uT ω), Nat.sub_self, pow_zero, one_mul]
      rw [heq]
    have hexp_decay : r ^ Umin * E_sq 0 ≤
        Real.exp (-(α * μ * (T : ℝ)) / (8 * (avgDelay τ T + 1))) * σ ^ 2 := by
      dsimp [r]
      rw [← Real.exp_nat_mul]
      have hU_ge : (T : ℝ) / (8 * (avgDelay τ T + 1)) ≤ (Umin : ℝ) := Nat.le_ceil _
      have hmul : (α * μ) * ((T : ℝ) / (8 * (avgDelay τ T + 1))) ≤
          (α * μ) * (Umin : ℝ) :=
        mul_le_mul_of_nonneg_left hU_ge (mul_nonneg (le_of_lt hα₀) (le_of_lt hμ₀))
      have hexp_le : Real.exp ((Umin : ℝ) * (-α * μ)) ≤
          Real.exp (-(α * μ * (T : ℝ)) / (8 * (avgDelay τ T + 1))) := by
        refine Real.exp_le_exp.mpr ?_
        have hring1 : (Umin : ℝ) * (-α * μ) = -((α * μ) * (Umin : ℝ)) := by ring
        have hring2 : -(α * μ * (T : ℝ)) / (8 * (avgDelay τ T + 1)) =
            -((α * μ) * ((T : ℝ) / (8 * (avgDelay τ T + 1)))) := by ring
        rw [hring1, hring2]
        linarith
      have hE0_nn : 0 ≤ E_sq 0 := integral_nonneg fun _ ↦ sq_nonneg _
      exact mul_le_mul hexp_le hE0 hE0_nn (Real.exp_nonneg _)
    have hgamma_le : γ * (T : ℝ) ≤
        2302 * α * (τMix : ℝ) * dasaNoiseConstant L σ α N / μ +
          1151 * α ^ 2 * (T : ℝ) * (τMix : ℝ) * dasaNoiseConstant L σ α N +
          16 * α ^ 3 * σ ^ 2 / μ +
          8 * α ^ 4 * (T : ℝ) * σ ^ 2 := by
      have hnonneg : 0 ≤ 2302 * α * (τMix : ℝ) * dasaNoiseConstant L σ α N / μ +
          16 * α ^ 3 * σ ^ 2 / μ := by positivity
      have hring : γ * (T : ℝ) =
          1151 * α ^ 2 * (T : ℝ) * (τMix : ℝ) * dasaNoiseConstant L σ α N +
            8 * α ^ 4 * (T : ℝ) * σ ^ 2 := by dsimp [γ]; ring
      linarith
    change E_sq T ≤ _
    linarith

/-- $N$-fold linear speedup corollary (`mainv2.tex` eq. 359): under a fixed active quorum
$\mathcal{I}_k = S_k$ almost surely for $k < T$ and stepsize
$\alpha = \frac{8(\tau_{\mathrm{avg}} + 1)\log(N T)}{\mu T}$ for sufficiently large $T$,
`DASA` achieves the mean-square error rate
$O\!\left(\frac{\tau_{\mathrm{mix}}(\tau_{\mathrm{avg}} + 1)^2 L^2 \sigma^2 \log^2(N T)}{\mu^2 N T}
+ \frac{\tau_{\mathrm{mix}}(\tau_{\mathrm{avg}} + 1)^4 L^2 \sigma^2 \log^4(N T)}{\mu^4 T^3}\right)$,
scaling linearly with the number of agents $N$ without any dependence on $\tau_{\max}$. -/
theorem dasa_linear_speedup {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (gbar : E → E) (θStar : E)
    {L σ μ : ℝ} {τMix T : ℕ}
    (hg : IsLipschitzNoisyOperator g L σ)
    (hg_meas : Measurable (Function.uncurry g))
    (hlip_gbar : ∀ θ₁ θ₂ : E, ‖gbar θ₁ - gbar θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hmono : IsStrongMonotoneDrift gbar θStar μ)
    (hroot_norm : ‖θStar‖ ≤ σ)
    (hT : 1 ≤ T) (hNT : 2 ≤ N * T)
    (hL_ge1 : 1 ≤ L) (hσ_ge1 : 1 ≤ σ) (hμ₀ : 0 < μ) (hτ : 1 ≤ τMix)
    (τ : Fin N → ℕ → ℕ)
    (hT_large : 8 * (avgDelay τ T + 1) * Real.log ((N : ℝ) * (T : ℝ)) *
      max (N : ℝ) (max (960 * (τMix : ℝ) * L ^ 2 / μ)
        (max (100 * L ^ 2 * (τMix : ℝ)) μ)) ≤ μ * (T : ℝ))
    {o : Fin N → ℤ → Ω → 𝒪} {ℱ : Fin N → Filtration ℕ mΩ} {κ : Fin N → Kernel 𝒪 𝒪}
    [∀ i, IsMarkovKernel (κ i)]
    (hobs :
      let α := 8 * (avgDelay τ T + 1) * Real.log ((N : ℝ) * (T : ℝ)) / (μ * (T : ℝ))
      IsDasaMarkovObservations P g gbar o ℱ κ α σ τMix)
    (θ₀ : Ω → E)
    (hθ0_meas : StronglyMeasurable[jointFiltration ℱ 0] θ₀)
    (hinit_norm : ∀ ω, ‖θ₀ ω‖ ≤ σ)
    (hinit_dist : ∀ ω, ‖θ₀ ω - θStar‖ ≤ σ)
    (hS_all :
      let α := 8 * (avgDelay τ T + 1) * Real.log ((N : ℝ) * (T : ℝ)) / (μ * (T : ℝ))
      ∀ k < T, ∃ S : Finset (Fin N), ∀ᵐ ω ∂P,
        dasaActiveSet N (stalenessVec
          (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) τ k) = S)
    (hquorum_meas :
      let α := 8 * (avgDelay τ T + 1) * Real.log ((N : ℝ) * (T : ℝ)) / (μ * (T : ℝ))
      ∀ k < T, IsQuorumAdaptedAtMixWeighted hN g α τMix o ℱ τ θ₀ θStar k
        (fun ω ↦ dasaPotentialWeight hN g α μ (fun l t ↦ o l t ω) τ (θ₀ ω)
          (Nat.ceil ((T : ℝ) / (8 * (avgDelay τ T + 1)))) k)) :
    let α := 8 * (avgDelay τ T + 1) * Real.log ((N : ℝ) * (T : ℝ)) / (μ * (T : ℝ))
    ∫ ω, iterError
      (fun j ↦ dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω) j) θStar T ^ 2 ∂P ≤
      σ ^ 2 / ((N : ℝ) * (T : ℝ)) +
        (2302 + 9208 * (avgDelay τ T + 1) * Real.log ((N : ℝ) * (T : ℝ))) *
          α * (τMix : ℝ) *
          (48 * L ^ 2 * σ ^ 2 / (N : ℝ) +
            24 * L ^ 2 * σ ^ 2 * (3 * α ^ 2 + α ^ 2 / (N : ℝ))) / μ := by
  intro α
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hNT_ge2 : (2 : ℝ) ≤ (N : ℝ) * (T : ℝ) := by exact_mod_cast hNT
  have hlog_pos : 0 < Real.log ((N : ℝ) * (T : ℝ)) := Real.log_pos (by linarith)
  have havg_nonneg : 0 ≤ avgDelay τ T := avgDelay_nonneg τ T
  have hL_sq_ge1 : 1 ≤ L ^ 2 := one_le_pow₀ hL_ge1
  have hσ_sq_ge1 : 1 ≤ σ ^ 2 := one_le_pow₀ hσ_ge1
  have hτ_ge1 : (1 : ℝ) ≤ τMix := Nat.one_le_cast.mpr hτ
  have hα₀ : 0 < α := by
    dsimp [α]; positivity
  have hα_prod_le : α * max (N : ℝ) (max (960 * (τMix : ℝ) * L ^ 2 / μ)
      (max (100 * L ^ 2 * (τMix : ℝ)) μ)) ≤ 1 := by
    dsimp [α]
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    exact hT_large
  have hαN : α * (N : ℝ) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (le_of_lt hα₀)) hα_prod_le
  have hα₁ : α ≤ 1 := by
    have : α * 1 ≤ α * (N : ℝ) := mul_le_mul_of_nonneg_left (Nat.one_le_cast.mpr hN) (le_of_lt hα₀)
    linarith
  have hα_step : 960 * α * (τMix : ℝ) * L ^ 2 ≤ μ := by
    have h1 : α * (960 * (τMix : ℝ) * L ^ 2 / μ) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left
        (le_trans (le_max_left _ _) (le_max_right _ _)) (le_of_lt hα₀)) hα_prod_le
    rw [mul_div_assoc', div_le_one hμ₀] at h1
    linarith
  have hα_past : 25 * α * L ^ 2 * (τMix : ℝ) ≤ 1 / 4 := by
    have h1 : α * (100 * L ^ 2 * (τMix : ℝ)) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left
        (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
        (le_of_lt hα₀)) hα_prod_le
    linarith
  have hα_small : 768 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 ≤ 1 := by
    have h1 : 100 * α * L ^ 2 * (τMix : ℝ) ≤ 1 := by linarith
    have h2 : α * (τMix : ℝ) * L ≤ 1 / 100 := by
      have hL_le : L ≤ L ^ 2 := by nlinarith
      have hmul : α * (τMix : ℝ) * L ≤ α * (τMix : ℝ) * L ^ 2 :=
        mul_le_mul_of_nonneg_left hL_le (by positivity)
      linarith
    have hsq : (α * (τMix : ℝ) * L) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
      refine sq_le_sq.mpr ?_
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by norm_num)]
      exact h2
    have hring : 768 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 =
        768 * (α * (τMix : ℝ) * L) ^ 2 := by ring
    linarith
  have hconv := dasa_convergence P hN g gbar θStar hg hg_meas hlip_gbar hmono hroot_norm
    hL_ge1 hσ_ge1 hα₀ hμ₀ hτ hαN hα_step hα_small hα_past hobs τ θ₀ hθ0_meas hinit_norm
    hinit_dist hS_all hquorum_meas
  have hexp_eq : Real.exp (-(α * μ * (T : ℝ)) / (8 * (avgDelay τ T + 1))) =
      1 / ((N : ℝ) * (T : ℝ)) := by
    have harg : -(α * μ * (T : ℝ)) / (8 * (avgDelay τ T + 1)) =
        -Real.log ((N : ℝ) * (T : ℝ)) := by
      dsimp [α]; field_simp
    rw [harg, Real.exp_neg, Real.exp_log (by positivity), one_div]
  have hαT_eq : α * (T : ℝ) =
      8 * (avgDelay τ T + 1) * Real.log ((N : ℝ) * (T : ℝ)) / μ := by
    dsimp [α]; field_simp
  obtain ⟨a, ha_eq⟩ : ∃ a : ℝ, a = α := ⟨α, rfl⟩
  rw [← ha_eq] at hα₀ hα₁ hconv hexp_eq hαT_eq ⊢
  have hD_le : dasaNoiseConstant L σ a N + 12 * L ^ 2 * σ ^ 2 * a ^ 2 ≤
      48 * L ^ 2 * σ ^ 2 / (N : ℝ) +
        24 * L ^ 2 * σ ^ 2 * (3 * a ^ 2 + a ^ 2 / (N : ℝ)) := by
    rw [dasaNoiseConstant_def]
    have heps := dasaThreshold_sq_le (le_of_lt hα₀) hN
    have ha2_le1 : a ^ 2 ≤ 1 := by nlinarith only [hα₀, hα₁]
    have hα4_le : 48 * a ^ 4 * σ ^ 2 ≤ 48 * L ^ 2 * σ ^ 2 * a ^ 2 := by
      have ha4 : a ^ 4 ≤ a ^ 2 := by
        calc
          a ^ 4 = a ^ 2 * a ^ 2 := by ring
          _ ≤ a ^ 2 * 1 := mul_le_mul_of_nonneg_left ha2_le1 (sq_nonneg a)
          _ = a ^ 2 := mul_one _
      have h1 : 48 * a ^ 4 * σ ^ 2 ≤ 48 * a ^ 2 * σ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha4 (by norm_num)) (sq_nonneg σ)
      have h2 : 48 * a ^ 2 * σ ^ 2 ≤ 48 * L ^ 2 * σ ^ 2 * a ^ 2 := by
        have hm := mul_le_mul_of_nonneg_right hL_sq_ge1 (show 0 ≤ 48 * a ^ 2 * σ ^ 2 by positivity)
        linarith only [hm]
      linarith only [h1, h2]
    have heps_le : 12 * L ^ 2 * dasaThreshold a N ^ 2 ≤
        12 * L ^ 2 * σ ^ 2 * (a ^ 2 + 2 * a ^ 2 / (N : ℝ)) := by
      have ha3 : a ^ 3 ≤ a ^ 2 := by
        calc
          a ^ 3 = a ^ 2 * a := by ring
          _ ≤ a ^ 2 * 1 := mul_le_mul_of_nonneg_left hα₁ (sq_nonneg a)
          _ = a ^ 2 := mul_one _
      have h1 : 12 * L ^ 2 * dasaThreshold a N ^ 2 ≤
          12 * L ^ 2 * (a ^ 2 + 2 * a ^ 2 / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith only [heps, ha3]) (by positivity)
      have h2 : 12 * L ^ 2 * (a ^ 2 + 2 * a ^ 2 / (N : ℝ)) ≤
          12 * L ^ 2 * σ ^ 2 * (a ^ 2 + 2 * a ^ 2 / (N : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_right hσ_sq_ge1
          (show 0 ≤ 12 * L ^ 2 * (a ^ 2 + 2 * a ^ 2 / (N : ℝ)) by positivity)
        linarith only [hm]
      linarith only [h1, h2]
    have hring : 48 * L ^ 2 * σ ^ 2 * a ^ 2 +
        12 * L ^ 2 * σ ^ 2 * (a ^ 2 + 2 * a ^ 2 / (N : ℝ)) +
        12 * L ^ 2 * σ ^ 2 * a ^ 2 =
        24 * L ^ 2 * σ ^ 2 * (3 * a ^ 2 + a ^ 2 / (N : ℝ)) := by ring
    linarith only [hα4_le, heps_le, hring]
  have hnoise_comb :
      2302 * a * (τMix : ℝ) * dasaNoiseConstant L σ a N / μ +
        1151 * a ^ 2 * (T : ℝ) * (τMix : ℝ) * dasaNoiseConstant L σ a N =
      (2302 + 9208 * (avgDelay τ T + 1) * Real.log ((N : ℝ) * (T : ℝ))) *
        a * (τMix : ℝ) * dasaNoiseConstant L σ a N / μ := by
    have h1 : 1151 * a ^ 2 * (T : ℝ) * (τMix : ℝ) * dasaNoiseConstant L σ a N =
        1151 * (a * (T : ℝ)) * a * (τMix : ℝ) * dasaNoiseConstant L σ a N := by ring
    rw [h1, hαT_eq]; field_simp; ring
  have htail_comb :
      16 * a ^ 3 * σ ^ 2 / μ + 8 * a ^ 4 * (T : ℝ) * σ ^ 2 ≤
      (2302 + 9208 * (avgDelay τ T + 1) * Real.log ((N : ℝ) * (T : ℝ))) *
        a * (τMix : ℝ) * (12 * L ^ 2 * σ ^ 2 * a ^ 2) / μ := by
    have h1 : 8 * a ^ 4 * (T : ℝ) * σ ^ 2 =
        64 * (avgDelay τ T + 1) * Real.log ((N : ℝ) * (T : ℝ)) * a ^ 3 * σ ^ 2 / μ := by
      have h2 : 8 * a ^ 4 * (T : ℝ) * σ ^ 2 = 8 * (a * (T : ℝ)) * a ^ 3 * σ ^ 2 := by ring
      rw [h2, hαT_eq]; field_simp; ring
    have hcoeff : (16 + 64 * (avgDelay τ T + 1) * Real.log ((N : ℝ) * (T : ℝ))) *
        (a ^ 3 * σ ^ 2 / μ) ≤
        (2302 + 9208 * (avgDelay τ T + 1) * Real.log ((N : ℝ) * (T : ℝ))) *
          (12 * L ^ 2 * (τMix : ℝ)) * (a ^ 3 * σ ^ 2 / μ) := by
      have hc_nn : 0 ≤ (avgDelay τ T + 1) * Real.log ((N : ℝ) * (T : ℝ)) := by positivity
      have hLτ : 1 ≤ L ^ 2 * (τMix : ℝ) := one_le_mul_of_one_le_of_one_le hL_sq_ge1 hτ_ge1
      have hpos : 0 ≤ a ^ 3 * σ ^ 2 / μ := by positivity
      have h1' : 16 + 64 * ((avgDelay τ T + 1) * Real.log ((N : ℝ) * (T : ℝ))) ≤
          (2302 + 9208 * ((avgDelay τ T + 1) * Real.log ((N : ℝ) * (T : ℝ)))) * 1 := by
        linarith only [hc_nn]
      have h2' : (2302 + 9208 * ((avgDelay τ T + 1) * Real.log ((N : ℝ) * (T : ℝ)))) * 1 ≤
          (2302 + 9208 * ((avgDelay τ T + 1) * Real.log ((N : ℝ) * (T : ℝ)))) *
            (12 * (L ^ 2 * (τMix : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith only [hLτ]) (by linarith only [hc_nn])
      have h3' := mul_le_mul_of_nonneg_right (le_trans h1' h2') hpos
      linarith only [h3']
    have hring : (2302 + 9208 * (avgDelay τ T + 1) * Real.log ((N : ℝ) * (T : ℝ))) *
        a * (τMix : ℝ) * (12 * L ^ 2 * σ ^ 2 * a ^ 2) / μ =
        (2302 + 9208 * (avgDelay τ T + 1) * Real.log ((N : ℝ) * (T : ℝ))) *
          (12 * L ^ 2 * (τMix : ℝ)) * (a ^ 3 * σ ^ 2 / μ) := by ring
    have hsum : 16 * a ^ 3 * σ ^ 2 / μ +
        64 * (avgDelay τ T + 1) * Real.log ((N : ℝ) * (T : ℝ)) * a ^ 3 * σ ^ 2 / μ =
        (16 + 64 * (avgDelay τ T + 1) * Real.log ((N : ℝ) * (T : ℝ))) * (a ^ 3 * σ ^ 2 / μ) := by
      ring
    linarith only [h1, hcoeff, hring, hsum]
  have hcombine :
      (2302 + 9208 * (avgDelay τ T + 1) * Real.log ((N : ℝ) * (T : ℝ))) *
        a * (τMix : ℝ) * dasaNoiseConstant L σ a N / μ +
      (2302 + 9208 * (avgDelay τ T + 1) * Real.log ((N : ℝ) * (T : ℝ))) *
        a * (τMix : ℝ) * (12 * L ^ 2 * σ ^ 2 * a ^ 2) / μ =
      (2302 + 9208 * (avgDelay τ T + 1) * Real.log ((N : ℝ) * (T : ℝ))) *
        a * (τMix : ℝ) * (dasaNoiseConstant L σ a N + 12 * L ^ 2 * σ ^ 2 * a ^ 2) / μ := by
    ring
  have hexp_term : Real.exp (-(a * μ * (T : ℝ)) / (8 * (avgDelay τ T + 1))) * σ ^ 2 =
      σ ^ 2 / ((N : ℝ) * (T : ℝ)) := by
    rw [hexp_eq]; ring
  calc
    _ ≤ Real.exp (-(a * μ * (T : ℝ)) / (8 * (avgDelay τ T + 1))) * σ ^ 2 +
          2302 * a * (τMix : ℝ) * dasaNoiseConstant L σ a N / μ +
          1151 * a ^ 2 * (T : ℝ) * (τMix : ℝ) * dasaNoiseConstant L σ a N +
          16 * a ^ 3 * σ ^ 2 / μ +
          8 * a ^ 4 * (T : ℝ) * σ ^ 2 := hconv
    _ ≤ σ ^ 2 / ((N : ℝ) * (T : ℝ)) +
          (2302 + 9208 * (avgDelay τ T + 1) * Real.log ((N : ℝ) * (T : ℝ))) *
            a * (τMix : ℝ) *
            (dasaNoiseConstant L σ a N + 12 * L ^ 2 * σ ^ 2 * a ^ 2) / μ := by
          linarith only [hexp_term, hnoise_comb, htail_comb, hcombine]
    _ ≤ σ ^ 2 / ((N : ℝ) * (T : ℝ)) +
          (2302 + 9208 * (avgDelay τ T + 1) * Real.log ((N : ℝ) * (T : ℝ))) *
            a * (τMix : ℝ) *
            (48 * L ^ 2 * σ ^ 2 / (N : ℝ) +
              24 * L ^ 2 * σ ^ 2 * (3 * a ^ 2 + a ^ 2 / (N : ℝ))) / μ := by
          gcongr

end Papers.arxiv_2403_17247
