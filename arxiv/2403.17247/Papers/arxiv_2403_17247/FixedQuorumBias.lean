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
public import Papers.arxiv_2403_17247.FixedQuorumDrift

/-!
# Fixed-Quorum Stochastic-Markov Bias Bound (`\label{lemma:psik}`)

Propagates the $1/N$ multi-agent variance-reduction factor in `dasaNoiseConstant`
($D = \frac{48 L^2 \sigma^2}{N} + 48 \alpha^4 \sigma^2 + 12 L^2 \epsilon^2$) through Lemma 5
(`bound_psi_k_fixed_quorum_weighted`) when the active quorum $\mathcal{I}_m = S_m$ is almost
surely deterministic for $m \le k$.

## Main declarations

* `Papers.«arxiv-2403.17247».bound_psi_k_fixed_quorum_weighted`: weighted Lemma 5
  (`\label{lemma:psik}`) with $1/N$-deflated noise constant `dasaNoiseConstant L σ α N`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped InnerProductSpace

namespace Papers.arxiv_2403_17247

private structure FixedQuorumWActProps {Ω : Type*} (mΩ : MeasurableSpace Ω) (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (k N : ℕ) (S : Finset (Fin N)) (wAct : Ω → ℝ) : Prop where
  hS_card : S.card = dasaQuota N
  hwAct_meas : Measurable[ℱ k] wAct
  hwAct_nonneg : ∀ ω, 0 ≤ wAct ω
  hwAct_le : ∀ ω, wAct ω ≤ 1
  hwAct_aem : AEStronglyMeasurable wAct P
  hwAct_bdd : ∀ᵐ ω ∂P, ‖wAct ω‖ ≤ 1
  hwAct_int : Integrable wAct P
  hwAct_int_le1 : ∫ ω, wAct ω ∂P ≤ 1

private lemma fixed_quorum_wAct_props {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) {α : ℝ}
    (hg_meas : Measurable (Function.uncurry g))
    {o : Fin N → ℤ → Ω → 𝒪} {ℱ : Fin N → Filtration ℕ mΩ}
    (ho_meas : ∀ i (t : ℤ), Measurable[jointFiltration ℱ t.toNat] (o i t))
    (τ : Fin N → ℕ → ℕ) (θ₀ : Ω → E)
    (hθ0_meas : StronglyMeasurable[jointFiltration ℱ 0] θ₀)
    (k : ℕ) (S : Finset (Fin N))
    (hS_k : ∀ᵐ ω ∂P, dasaActiveSet N (stalenessVec
      (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) τ k) = S)
    (w : Ω → ℝ) (hw_meas : Measurable[jointFiltration ℱ k] w)
    (hw_nonneg : ∀ ω, 0 ≤ w ω) (hw_le : ∀ ω, w ω ≤ 1) :
    let θ := fun ω ↦ dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)
    let wAct : Ω → ℝ := fun ω ↦
      if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 then w ω else 0
    FixedQuorumWActProps mΩ P (jointFiltration ℱ) k N S wAct := by
  let θ := fun ω ↦ dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)
  obtain ⟨ω₀, hω₀⟩ := hS_k.exists
  have hS_card : S.card = dasaQuota N := by rw [← hω₀, card_dasaActiveSet hN]
  have hm_k : jointFiltration ℱ k ≤ mΩ := (jointFiltration ℱ).le k
  obtain ⟨hact_set, _⟩ :=
    activeSet_jointFiltration_measurableSet hN hg_meas α ho_meas τ θ₀ hθ0_meas k
  let wAct : Ω → ℝ := fun ω ↦
    if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 then w ω else 0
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
  have hwAct_aem : AEStronglyMeasurable wAct P :=
    (hwAct_meas.mono hm_k le_rfl).aestronglyMeasurable
  have hwAct_bdd : ∀ᵐ ω ∂P, ‖wAct ω‖ ≤ 1 := Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (hwAct_nonneg ω)]; exact hwAct_le ω
  have hwAct_int : Integrable wAct P := Integrable.of_bound hwAct_aem 1 hwAct_bdd
  have hwAct_int_le1 : ∫ ω, wAct ω ∂P ≤ 1 := by
    calc
      ∫ ω, wAct ω ∂P ≤ ∫ _ω : Ω, (1 : ℝ) ∂P := integral_mono hwAct_int (integrable_const _) hwAct_le
      _ = 1 := by simp
  exact ⟨hS_card, hwAct_meas, hwAct_nonneg, hwAct_le, hwAct_aem, hwAct_bdd, hwAct_int,
    hwAct_int_le1⟩

private lemma fixed_quorum_param_bounds {N τMix : ℕ} {L σ : ℝ}
    (hN : 1 ≤ N) (hL_ge1 : 1 ≤ L) (hσ_ge1 : 1 ≤ σ) (hτ : 1 ≤ τMix) :
    0 < L ∧ 1 ≤ L ^ 2 ∧ 1 ≤ σ ^ 2 ∧ (0 : ℝ) < τMix ∧ (1 : ℝ) ≤ τMix ∧ (0 : ℝ) < N :=
  ⟨by linarith, one_le_pow₀ hL_ge1, one_le_pow₀ hσ_ge1,
    Nat.cast_pos.mpr hτ, Nat.one_le_cast.mpr hτ,
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))⟩

private lemma bound_T13_fixed_quorum {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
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
    (hS_all : ∀ m ≤ k, ∃ S : Finset (Fin N), ∀ᵐ ω ∂P,
      dasaActiveSet N (stalenessVec
        (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) τ m) = S)
    (S : Finset (Fin N))
    (hS_k : ∀ᵐ ω ∂P, dasaActiveSet N (stalenessVec
      (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) τ k) = S)
    (w : Ω → ℝ) (hw_meas : Measurable[jointFiltration ℱ k] w)
    (hw_nonneg : ∀ ω, 0 ≤ w ω) (hw_le : ∀ ω, w ω ≤ 1) :
    have θ := fun ω ↦ dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)
    have wAct : Ω → ℝ := fun ω ↦
      if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 then w ω else 0
    have T1 : Fin N → Ω → ℝ := fun i ω ↦
      if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 ∧
        i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then
        ⟪θ ω k - θStar,
          gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) -
            gbar (θ ω ((k : ℤ) - (τ i k : ℤ)))⟫_ℝ else 0
    have T3 : Fin N → Ω → ℝ := fun i ω ↦
      if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 ∧
        i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then
        ⟪θ ω k - θStar,
          g (θ ω ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω) -
            g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
              (o i ((k : ℤ) - (τ i k : ℤ)) ω)⟫_ℝ else 0
    (∀ i ∈ S, Integrable (T1 i) P ∧
      ∫ ω, wAct ω * T1 i ω ∂P ≤
        49 * α * (τMix : ℝ) * L ^ 2 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
          54 * α * (τMix : ℝ) * dasaNoiseConstant L σ α N) ∧
    (∀ i ∈ S, Integrable (T3 i) P ∧
      ∫ ω, wAct ω * T3 i ω ∂P ≤
        49 * α * (τMix : ℝ) * L ^ 2 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
          54 * α * (τMix : ℝ) * dasaNoiseConstant L σ α N) := by
  let θ := fun ω ↦ dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)
  let θ_anchor : Ω → E := fun ω ↦ θ ω (dasaMixAnchor (θ ω) τ τMix k)
  let wAct : Ω → ℝ := fun ω ↦
    if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 then w ω else 0
  obtain ⟨hL, hL_sq_ge1, hσ_sq_ge1, hτ_pos, hτ_ge1, hN_pos⟩ :=
    fixed_quorum_param_bounds hN hL_ge1 hσ_ge1 hτ
  have hD_nonneg : 0 ≤ dasaNoiseConstant L σ α N := dasaNoiseConstant_nonneg L σ α N
  have hα₁ : α ≤ 1 := by
    have : α * 1 ≤ α * (N : ℝ) := mul_le_mul_of_nonneg_left (Nat.one_le_cast.mpr hN) (le_of_lt hα₀)
    linarith
  have ho_meas := ho_jointFiltration_measurable hobs
  have hm_k : jointFiltration ℱ k ≤ mΩ := (jointFiltration ℱ).le k
  obtain ⟨hact_set, hmem_set⟩ :=
    activeSet_jointFiltration_measurableSet hN hg_meas α ho_meas τ θ₀ hθ0_meas k
  obtain ⟨hS_card, hwAct_meas, hwAct_nonneg, hwAct_le, hwAct_aem, hwAct_bdd, hwAct_int,
    hwAct_int_le1⟩ :=
    fixed_quorum_wAct_props P hN g hg_meas ho_meas τ θ₀ hθ0_meas k S hS_k w hw_meas hw_nonneg hw_le
  have hcont_gbar : Continuous gbar :=
    Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / L, div_pos hε hL, fun y hy ↦ by
      rw [dist_eq_norm] at hy ⊢
      exact lt_of_le_of_lt (hlip_gbar y x) ((lt_div_iff₀' hL).mp hy)⟩
  have hint_curr : Integrable (fun ω ↦ iterError (θ ω) θStar k ^ 2) P := by
    simp_rw [iterError_def]
    exact integrable_dasaIterate_sub_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
      τ θ₀ θStar hθ0_meas hroot_norm hinit_norm (k : ℤ)
  have hwAct_stale_i : ∀ i ∈ S, ∀ᵐ ω ∂P, 0 < wAct ω →
      driftError (θ ω) k (τ i k) ≤ dasaThreshold α N := by
    intro i hi
    filter_upwards [hS_k] with ω hSω hwpos
    have hact : dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 := by
      by_contra hne
      have : wAct ω = 0 := ite_eq_right hne
      linarith
    have hst := staleness_le_threshold_of_mem_activeSet hN (θ ω) τ α k hact (by rwa [hSω])
    simpa [stalenessVec_apply, driftError_def, norm_sub_rev] using hst
  let dHat : ℕ := S.sup (fun i ↦ τ i k)
  have hwAct_stale_hat : ∀ᵐ ω ∂P, 0 < wAct ω →
      driftError (θ ω) k dHat ≤ dasaThreshold α N := by
    filter_upwards [hS_k] with ω hSω hwpos
    have hact : dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 := by
      by_contra hne
      have : wAct ω = 0 := ite_eq_right hne
      linarith
    have hneS : S.Nonempty := Finset.card_pos.mp (by rw [hS_card]; exact dasaQuota_pos hN)
    obtain ⟨i₀, hi₀, hsup⟩ := Finset.exists_mem_eq_sup S hneS (fun j ↦ τ j k)
    change driftError (θ ω) k dHat ≤ _
    dsimp [dHat]; rw [hsup]
    have hst := staleness_le_threshold_of_mem_activeSet hN (θ ω) τ α k hact (by rwa [hSω])
    simpa [stalenessVec_apply, driftError_def, norm_sub_rev] using hst
  have hgrp_i : ∀ i ∈ S,
      (∫ ω, wAct ω * driftError (θ ω) ((k : ℤ) - (τ i k : ℤ)) τMix ^ 2 ∂P ≤
        192 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
          (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
          9 * dasaDriftConstant L σ α N τMix) ∧
      (∫ ω, wAct ω * iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2 ∂P ≤
        3 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
          36 * dasaDriftConstant L σ α N τMix + 4 * dasaThreshold α N ^ 2) := by
    intro i hi
    have h := bounds_grouped_fixed_quorum_det P hN g gbar θStar hg hg_meas hroot hobs
      hroot_norm hL_ge1 hα₀ hα₁ hα_small hα_past τ θ₀ hθ0_meas hinit_norm k (τ i k)
      wAct hwAct_meas hwAct_nonneg hwAct_le (hwAct_stale_i i hi) hS_all
    exact ⟨h.1, h.2.2⟩
  have hgrp_hat := bounds_grouped_fixed_quorum_det P hN g gbar θStar hg hg_meas hroot hobs
    hroot_norm hL_ge1 hα₀ hα₁ hα_small hα_past τ θ₀ hθ0_meas hinit_norm k dHat
    wAct hwAct_meas hwAct_nonneg hwAct_le hwAct_stale_hat hS_all
  let θ' : ℤ → Ω → E := fun j ω ↦
    Real.sqrt (wAct ω) • θ ω j + ((1 : ℝ) - Real.sqrt (wAct ω)) • θStar
  have hθ'_sub_star : ∀ j ω, θ' j ω - θStar = Real.sqrt (wAct ω) • (θ ω j - θStar) := by
    intro j ω; dsimp [θ']; rw [sub_smul, one_smul, smul_sub]; abel
  let T1 : Fin N → Ω → ℝ := fun i ω ↦
    if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 ∧
      i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then
      ⟪θ ω k - θStar,
        gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) -
          gbar (θ ω ((k : ℤ) - (τ i k : ℤ)))⟫_ℝ else 0
  let T3 : Fin N → Ω → ℝ := fun i ω ↦
    if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 ∧
      i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then
      ⟪θ ω k - θStar,
        g (θ ω ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω) -
          g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
            (o i ((k : ℤ) - (τ i k : ℤ)) ω)⟫_ℝ else 0
  have hT1_bound : ∀ i ∈ S, Integrable (T1 i) P ∧
      ∫ ω, wAct ω * T1 i ω ∂P ≤
        49 * α * (τMix : ℝ) * L ^ 2 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
          54 * α * (τMix : ℝ) * dasaNoiseConstant L σ α N := by
    intro i hi
    obtain ⟨C₀, _, hB₀⟩ :=
      dasaIterate_norm_sub_bound hN hg (le_of_lt hα₀) o τ θ₀ θStar hroot_norm hinit_norm k
    obtain ⟨C₁, _, hB₁⟩ :=
      dasaIterate_int_norm_le hN hg (le_of_lt hα₀) o τ θ₀ θStar hroot_norm hinit_norm
        ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))
    obtain ⟨C₂, _, hB₂⟩ :=
      dasaIterate_int_norm_le hN hg (le_of_lt hα₀) o τ θ₀ θStar hroot_norm hinit_norm
        ((k : ℤ) - (τ i k : ℤ))
    have hint_T1 : Integrable (T1 i) P := by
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
      have hbase_int : Integrable (fun ω ↦
          ⟪θ ω k - θStar,
            gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) -
              gbar (θ ω ((k : ℤ) - (τ i k : ℤ)))⟫_ℝ) P := by
        refine (memLp_two_of_norm_le (hcur_m.inner hsub_m)
          (C := C₀ * (L * (C₁ + C₂))) fun ω ↦ ?_).integrable one_le_two
        have h1 := le_trans (hlip_gbar _ _)
          (mul_le_mul_of_nonneg_left
            (le_trans (norm_sub_le _ _) (add_le_add (hB₁ ω) (hB₂ ω))) (le_of_lt hL))
        exact le_trans (abs_real_inner_le_norm _ _)
          (mul_le_mul (hB₀ (k : ℤ) ω le_rfl) h1 (norm_nonneg _) (by positivity))
      have hind_eq : T1 i = {ω |
          dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 ∧
            i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k)}.indicator
          (fun ω ↦ ⟪θ ω k - θStar,
            gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) -
              gbar (θ ω ((k : ℤ) - (τ i k : ℤ)))⟫_ℝ) := by
        ext ω; simp [T1, Set.indicator]
      rw [hind_eq]; exact hbase_int.indicator (hm_k _ (hact_set.inter (hmem_set i)))
    refine ⟨hint_T1, ?_⟩
    have hint_drift_i :
        Integrable (fun ω ↦ driftError (θ ω) ((k : ℤ) - (τ i k : ℤ)) τMix ^ 2) P := by
      simp_rw [driftError_def]
      exact integrable_dasaIterate_diff_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
        τ θ₀ θStar hθ0_meas hroot_norm hinit_norm
        ((k : ℤ) - (τ i k : ℤ)) ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))
    have hpt : ∀ ω, wAct ω * T1 i ω ≤
        α * (τMix : ℝ) * L ^ 2 * (wAct ω * iterError (θ ω) θStar k ^ 2) +
          (1 / (4 * α * (τMix : ℝ))) *
            (wAct ω * driftError (θ ω) ((k : ℤ) - (τ i k : ℤ)) τMix ^ 2) := by
      intro ω
      dsimp [T1]
      split_ifs with hc
      · have hy := young_inner_le (θ' k ω - θStar)
          (Real.sqrt (wAct ω) •
            (gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) -
              gbar (θ ω ((k : ℤ) - (τ i k : ℤ)))))
          (c := 2 * α * (τMix : ℝ) * L ^ 2) (by positivity)
        have hinner_eq : wAct ω * ⟪θ ω k - θStar,
            gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) -
              gbar (θ ω ((k : ℤ) - (τ i k : ℤ)))⟫_ℝ =
            ⟪θ' k ω - θStar, Real.sqrt (wAct ω) •
              (gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) -
                gbar (θ ω ((k : ℤ) - (τ i k : ℤ))))⟫_ℝ := by
          rw [hθ'_sub_star, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
            Real.mul_self_sqrt (hwAct_nonneg ω)]
        have hnorm_Δ : ‖Real.sqrt (wAct ω) •
            (gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) -
              gbar (θ ω ((k : ℤ) - (τ i k : ℤ))))‖ ^ 2 ≤
            L ^ 2 * (wAct ω * driftError (θ ω) ((k : ℤ) - (τ i k : ℤ)) τMix ^ 2) := by
          rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
            Real.sq_sqrt (hwAct_nonneg ω), driftError_def, norm_sub_rev]
          have hl := hlip_gbar (θ ω ((k : ℤ) - (τ i k : ℤ)))
            (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hl 2
          nlinarith [hwAct_nonneg ω]
        have herr_w : ‖θ' k ω - θStar‖ ^ 2 = wAct ω * iterError (θ ω) θStar k ^ 2 := by
          rw [hθ'_sub_star, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
            Real.sq_sqrt (hwAct_nonneg ω), iterError_def]
        rw [← hinner_eq, herr_w] at hy
        have hdiv : ‖Real.sqrt (wAct ω) •
            (gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) -
              gbar (θ ω ((k : ℤ) - (τ i k : ℤ))))‖ ^ 2 / (2 * α * (τMix : ℝ) * L ^ 2) ≤
            (1 / (2 * α * (τMix : ℝ))) *
              (wAct ω * driftError (θ ω) ((k : ℤ) - (τ i k : ℤ)) τMix ^ 2) := by
          calc
            _ ≤ (L ^ 2 * (wAct ω * driftError (θ ω) ((k : ℤ) - (τ i k : ℤ)) τMix ^ 2)) /
                  (2 * α * (τMix : ℝ) * L ^ 2) :=
                div_le_div_of_nonneg_right hnorm_Δ (by positivity)
            _ = _ := by field_simp
        linarith only [hy, hdiv,
          show (1 / 2 : ℝ) *
              (2 * α * (τMix : ℝ) * L ^ 2 * (wAct ω * iterError (θ ω) θStar k ^ 2) +
                (1 / (2 * α * (τMix : ℝ))) *
                  (wAct ω * driftError (θ ω) ((k : ℤ) - (τ i k : ℤ)) τMix ^ 2)) =
            α * (τMix : ℝ) * L ^ 2 * (wAct ω * iterError (θ ω) θStar k ^ 2) +
              (1 / (4 * α * (τMix : ℝ))) *
                (wAct ω * driftError (θ ω) ((k : ℤ) - (τ i k : ℤ)) τMix ^ 2) by ring]
      · simp only [mul_zero]
        have h1 : 0 ≤ α * (τMix : ℝ) * L ^ 2 * (wAct ω * iterError (θ ω) θStar k ^ 2) :=
          mul_nonneg (by positivity) (mul_nonneg (hwAct_nonneg ω) (sq_nonneg _))
        have h2 : 0 ≤ (1 / (4 * α * (τMix : ℝ))) *
            (wAct ω * driftError (θ ω) ((k : ℤ) - (τ i k : ℤ)) τMix ^ 2) :=
          mul_nonneg (by positivity) (mul_nonneg (hwAct_nonneg ω) (sq_nonneg _))
        linarith only [h1, h2]
    calc
      _ ≤ ∫ ω, (α * (τMix : ℝ) * L ^ 2 * (wAct ω * iterError (θ ω) θStar k ^ 2) +
            (1 / (4 * α * (τMix : ℝ))) *
              (wAct ω * driftError (θ ω) ((k : ℤ) - (τ i k : ℤ)) τMix ^ 2)) ∂P :=
          integral_mono (hint_T1.bdd_mul hwAct_aem hwAct_bdd)
            (((hint_curr.bdd_mul hwAct_aem hwAct_bdd).const_mul _).add
              ((hint_drift_i.bdd_mul hwAct_aem hwAct_bdd).const_mul _)) hpt
      _ = α * (τMix : ℝ) * L ^ 2 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
            (1 / (4 * α * (τMix : ℝ))) *
              (∫ ω, wAct ω * driftError (θ ω) ((k : ℤ) - (τ i k : ℤ)) τMix ^ 2 ∂P) := by
          rw [integral_add ((hint_curr.bdd_mul hwAct_aem hwAct_bdd).const_mul _)
            ((hint_drift_i.bdd_mul hwAct_aem hwAct_bdd).const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ α * (τMix : ℝ) * L ^ 2 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
            (1 / (4 * α * (τMix : ℝ))) *
              (192 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
                (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
                9 * dasaDriftConstant L σ α N τMix) := by
          have := (hgrp_i i hi).1; gcongr
      _ = 49 * α * (τMix : ℝ) * L ^ 2 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
            54 * α * (τMix : ℝ) * dasaNoiseConstant L σ α N := by
          rw [dasaDriftConstant_def]; field_simp; ring
  have hT3_bound : ∀ i ∈ S, Integrable (T3 i) P ∧
      ∫ ω, wAct ω * T3 i ω ∂P ≤
        49 * α * (τMix : ℝ) * L ^ 2 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
          54 * α * (τMix : ℝ) * dasaNoiseConstant L σ α N := by
    intro i hi
    obtain ⟨C₀, _, hB₀⟩ :=
      dasaIterate_norm_sub_bound hN hg (le_of_lt hα₀) o τ θ₀ θStar hroot_norm hinit_norm k
    obtain ⟨C₁, _, hB₁⟩ :=
      dasaIterate_int_norm_le hN hg (le_of_lt hα₀) o τ θ₀ θStar hroot_norm hinit_norm
        ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))
    obtain ⟨C₂, _, hB₂⟩ :=
      dasaIterate_int_norm_le hN hg (le_of_lt hα₀) o τ θ₀ θStar hroot_norm hinit_norm
        ((k : ℤ) - (τ i k : ℤ))
    have hint_T3 : Integrable (T3 i) P := by
      have had := Measurable.mono (ho_meas i ((k : ℤ) - (τ i k : ℤ)))
        ((jointFiltration ℱ).le _) le_rfl
      have hm1 := ((dasaIterate_int_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas
        ((k : ℤ) - (τ i k : ℤ))).mono ((jointFiltration ℱ).le _)).measurable
      have hm2 := ((dasaIterate_int_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas
        ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))).mono ((jointFiltration ℱ).le _)).measurable
      have hsub_m : AEStronglyMeasurable
          (fun ω ↦ g (θ ω ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω) -
            g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
              (o i ((k : ℤ) - (τ i k : ℤ)) ω)) P :=
        ((hg_meas.comp (hm1.prodMk had)).sub (hg_meas.comp (hm2.prodMk had))).aestronglyMeasurable
      have hcur_m : AEStronglyMeasurable (fun ω ↦ θ ω k - θStar) P :=
        (((dasaIterate_int_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas (k : ℤ)).sub
          (stronglyMeasurable_const (b := θStar))).mono hm_k).aestronglyMeasurable
      have hbase_int : Integrable (fun ω ↦
          ⟪θ ω k - θStar,
            g (θ ω ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω) -
              g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
                (o i ((k : ℤ) - (τ i k : ℤ)) ω)⟫_ℝ) P := by
        refine (memLp_two_of_norm_le (hcur_m.inner hsub_m)
          (C := C₀ * (L * (C₂ + C₁))) fun ω ↦ ?_).integrable one_le_two
        have h1 := le_trans (hg.lip _ _ (o i ((k : ℤ) - (τ i k : ℤ)) ω))
          (mul_le_mul_of_nonneg_left
            (le_trans (norm_sub_le _ _) (add_le_add (hB₂ ω) (hB₁ ω))) (le_of_lt hL))
        exact le_trans (abs_real_inner_le_norm _ _)
          (mul_le_mul (hB₀ (k : ℤ) ω le_rfl) h1 (norm_nonneg _) (by positivity))
      have hind_eq : T3 i = {ω |
          dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 ∧
            i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k)}.indicator
          (fun ω ↦ ⟪θ ω k - θStar,
            g (θ ω ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω) -
              g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
                (o i ((k : ℤ) - (τ i k : ℤ)) ω)⟫_ℝ) := by
        ext ω; simp [T3, Set.indicator]
      rw [hind_eq]; exact hbase_int.indicator (hm_k _ (hact_set.inter (hmem_set i)))
    refine ⟨hint_T3, ?_⟩
    have hint_drift_i :
        Integrable (fun ω ↦ driftError (θ ω) ((k : ℤ) - (τ i k : ℤ)) τMix ^ 2) P := by
      simp_rw [driftError_def]
      exact integrable_dasaIterate_diff_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
        τ θ₀ θStar hθ0_meas hroot_norm hinit_norm
        ((k : ℤ) - (τ i k : ℤ)) ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))
    have hpt : ∀ ω, wAct ω * T3 i ω ≤
        α * (τMix : ℝ) * L ^ 2 * (wAct ω * iterError (θ ω) θStar k ^ 2) +
          (1 / (4 * α * (τMix : ℝ))) *
            (wAct ω * driftError (θ ω) ((k : ℤ) - (τ i k : ℤ)) τMix ^ 2) := by
      intro ω
      dsimp [T3]
      split_ifs with hc
      · have hy := young_inner_le (θ' k ω - θStar)
          (Real.sqrt (wAct ω) •
            (g (θ ω ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω) -
              g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
                (o i ((k : ℤ) - (τ i k : ℤ)) ω)))
          (c := 2 * α * (τMix : ℝ) * L ^ 2) (by positivity)
        have hinner_eq : wAct ω * ⟪θ ω k - θStar,
            g (θ ω ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω) -
              g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
                (o i ((k : ℤ) - (τ i k : ℤ)) ω)⟫_ℝ =
            ⟪θ' k ω - θStar, Real.sqrt (wAct ω) •
              (g (θ ω ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω) -
                g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
                  (o i ((k : ℤ) - (τ i k : ℤ)) ω))⟫_ℝ := by
          rw [hθ'_sub_star, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
            Real.mul_self_sqrt (hwAct_nonneg ω)]
        have hnorm_Δ : ‖Real.sqrt (wAct ω) •
            (g (θ ω ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω) -
              g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
                (o i ((k : ℤ) - (τ i k : ℤ)) ω))‖ ^ 2 ≤
            L ^ 2 * (wAct ω * driftError (θ ω) ((k : ℤ) - (τ i k : ℤ)) τMix ^ 2) := by
          rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
            Real.sq_sqrt (hwAct_nonneg ω), driftError_def]
          have hl := hg.lip (θ ω ((k : ℤ) - (τ i k : ℤ)))
            (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω)
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hl 2
          calc
            wAct ω * ‖g (θ ω ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω) -
                g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
                  (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ^ 2
              ≤ wAct ω * (L * ‖θ ω ((k : ℤ) - (τ i k : ℤ)) -
                  θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))‖) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq (hwAct_nonneg ω)
            _ = L ^ 2 * (wAct ω * ‖θ ω ((k : ℤ) - (τ i k : ℤ)) -
                  θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))‖ ^ 2) := by ring
        have herr_w : ‖θ' k ω - θStar‖ ^ 2 = wAct ω * iterError (θ ω) θStar k ^ 2 := by
          rw [hθ'_sub_star, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
            Real.sq_sqrt (hwAct_nonneg ω), iterError_def]
        rw [← hinner_eq, herr_w] at hy
        have hdiv : ‖Real.sqrt (wAct ω) •
            (g (θ ω ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω) -
              g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
                (o i ((k : ℤ) - (τ i k : ℤ)) ω))‖ ^ 2 / (2 * α * (τMix : ℝ) * L ^ 2) ≤
            (1 / (2 * α * (τMix : ℝ))) *
              (wAct ω * driftError (θ ω) ((k : ℤ) - (τ i k : ℤ)) τMix ^ 2) := by
          calc
            _ ≤ (L ^ 2 * (wAct ω * driftError (θ ω) ((k : ℤ) - (τ i k : ℤ)) τMix ^ 2)) /
                  (2 * α * (τMix : ℝ) * L ^ 2) :=
                div_le_div_of_nonneg_right hnorm_Δ (by positivity)
            _ = _ := by field_simp
        have hring_y : (1 / 2 : ℝ) * (2 * α * (τMix : ℝ) * L ^ 2 *
            (wAct ω * iterError (θ ω) θStar k ^ 2) +
            (1 / (2 * α * (τMix : ℝ))) *
              (wAct ω * driftError (θ ω) ((k : ℤ) - (τ i k : ℤ)) τMix ^ 2)) =
            α * (τMix : ℝ) * L ^ 2 * (wAct ω * iterError (θ ω) θStar k ^ 2) +
              (1 / (4 * α * (τMix : ℝ))) *
                (wAct ω * driftError (θ ω) ((k : ℤ) - (τ i k : ℤ)) τMix ^ 2) := by ring
        linarith only [hy, hdiv, hring_y]
      · simp only [mul_zero]
        have h1 : 0 ≤ α * (τMix : ℝ) * L ^ 2 * (wAct ω * iterError (θ ω) θStar k ^ 2) :=
          mul_nonneg (by positivity) (mul_nonneg (hwAct_nonneg ω) (sq_nonneg _))
        have h2 : 0 ≤ (1 / (4 * α * (τMix : ℝ))) *
            (wAct ω * driftError (θ ω) ((k : ℤ) - (τ i k : ℤ)) τMix ^ 2) :=
          mul_nonneg (by positivity) (mul_nonneg (hwAct_nonneg ω) (sq_nonneg _))
        linarith
    calc
      _ ≤ ∫ ω, (α * (τMix : ℝ) * L ^ 2 * (wAct ω * iterError (θ ω) θStar k ^ 2) +
            (1 / (4 * α * (τMix : ℝ))) *
              (wAct ω * driftError (θ ω) ((k : ℤ) - (τ i k : ℤ)) τMix ^ 2)) ∂P :=
          integral_mono (hint_T3.bdd_mul hwAct_aem hwAct_bdd)
            (((hint_curr.bdd_mul hwAct_aem hwAct_bdd).const_mul _).add
              ((hint_drift_i.bdd_mul hwAct_aem hwAct_bdd).const_mul _)) hpt
      _ = α * (τMix : ℝ) * L ^ 2 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
            (1 / (4 * α * (τMix : ℝ))) *
              (∫ ω, wAct ω * driftError (θ ω) ((k : ℤ) - (τ i k : ℤ)) τMix ^ 2 ∂P) := by
          rw [integral_add ((hint_curr.bdd_mul hwAct_aem hwAct_bdd).const_mul _)
            ((hint_drift_i.bdd_mul hwAct_aem hwAct_bdd).const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ α * (τMix : ℝ) * L ^ 2 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
            (1 / (4 * α * (τMix : ℝ))) *
              (192 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
                (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
                9 * dasaDriftConstant L σ α N τMix) := by
          have := (hgrp_i i hi).1; gcongr
      _ = 49 * α * (τMix : ℝ) * L ^ 2 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
            54 * α * (τMix : ℝ) * dasaNoiseConstant L σ α N := by
          rw [dasaDriftConstant_def]; field_simp; ring
  exact ⟨hT1_bound, hT3_bound⟩

private lemma bound_T2_fixed_quorum {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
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
    (hS_all : ∀ m ≤ k, ∃ S : Finset (Fin N), ∀ᵐ ω ∂P,
      dasaActiveSet N (stalenessVec
        (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) τ m) = S)
    (S : Finset (Fin N))
    (hS_k : ∀ᵐ ω ∂P, dasaActiveSet N (stalenessVec
      (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) τ k) = S)
    (w : Ω → ℝ) (hw_meas : Measurable[jointFiltration ℱ k] w)
    (hw_nonneg : ∀ ω, 0 ≤ w ω) (hw_le : ∀ ω, w ω ≤ 1)
    (hquorum_meas : IsQuorumAdaptedAtMixWeighted hN g α τMix o ℱ τ θ₀ θStar k w) :
    let θ := fun ω ↦ dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)
    let θ_anchor : Ω → E := fun ω ↦ θ ω (dasaMixAnchor (θ ω) τ τMix k)
    let wAct : Ω → ℝ := fun ω ↦
      if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 then w ω else 0
    let T2 : Fin N → Ω → ℝ := fun i ω ↦
      if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 ∧
        i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then
        -⟪θ_anchor ω - θStar,
          dasaDeltaG g gbar (θ ω) (fun l j ↦ o l j ω) τ τMix k i⟫_ℝ else 0
    ∀ i ∈ S, Integrable (T2 i) P ∧
      ∫ ω, wAct ω * T2 i ω ∂P ≤
        8 * α * L ^ 2 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
          3 * α * dasaNoiseConstant L σ α N + 2 * α ^ 3 * σ ^ 2 := by
  let θ := fun ω ↦ dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)
  let θ_anchor : Ω → E := fun ω ↦ θ ω (dasaMixAnchor (θ ω) τ τMix k)
  let wAct : Ω → ℝ := fun ω ↦
    if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 then w ω else 0
  obtain ⟨hL, hL_sq_ge1, hσ_sq_ge1, hτ_pos, hτ_ge1, hN_pos⟩ :=
    fixed_quorum_param_bounds hN hL_ge1 hσ_ge1 hτ
  have hD_nonneg : 0 ≤ dasaNoiseConstant L σ α N := dasaNoiseConstant_nonneg L σ α N
  have hα₁ : α ≤ 1 := by
    have : α * 1 ≤ α * (N : ℝ) := mul_le_mul_of_nonneg_left (Nat.one_le_cast.mpr hN) (le_of_lt hα₀)
    linarith
  have ho_meas := ho_jointFiltration_measurable hobs
  have hm_k : jointFiltration ℱ k ≤ mΩ := (jointFiltration ℱ).le k
  obtain ⟨hact_set, hmem_set⟩ :=
    activeSet_jointFiltration_measurableSet hN hg_meas α ho_meas τ θ₀ hθ0_meas k
  obtain ⟨hS_card, hwAct_meas, hwAct_nonneg, hwAct_le, hwAct_aem, hwAct_bdd, hwAct_int,
    hwAct_int_le1⟩ :=
    fixed_quorum_wAct_props P hN g hg_meas ho_meas τ θ₀ hθ0_meas k S hS_k w hw_meas hw_nonneg hw_le
  have hcont_gbar : Continuous gbar :=
    Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / L, div_pos hε hL, fun y hy ↦ by
      rw [dist_eq_norm] at hy ⊢
      exact lt_of_le_of_lt (hlip_gbar y x) ((lt_div_iff₀' hL).mp hy)⟩
  have hwAct_stale_i : ∀ i ∈ S, ∀ᵐ ω ∂P, 0 < wAct ω →
      driftError (θ ω) k (τ i k) ≤ dasaThreshold α N := by
    intro i hi
    filter_upwards [hS_k] with ω hSω hwpos
    have hact : dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 := by
      by_contra hne
      have : wAct ω = 0 := ite_eq_right hne
      linarith
    have hst := staleness_le_threshold_of_mem_activeSet hN (θ ω) τ α k hact (by rwa [hSω])
    simpa [stalenessVec_apply, driftError_def, norm_sub_rev] using hst
  let dHat : ℕ := S.sup (fun i ↦ τ i k)
  have hwAct_stale_hat : ∀ᵐ ω ∂P, 0 < wAct ω →
      driftError (θ ω) k dHat ≤ dasaThreshold α N := by
    filter_upwards [hS_k] with ω hSω hwpos
    have hact : dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 := by
      by_contra hne
      have : wAct ω = 0 := ite_eq_right hne
      linarith
    have hneS : S.Nonempty := Finset.card_pos.mp (by rw [hS_card]; exact dasaQuota_pos hN)
    obtain ⟨i₀, hi₀, hsup⟩ := Finset.exists_mem_eq_sup S hneS (fun j ↦ τ j k)
    change driftError (θ ω) k dHat ≤ _
    dsimp [dHat]; rw [hsup]
    have hst := staleness_le_threshold_of_mem_activeSet hN (θ ω) τ α k hact (by rwa [hSω])
    simpa [stalenessVec_apply, driftError_def, norm_sub_rev] using hst
  have hgrp_i : ∀ i ∈ S,
      (∫ ω, wAct ω * driftError (θ ω) ((k : ℤ) - (τ i k : ℤ)) τMix ^ 2 ∂P ≤
        192 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
          (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
          9 * dasaDriftConstant L σ α N τMix) ∧
      (∫ ω, wAct ω * iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2 ∂P ≤
        3 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
          36 * dasaDriftConstant L σ α N τMix + 4 * dasaThreshold α N ^ 2) := by
    intro i hi
    have h := bounds_grouped_fixed_quorum_det P hN g gbar θStar hg hg_meas hroot hobs
      hroot_norm hL_ge1 hα₀ hα₁ hα_small hα_past τ θ₀ hθ0_meas hinit_norm k (τ i k)
      wAct hwAct_meas hwAct_nonneg hwAct_le (hwAct_stale_i i hi) hS_all
    exact ⟨h.1, h.2.2⟩
  have hgrp_hat := bounds_grouped_fixed_quorum_det P hN g gbar θStar hg hg_meas hroot hobs
    hroot_norm hL_ge1 hα₀ hα₁ hα_small hα_past τ θ₀ hθ0_meas hinit_norm k dHat
    wAct hwAct_meas hwAct_nonneg hwAct_le hwAct_stale_hat hS_all
  let T2 : Fin N → Ω → ℝ := fun i ω ↦
    if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 ∧
      i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then
      -⟪θ_anchor ω - θStar,
        dasaDeltaG g gbar (θ ω) (fun l j ↦ o l j ω) τ τMix k i⟫_ℝ else 0
  suffices h : ∀ i ∈ S, Integrable (T2 i) P ∧
      ∫ ω, wAct ω * T2 i ω ∂P ≤
        8 * α * L ^ 2 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
          3 * α * dasaNoiseConstant L σ α N + 2 * α ^ 3 * σ ^ 2 from h
  intro i hi
  obtain ⟨B_anc, hB_anc0, hB_anc⟩ :=
    dasaIterate_norm_sub_bound hN hg (le_of_lt hα₀) o τ θ₀ θStar hroot_norm hinit_norm k
  obtain ⟨B_Θ, _, hB_Θ⟩ :=
    dasaIterate_int_norm_le hN hg (le_of_lt hα₀) o τ θ₀ θStar hroot_norm hinit_norm
      ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))
  have hint_T2 : Integrable (T2 i) P := by
    have had := Measurable.mono (ho_meas i ((k : ℤ) - (τ i k : ℤ)))
      ((jointFiltration ℱ).le _) le_rfl
    have hΘm := ((dasaIterate_int_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas
      ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))).mono ((jointFiltration ℱ).le _)).measurable
    have hΔG_m : AEStronglyMeasurable
        (fun ω ↦ dasaDeltaG g gbar (θ ω) (fun l j ↦ o l j ω) τ τMix k i) P := by
      have heq : (fun ω ↦ dasaDeltaG g gbar (θ ω) (fun l j ↦ o l j ω) τ τMix k i) =
          (fun ω ↦ gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))) -
          (fun ω ↦ g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
            (o i ((k : ℤ) - (τ i k : ℤ)) ω)) := by ext ω; rw [dasaDeltaG_def]; rfl
      rw [heq]
      exact ((hcont_gbar.comp_stronglyMeasurable
        ((dasaIterate_int_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas
          ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))).mono
          ((jointFiltration ℱ).le _))).aestronglyMeasurable).sub
        ((hg_meas.comp (hΘm.prodMk had)).aestronglyMeasurable)
    let τMax : ℕ := Finset.univ.sup (fun j : Fin N ↦ τ j k)
    have hτ_le : ∀ j : Fin N, τ j k ≤ τMax :=
      fun j ↦ Finset.le_sup (f := fun l : Fin N ↦ τ l k) (Finset.mem_univ j)
    have hanc_m : AEStronglyMeasurable (fun ω ↦ θ_anchor ω - θStar) P := by
      have heq : (fun ω ↦ θ_anchor ω) = fun ω ↦
          ∑ d ∈ Finset.range (τMax + 1),
            {ω' | dasaHatDelay (θ ω') τ k = d}.indicator
              (fun ω' ↦ θ ω' ((k : ℤ) - (d : ℤ) - (τMix : ℤ))) ω := by
        ext ω; dsimp [θ_anchor]; rw [dasaMixAnchor_def]
        rw [Finset.sum_eq_single (dasaHatDelay (θ ω) τ k)]
        · simp
        · intro d _ hd
          exact Set.indicator_of_notMem (fun h : dasaHatDelay (θ ω) τ k = d ↦ hd h.symm) _
        · intro hn; exfalso; apply hn
          exact Finset.mem_range.mpr
            (Nat.lt_succ_of_le (dasaHatDelay_le_of_forall (θ ω) τ k τMax hτ_le))
      have hhat_m : Measurable[jointFiltration ℱ k] (fun ω ↦ dasaHatDelay (θ ω) τ k) := by
        have heq2 : (fun ω ↦ dasaHatDelay (θ ω) τ k) =
            fun ω ↦ Finset.univ.sup (fun j : Fin N ↦
              if j ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then τ j k else 0) := by
          ext ω; rw [dasaHatDelay_def]
          refine le_antisymm (Finset.sup_le fun j hj ↦ ?_) (Finset.sup_le fun j _ ↦ ?_)
          · have hite : (if j ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then τ j k else 0) =
                τ j k := ite_eq_left hj
            rw [← hite]
            exact Finset.le_sup
              (f := fun l : Fin N ↦
                if l ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then τ l k else 0)
              (Finset.mem_univ j)
          · by_cases hj : j ∈ dasaActiveSet N (stalenessVec (θ ω) τ k)
            · rw [ite_eq_left hj]
              exact Finset.le_sup (f := fun l : Fin N ↦ τ l k) hj
            · rw [ite_eq_right hj]; exact Nat.zero_le _
        rw [heq2]
        have hsup : ∀ s : Finset (Fin N), Measurable[jointFiltration ℱ k] (fun ω ↦ s.sup (fun j ↦
            if j ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then τ j k else 0)) := by
          intro s; induction s using Finset.induction_on with
          | empty => simp [measurable_const]
          | @insert a s _ ih =>
            simp only [Finset.sup_insert]
            exact (Measurable.ite (hmem_set a) measurable_const measurable_const).sup ih
        exact hsup Finset.univ
      have hanc_m0 : AEStronglyMeasurable (fun ω ↦ θ_anchor ω) P := by
        rw [heq]
        refine Finset.aestronglyMeasurable_fun_sum _ fun d _ ↦ ?_
        exact (((dasaIterate_int_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas
          ((k : ℤ) - (d : ℤ) - (τMix : ℤ))).mono
          ((jointFiltration ℱ).le _)).aestronglyMeasurable).indicator
          (hm_k _ (hhat_m (MeasurableSet.singleton d)))
      exact hanc_m0.sub stronglyMeasurable_const.aestronglyMeasurable
    have hbase_int : Integrable (fun ω ↦
        -⟪θ_anchor ω - θStar,
          dasaDeltaG g gbar (θ ω) (fun l j ↦ o l j ω) τ τMix k i⟫_ℝ) P := by
      refine (memLp_two_of_norm_le (hanc_m.inner hΔG_m).neg
        (C := B_anc * ((‖gbar 0‖ + L * B_Θ) + L * (B_Θ + σ))) fun ω ↦ ?_).integrable one_le_two
      rw [norm_neg]
      have h1 : ‖gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))‖ ≤ ‖gbar 0‖ + L * B_Θ := by
        have hl := hlip_gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) 0
        rw [sub_zero] at hl
        have htri := norm_add_le (gbar 0)
          (gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) - gbar 0)
        rw [add_sub_cancel] at htri
        have hmul := mul_le_mul_of_nonneg_left (hB_Θ ω) (le_of_lt hL)
        linarith
      have h2 : ‖g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
          (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ≤ L * (B_Θ + σ) := by
        have hb := hg.norm_le (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
          (o i ((k : ℤ) - (τ i k : ℤ)) ω)
        have hmul := mul_le_mul_of_nonneg_left (show ‖θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))‖ +
          σ ≤ B_Θ + σ by linarith [hB_Θ ω]) (le_of_lt hL)
        linarith
      have hΔb : ‖dasaDeltaG g gbar (θ ω) (fun l j ↦ o l j ω) τ τMix k i‖ ≤
          (‖gbar 0‖ + L * B_Θ) + L * (B_Θ + σ) := by
        rw [dasaDeltaG_def]; exact le_trans (norm_sub_le _ _) (add_le_add h1 h2)
      have hancb : ‖θ_anchor ω - θStar‖ ≤ B_anc := by
        dsimp [θ_anchor]; rw [dasaMixAnchor_def]; exact hB_anc _ ω (by omega)
      exact le_trans (abs_real_inner_le_norm _ _)
        (mul_le_mul hancb hΔb (norm_nonneg _) (by positivity))
    have hind_eq : T2 i = {ω |
        dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 ∧
          i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k)}.indicator
        (fun ω ↦ -⟪θ_anchor ω - θStar,
          dasaDeltaG g gbar (θ ω) (fun l j ↦ o l j ω) τ τMix k i⟫_ℝ) := by
      ext ω; simp [T2, Set.indicator]
    rw [hind_eq]; exact hbase_int.indicator (hm_k _ (hact_set.inter (hmem_set i)))
  refine ⟨hint_T2, ?_⟩
  let Zi : Ω → E := fun ω ↦
    if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 ∧
      i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then
      w ω • -(θ_anchor ω - θStar)
    else 0
  let tBar : ℕ := ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)).toNat
  have ht_mix : (τMix : ℤ) ≤ ((k : ℤ) - (τ i k : ℤ)) - (tBar : ℤ) ∨
      (((k : ℤ) - (τ i k : ℤ)) < (τMix : ℤ) ∧ tBar = 0) := by
    by_cases hle : (τMix : ℤ) ≤ (k : ℤ) - (τ i k : ℤ)
    · exact Or.inl (by dsimp [tBar]; omega)
    · exact Or.inr ⟨by omega, by dsimp [tBar]; omega⟩
  have hZi_meas : StronglyMeasurable[jointFiltration ℱ tBar] Zi := hquorum_meas i
  have hZi_bdd : ∀ ω, ‖Zi ω‖ ≤ B_anc := by
    intro ω
    dsimp [Zi, θ_anchor, θ]
    rw [dasaMixAnchor_def]
    split_ifs
    · rw [norm_smul, norm_neg, Real.norm_of_nonneg (hw_nonneg ω)]
      have hb := hB_anc ((k : ℤ) - (dasaHatDelay (θ ω) τ k : ℤ) - (τMix : ℤ)) ω (by omega)
      calc
        w ω * ‖dasaIterate hN g α (fun l j ↦ o l j ω) τ (θ₀ ω)
            ((k : ℤ) - (dasaHatDelay (dasaIterate hN g α (fun l j ↦ o l j ω) τ (θ₀ ω)) τ k : ℤ) -
              (τMix : ℤ)) - θStar‖
            ≤ 1 * B_anc := mul_le_mul (hw_le ω) hb (norm_nonneg _) zero_le_one
        _ = B_anc := one_mul B_anc
    · rw [norm_zero]; exact hB_anc0
  let Θi : Ω → E := fun ω ↦ θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))
  have hΘi_meas : StronglyMeasurable[jointFiltration ℱ tBar] Θi := by
    have h := dasaIterate_int_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas
      ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))
    simpa [tBar] using h
  have hinner_raw := integral_inner_deltaG_le hg hg_meas hlip_gbar hobs i
    ((k : ℤ) - (τ i k : ℤ)) tBar ht_mix hZi_meas hZi_bdd hΘi_meas hB_Θ
  have hZi_eq_wAct : Zi = fun ω ↦
      if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 ∧
        i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then
        wAct ω • -(θ_anchor ω - θStar) else 0 := by
    ext ω; dsimp [Zi, wAct]; split_ifs with h1 h2
    · rfl
    · exact False.elim (h2 h1.1)
    · rfl
  let Zi_sqrt : Ω → E := fun ω ↦
    if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 ∧
      i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then
      Real.sqrt (wAct ω) • -(θ_anchor ω - θStar) else 0
  let θ_sub : Ω → E := fun ω ↦ Real.sqrt (wAct ω) • Θi ω
  let B : Ω → ℝ := fun ω ↦ α ^ 2 * (‖θ_sub ω‖ + σ * Real.sqrt (wAct ω))
  have hinner_wAct : ∫ ω, wAct ω * T2 i ω ∂P ≤ ∫ ω, ‖Zi_sqrt ω‖ * B ω ∂P := by
    have heq_l : (fun ω ↦ wAct ω * T2 i ω) =
        fun ω ↦ ⟪Zi ω, dasaDeltaG g gbar (θ ω) (fun l j ↦ o l j ω) τ τMix k i⟫_ℝ := by
      ext ω; dsimp [T2, Zi, wAct]; split_ifs with h1
      · rw [real_inner_smul_left, inner_neg_left]
      · rw [mul_zero, inner_zero_left]
      · rename_i h2; exact False.elim (h1 h2.1)
      · rw [zero_mul, inner_zero_left]
    have heq_r : (fun ω ↦ ‖Zi ω‖ * (α ^ 2 * (‖Θi ω‖ + σ))) =
        fun ω ↦ ‖Zi_sqrt ω‖ * B ω := by
      ext ω; rw [hZi_eq_wAct]; dsimp [Zi_sqrt, B, θ_sub]; split_ifs with h1
      · simp only [norm_smul, norm_neg, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        rw [Real.norm_of_nonneg (hwAct_nonneg ω)]
        calc
          wAct ω * ‖θ_anchor ω - θStar‖ * (α ^ 2 * (‖Θi ω‖ + σ))
              = (Real.sqrt (wAct ω) * Real.sqrt (wAct ω)) * ‖θ_anchor ω - θStar‖ *
                  (α ^ 2 * (‖Θi ω‖ + σ)) := by rw [Real.mul_self_sqrt (hwAct_nonneg ω)]
          _ = Real.sqrt (wAct ω) * ‖θ_anchor ω - θStar‖ *
                (α ^ 2 * (Real.sqrt (wAct ω) * ‖Θi ω‖ + σ * Real.sqrt (wAct ω))) := by ring
      · simp
    rw [heq_l, ← heq_r]
    simp_rw [dasaDeltaG_def]
    exact hinner_raw
  have hB_sq_pt : ∀ ω, B ω ^ 2 ≤
      α ^ 4 * (2 * wAct ω * iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2 +
        8 * σ ^ 2 * wAct ω) := by
    intro ω
    dsimp [B, θ_sub, Θi]
    have hring_t : (k : ℤ) - (τ i k : ℤ) - (τMix : ℤ) = (k : ℤ) - (τMix : ℤ) - (τ i k : ℤ) := by
      ring
    rw [hring_t, iterError_def]
    have htri : ‖Real.sqrt (wAct ω) • θ ω ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ))‖ +
        σ * Real.sqrt (wAct ω) ≤
        ‖Real.sqrt (wAct ω) • θ ω ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) -
          Real.sqrt (wAct ω) • θStar‖ + 2 * σ * Real.sqrt (wAct ω) := by
      have h1 := norm_le_insert'
        (Real.sqrt (wAct ω) • θ ω ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)))
        (Real.sqrt (wAct ω) • θStar)
      have h2 : ‖Real.sqrt (wAct ω) • θStar‖ ≤ σ * Real.sqrt (wAct ω) := by
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        nlinarith [Real.sqrt_nonneg (wAct ω)]
      linarith
    have hsub_n : ‖Real.sqrt (wAct ω) • θ ω ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) -
        Real.sqrt (wAct ω) • θStar‖ ^ 2 =
        wAct ω * ‖θ ω ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) - θStar‖ ^ 2 := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (hwAct_nonneg ω)]
    have hsq_w : (2 * σ * Real.sqrt (wAct ω)) ^ 2 = 4 * σ ^ 2 * wAct ω := by
      calc
        _ = 4 * σ ^ 2 * Real.sqrt (wAct ω) ^ 2 := by ring
        _ = 4 * σ ^ 2 * wAct ω := by rw [Real.sq_sqrt (hwAct_nonneg ω)]
    calc
      _ = α ^ 4 * (‖Real.sqrt (wAct ω) • θ ω ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ))‖ +
            σ * Real.sqrt (wAct ω)) ^ 2 := by ring
      _ ≤ α ^ 4 * (‖Real.sqrt (wAct ω) • θ ω ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) -
            Real.sqrt (wAct ω) • θStar‖ + 2 * σ * Real.sqrt (wAct ω)) ^ 2 := by gcongr
      _ ≤ α ^ 4 * (2 * (‖Real.sqrt (wAct ω) • θ ω ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) -
            Real.sqrt (wAct ω) • θStar‖ ^ 2 + (2 * σ * Real.sqrt (wAct ω)) ^ 2)) := by
          have h2 := norm_add_two_sq_le
            ‖Real.sqrt (wAct ω) • θ ω ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) -
              Real.sqrt (wAct ω) • θStar‖ (2 * σ * Real.sqrt (wAct ω))
          simp only [Real.norm_eq_abs, sq_abs] at h2
          gcongr
      _ = α ^ 4 * (2 * wAct ω * ‖θ ω ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) - θStar‖ ^ 2 +
            8 * σ ^ 2 * wAct ω) := by rw [hsub_n, hsq_w]; ring
  have hZi_sq_ae : (fun ω ↦ ‖Zi_sqrt ω‖ ^ 2) ≤ᵐ[P]
      fun ω ↦ wAct ω * iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (dHat : ℤ)) ^ 2 := by
    filter_upwards [hS_k] with ω hSω
    dsimp [Zi_sqrt]
    split_ifs with hc
    · rw [norm_smul, norm_neg, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (hwAct_nonneg ω)]
      refine mul_le_mul_of_nonneg_left ?_ (hwAct_nonneg ω)
      have hhat_eq : dasaHatDelay (θ ω) τ k = dHat := by
        dsimp [dHat]; rw [dasaHatDelay_def, hSω]
      dsimp [θ_anchor]; rw [dasaMixAnchor_def, hhat_eq, iterError_def]
      have hring : (k : ℤ) - (dHat : ℤ) - (τMix : ℤ) = (k : ℤ) - (τMix : ℤ) - (dHat : ℤ) := by
        ring
      rw [hring]
    · rw [norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (hwAct_nonneg ω) (sq_nonneg _)
  have hZi_sqrt_meas : AEStronglyMeasurable Zi_sqrt P := by
    have hanc_m : AEStronglyMeasurable (fun ω ↦ -(θ_anchor ω - θStar)) P := by
      let τMax : ℕ := Finset.univ.sup (fun j : Fin N ↦ τ j k)
      have hτ_le : ∀ j : Fin N, τ j k ≤ τMax :=
        fun j ↦ Finset.le_sup (f := fun l : Fin N ↦ τ l k) (Finset.mem_univ j)
      have heq : (fun ω ↦ θ_anchor ω) = fun ω ↦
          ∑ d ∈ Finset.range (τMax + 1),
            {ω' | dasaHatDelay (θ ω') τ k = d}.indicator
              (fun ω' ↦ θ ω' ((k : ℤ) - (d : ℤ) - (τMix : ℤ))) ω := by
        ext ω; dsimp [θ_anchor]; rw [dasaMixAnchor_def]
        rw [Finset.sum_eq_single (dasaHatDelay (θ ω) τ k)]
        · simp
        · intro d _ hd
          exact Set.indicator_of_notMem (fun h : dasaHatDelay (θ ω) τ k = d ↦ hd h.symm) _
        · intro hn; exfalso; apply hn
          exact Finset.mem_range.mpr
            (Nat.lt_succ_of_le (dasaHatDelay_le_of_forall (θ ω) τ k τMax hτ_le))
      have hhat_m : Measurable[jointFiltration ℱ k] (fun ω ↦ dasaHatDelay (θ ω) τ k) := by
        have heq2 : (fun ω ↦ dasaHatDelay (θ ω) τ k) =
            fun ω ↦ Finset.univ.sup (fun j : Fin N ↦
              if j ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then τ j k else 0) := by
          ext ω; rw [dasaHatDelay_def]
          refine le_antisymm (Finset.sup_le fun j hj ↦ ?_) (Finset.sup_le fun j _ ↦ ?_)
          · have hite : (if j ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then τ j k else 0) =
                τ j k := ite_eq_left hj
            rw [← hite]
            exact Finset.le_sup
              (f := fun l : Fin N ↦
                if l ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then τ l k else 0)
              (Finset.mem_univ j)
          · by_cases hj : j ∈ dasaActiveSet N (stalenessVec (θ ω) τ k)
            · rw [ite_eq_left hj]
              exact Finset.le_sup (f := fun l : Fin N ↦ τ l k) hj
            · rw [ite_eq_right hj]; exact Nat.zero_le _
        rw [heq2]
        have hsup : ∀ s : Finset (Fin N), Measurable[jointFiltration ℱ k] (fun ω ↦ s.sup (fun j ↦
            if j ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then τ j k else 0)) := by
          intro s; induction s using Finset.induction_on with
          | empty => simp [measurable_const]
          | @insert a s _ ih =>
            simp only [Finset.sup_insert]
            exact (Measurable.ite (hmem_set a) measurable_const measurable_const).sup ih
        exact hsup Finset.univ
      have hanc_m0 : AEStronglyMeasurable (fun ω ↦ θ_anchor ω) P := by
        rw [heq]
        refine Finset.aestronglyMeasurable_fun_sum _ fun d _ ↦ ?_
        exact (((dasaIterate_int_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas
          ((k : ℤ) - (d : ℤ) - (τMix : ℤ))).mono
          ((jointFiltration ℱ).le _)).aestronglyMeasurable).indicator
          (hm_k _ (hhat_m (MeasurableSet.singleton d)))
      exact (hanc_m0.sub stronglyMeasurable_const.aestronglyMeasurable).neg
    have heq : Zi_sqrt = {ω | dasaIndicator hN (dasaThreshold α N)
        (stalenessVec (θ ω) τ k) = 1 ∧
        i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k)}.indicator
        (fun ω ↦ Real.sqrt (wAct ω) • -(θ_anchor ω - θStar)) := by
      ext ω; simp [Zi_sqrt, Set.indicator]
    rw [heq]
    exact ((Real.continuous_sqrt.comp_aestronglyMeasurable hwAct_aem).smul hanc_m).indicator
      (hm_k _ (hact_set.inter (hmem_set i)))
  have hint_Zi_sq : Integrable (fun ω ↦ ‖Zi_sqrt ω‖ ^ 2) P := by
    refine integrable_sq_of_norm_le hZi_sqrt_meas hB_anc0 fun ω ↦ ?_
    dsimp [Zi_sqrt]; split_ifs
    · rw [norm_smul, norm_neg, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hsq_le : Real.sqrt (wAct ω) ≤ 1 :=
        Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith [hwAct_le ω]⟩
      have hb := hB_anc ((k : ℤ) - (dasaHatDelay (θ ω) τ k : ℤ) - (τMix : ℤ)) ω (by omega)
      calc
        _ ≤ 1 * B_anc := mul_le_mul hsq_le hb (norm_nonneg _) zero_le_one
        _ = B_anc := one_mul B_anc
    · rw [norm_zero]; exact hB_anc0
  have hint_sub_i : Integrable
      (fun ω ↦ iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2) P := by
    simp_rw [iterError_def]
    exact integrable_dasaIterate_sub_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
      τ θ₀ θStar hθ0_meas hroot_norm hinit_norm ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ))
  have hint_hat_err : Integrable
      (fun ω ↦ iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (dHat : ℤ)) ^ 2) P := by
    simp_rw [iterError_def]
    exact integrable_dasaIterate_sub_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
      τ θ₀ θStar hθ0_meas hroot_norm hinit_norm ((k : ℤ) - (τMix : ℤ) - (dHat : ℤ))
  have hB_meas : AEStronglyMeasurable B P :=
    (((Real.continuous_sqrt.comp_aestronglyMeasurable hwAct_aem).smul
      ((hΘi_meas.mono ((jointFiltration ℱ).le tBar)).aestronglyMeasurable)).norm.add
      ((Real.continuous_sqrt.comp_aestronglyMeasurable hwAct_aem).const_mul σ)).const_mul _
  have hB_sq_int : Integrable (fun ω ↦ B ω ^ 2) P := by
    refine Integrable.mono'
      (((hint_sub_i.bdd_mul hwAct_aem hwAct_bdd).const_mul (2 * α ^ 4)).add
        (hwAct_int.const_mul (8 * α ^ 4 * σ ^ 2)))
      (hB_meas.pow 2) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    have h := hB_sq_pt ω
    linarith [show 2 * α ^ 4 * (wAct ω * iterError (θ ω) θStar
      ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2) + 8 * α ^ 4 * σ ^ 2 * wAct ω =
      α ^ 4 * (2 * wAct ω * iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2 +
        8 * σ ^ 2 * wAct ω) by ring]
  have hpt_y : ∀ ω, ‖Zi_sqrt ω‖ * B ω ≤ α * ‖Zi_sqrt ω‖ ^ 2 + (1 / (4 * α)) * B ω ^ 2 := by
    intro ω
    have hy := young_inner_le ‖Zi_sqrt ω‖ (B ω) (c := 2 * α) (by positivity)
    have hi_r : ⟪‖Zi_sqrt ω‖, B ω⟫_ℝ = ‖Zi_sqrt ω‖ * B ω := by
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hi_r] at hy; simp only [Real.norm_eq_abs, sq_abs] at hy
    have hr : (1 / 2 : ℝ) * (2 * α * ‖Zi_sqrt ω‖ ^ 2 + B ω ^ 2 / (2 * α)) =
        α * ‖Zi_sqrt ω‖ ^ 2 + (1 / (4 * α)) * B ω ^ 2 := by ring
    linarith
  have hint_prod : Integrable (fun ω ↦ ‖Zi_sqrt ω‖ * B ω) P := by
    refine Integrable.mono' ((hint_Zi_sq.const_mul α).add (hB_sq_int.const_mul (1 / (4 * α))))
      (hZi_sqrt_meas.norm.mul hB_meas) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (by dsimp [B]; positivity))]
    exact hpt_y ω
  have hZi_bound : ∫ ω, ‖Zi_sqrt ω‖ ^ 2 ∂P ≤
      3 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        36 * dasaDriftConstant L σ α N τMix + 4 * dasaThreshold α N ^ 2 := by
    have h1 := integral_mono_ae hint_Zi_sq (hint_hat_err.bdd_mul hwAct_aem hwAct_bdd) hZi_sq_ae
    exact le_trans h1 hgrp_hat.2.2
  have hB_int_le : ∫ ω, B ω ^ 2 ∂P ≤
      2 * α ^ 4 * (3 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        36 * dasaDriftConstant L σ α N τMix + 4 * dasaThreshold α N ^ 2) +
        8 * α ^ 4 * σ ^ 2 := by
    have h1 : ∫ ω, B ω ^ 2 ∂P ≤
        ∫ ω, (2 * α ^ 4 * (wAct ω * iterError (θ ω) θStar
          ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2) + 8 * α ^ 4 * σ ^ 2 * wAct ω) ∂P := by
      refine integral_mono hB_sq_int
        (((hint_sub_i.bdd_mul hwAct_aem hwAct_bdd).const_mul _).add (hwAct_int.const_mul _))
        fun ω ↦ ?_
      have h := hB_sq_pt ω
      linarith [show 2 * α ^ 4 * (wAct ω * iterError (θ ω) θStar
        ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2) + 8 * α ^ 4 * σ ^ 2 * wAct ω =
        α ^ 4 * (2 * wAct ω * iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ)) ^ 2 +
          8 * σ ^ 2 * wAct ω) by ring]
    rw [integral_add ((hint_sub_i.bdd_mul hwAct_aem hwAct_bdd).const_mul _)
      (hwAct_int.const_mul _), integral_const_mul, integral_const_mul] at h1
    have h2 := (hgrp_i i hi).2
    nlinarith [show 0 ≤ 2 * α ^ 4 by positivity, show 0 ≤ 8 * α ^ 4 * σ ^ 2 by positivity]
  have h36B_le : 36 * dasaDriftConstant L σ α N τMix + 4 * dasaThreshold α N ^ 2 ≤
      (3 / 2 : ℝ) * dasaNoiseConstant L σ α N := by
    have hB_le : 36 * dasaDriftConstant L σ α N τMix ≤
        (7 / 6 : ℝ) * dasaNoiseConstant L σ α N := by
      rw [dasaDriftConstant_def]
      have h1 : 36 * (24 * α ^ 2 * (τMix : ℝ) ^ 2) * 1 ≤ 7 / 6 := by
        have h864 : 864 * α ^ 2 * (τMix : ℝ) ^ 2 ≤
            (7 / 6 : ℝ) * (768 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2) := by
          have hpos : 0 ≤ α ^ 2 * (τMix : ℝ) ^ 2 := by positivity
          nlinarith only [hL_sq_ge1, hpos]
        linarith only [h864, hα_small]
      have hm1 := mul_le_mul_of_nonneg_right h1 hD_nonneg
      linarith only [hm1, show 36 * (24 * α ^ 2 * (τMix : ℝ) ^ 2 * dasaNoiseConstant L σ α N) =
        36 * (24 * α ^ 2 * (τMix : ℝ) ^ 2) * 1 * dasaNoiseConstant L σ α N by ring]
    have h4_le : 4 * dasaThreshold α N ^ 2 ≤ (1 / 3 : ℝ) * dasaNoiseConstant L σ α N := by
      rw [dasaNoiseConstant_def]
      have hpos : 0 ≤ 48 * L ^ 2 * σ ^ 2 / (N : ℝ) + 48 * α ^ 4 * σ ^ 2 := by positivity
      have hsq := sq_nonneg (dasaThreshold α N)
      nlinarith only [hL_sq_ge1, hpos, hsq]
    linarith only [hB_le, h4_le]
  have hα_sq_small : 768 * α ^ 2 ≤ 1 := by
    have h1 : 768 * α ^ 2 * 1 ^ 2 * 1 ≤ 768 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 := by gcongr
    linarith only [h1, hα_small]
  have hα3_le : α ^ 3 / 2 ≤ α := by
    have ha2 : α ^ 2 / 2 ≤ 1 := by
      have hsq := sq_nonneg α
      linarith only [hα_sq_small, hsq]
    calc
      α ^ 3 / 2 = α * (α ^ 2 / 2) := by ring
      _ ≤ α * 1 := mul_le_mul_of_nonneg_left ha2 (le_of_lt hα₀)
      _ = α := mul_one α
  have hint_comb : ∫ ω, wAct ω * T2 i ω ∂P ≤
      α * (∫ ω, ‖Zi_sqrt ω‖ ^ 2 ∂P) + (1 / (4 * α)) * (∫ ω, B ω ^ 2 ∂P) := by
    calc
      _ ≤ ∫ ω, ‖Zi_sqrt ω‖ * B ω ∂P := hinner_wAct
      _ ≤ ∫ ω, (α * ‖Zi_sqrt ω‖ ^ 2 + (1 / (4 * α)) * B ω ^ 2) ∂P :=
          integral_mono hint_prod
            ((hint_Zi_sq.const_mul _).add (hB_sq_int.const_mul _)) hpt_y
      _ = α * (∫ ω, ‖Zi_sqrt ω‖ ^ 2 ∂P) + (1 / (4 * α)) * (∫ ω, B ω ^ 2 ∂P) := by
          rw [integral_add (hint_Zi_sq.const_mul _) (hB_sq_int.const_mul _),
            integral_const_mul, integral_const_mul]
  have hcurr_nn : 0 ≤ ∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P :=
    integral_nonneg fun ω ↦ mul_nonneg (hwAct_nonneg ω) (sq_nonneg _)
  have hring_div : (1 / (4 * α)) * (2 * α ^ 4 *
      (3 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        36 * dasaDriftConstant L σ α N τMix + 4 * dasaThreshold α N ^ 2) +
        8 * α ^ 4 * σ ^ 2) =
      (α ^ 3 / 2) * (3 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        36 * dasaDriftConstant L σ α N τMix + 4 * dasaThreshold α N ^ 2) +
        2 * α ^ 3 * σ ^ 2 := by field_simp; ring
  have hterm_a : α * (3 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
      36 * dasaDriftConstant L σ α N τMix + 4 * dasaThreshold α N ^ 2) ≤
      4 * α * L ^ 2 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        (3 / 2 : ℝ) * α * dasaNoiseConstant L σ α N := by
    have hm1 := mul_le_mul_of_nonneg_left h36B_le (le_of_lt hα₀)
    have hpos : 0 ≤ α * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) :=
      mul_nonneg (le_of_lt hα₀) hcurr_nn
    nlinarith only [hm1, hL_sq_ge1, hpos]
  have hterm_b : (α ^ 3 / 2) * (3 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
      36 * dasaDriftConstant L σ α N τMix + 4 * dasaThreshold α N ^ 2) ≤
      4 * α * L ^ 2 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        (3 / 2 : ℝ) * α * dasaNoiseConstant L σ α N := by
    have hnonneg : 0 ≤ 3 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        36 * dasaDriftConstant L σ α N τMix + 4 * dasaThreshold α N ^ 2 := by
      have := dasaDriftConstant_nonneg L σ α N τMix; positivity
    have h1 := mul_le_mul_of_nonneg_right hα3_le hnonneg
    linarith only [h1, hterm_a]
  have hzi_mul := mul_le_mul_of_nonneg_left hZi_bound (le_of_lt hα₀)
  have hb_pos : 0 ≤ 1 / (4 * α) := by positivity
  have hb_mul : (1 / (4 * α)) * (∫ ω, B ω ^ 2 ∂P) ≤
      (1 / (4 * α)) * (2 * α ^ 4 * (3 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        36 * dasaDriftConstant L σ α N τMix + 4 * dasaThreshold α N ^ 2) +
        8 * α ^ 4 * σ ^ 2) :=
    mul_le_mul_of_nonneg_left hB_int_le hb_pos
  linarith only [hint_comb, hzi_mul, hb_mul, hring_div, hterm_a, hterm_b]

/-- Weighted Lemma 5 (`\label{lemma:psik}`, eq. 20) under a fixed active quorum: when
$\mathcal{I}_m = S_m$ almost surely for $m \le k$,
$\mathbb{E}[w \mathcal{X}_k \psi_k] \le 469 \alpha \tau_{\mathrm{mix}} L^2
\mathbb{E}[w \delta_k^2] + 575 \alpha \tau_{\mathrm{mix}} D + 4 \alpha^3 \sigma^2$,
where $D = \frac{48 L^2 \sigma^2}{N} + 48 \alpha^4 \sigma^2 + 12 L^2 \epsilon^2$ incorporates the
$1/N$ multi-agent variance-reduction factor. -/
theorem bound_psi_k_fixed_quorum_weighted {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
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
    (hS_all : ∀ m ≤ k, ∃ S : Finset (Fin N), ∀ᵐ ω ∂P,
      dasaActiveSet N (stalenessVec
        (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) τ m) = S)
    (w : Ω → ℝ) (hw_meas : Measurable[jointFiltration ℱ k] w)
    (hw_nonneg : ∀ ω, 0 ≤ w ω) (hw_le : ∀ ω, w ω ≤ 1)
    (hquorum_meas : IsQuorumAdaptedAtMixWeighted hN g α τMix o ℱ τ θ₀ θStar k w) :
    ∫ ω, w ω * dasaActiveBiasInner hN g gbar α
      (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω))
      (fun i j ↦ o i j ω) τ θStar k ∂P ≤
      469 * α * (τMix : ℝ) * L ^ 2 *
        (∫ ω, w ω * iterError (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) θStar k ^ 2 ∂P) +
        575 * α * (τMix : ℝ) * dasaNoiseConstant L σ α N +
        4 * α ^ 3 * σ ^ 2 := by
  let θ := fun ω ↦ dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)
  let θ_anchor : Ω → E := fun ω ↦ θ ω (dasaMixAnchor (θ ω) τ τMix k)
  let wAct : Ω → ℝ := fun ω ↦
    if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 then w ω else 0
  obtain ⟨S, hS_k⟩ := hS_all k le_rfl
  obtain ⟨hL, hL_sq_ge1, hσ_sq_ge1, hτ_pos, hτ_ge1, hN_pos⟩ :=
    fixed_quorum_param_bounds hN hL_ge1 hσ_ge1 hτ
  have ho_meas := ho_jointFiltration_measurable hobs
  have hm_k : jointFiltration ℱ k ≤ mΩ := (jointFiltration ℱ).le k
  have hw_meas_mΩ : Measurable w := hw_meas.mono hm_k le_rfl
  have hw_aem : AEStronglyMeasurable w P := hw_meas_mΩ.aestronglyMeasurable
  have hw_bdd : ∀ᵐ ω ∂P, ‖w ω‖ ≤ 1 := Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (hw_nonneg ω)]; exact hw_le ω
  obtain ⟨hact_set, _⟩ :=
    activeSet_jointFiltration_measurableSet hN hg_meas α ho_meas τ θ₀ hθ0_meas k
  obtain ⟨hS_card, hwAct_meas, hwAct_nonneg, hwAct_le, hwAct_aem, hwAct_bdd, hwAct_int,
    hwAct_int_le1⟩ :=
    fixed_quorum_wAct_props P hN g hg_meas ho_meas τ θ₀ hθ0_meas k S hS_k w hw_meas hw_nonneg hw_le
  have hint_curr : Integrable (fun ω ↦ iterError (θ ω) θStar k ^ 2) P := by
    simp_rw [iterError_def]
    exact integrable_dasaIterate_sub_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
      τ θ₀ θStar hθ0_meas hroot_norm hinit_norm (k : ℤ)
  have herr_wAct_le : ∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P ≤
      ∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P := by
    refine integral_mono (hint_curr.bdd_mul hwAct_aem hwAct_bdd)
      (hint_curr.bdd_mul hw_aem hw_bdd) fun ω ↦ ?_
    dsimp [wAct]; split_ifs
    · exact le_rfl
    · simp only [zero_mul]; exact mul_nonneg (hw_nonneg ω) (sq_nonneg _)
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
          g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
            (o i ((k : ℤ) - (τ i k : ℤ)) ω)⟫_ℝ else 0
  obtain ⟨hT1_bound, hT3_bound⟩ :=
    bound_T13_fixed_quorum P hN g gbar θStar hg hg_meas hlip_gbar hroot hroot_norm
      hL_ge1 hσ_ge1 hα₀ hαN hτ hα_small hα_past hobs τ θ₀ hθ0_meas hinit_norm k
      hS_all S hS_k w hw_meas hw_nonneg hw_le
  have hT2_bound :=
    bound_T2_fixed_quorum P hN g gbar θStar hg hg_meas hlip_gbar hroot hroot_norm
      hL_ge1 hσ_ge1 hα₀ hαN hτ hα_small hα_past hobs τ θ₀ hθ0_meas hinit_norm k
      hS_all S hS_k w hw_meas hw_nonneg hw_le hquorum_meas
  let Kbar2Act : Ω → ℝ := fun ω ↦
    if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 then
      -⟪θ ω k - θ_anchor ω, ((dasaQuota N : ℝ)⁻¹) •
        ∑ i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k),
          dasaDeltaG g gbar (θ ω) (fun l j ↦ o l j ω) τ τMix k i⟫_ℝ else 0
  have hKbar2_bound := bound_Kbar2Act_fixed_quorum P hN g gbar θStar hg hg_meas hlip_gbar hroot
    hroot_norm hL_ge1 hσ_ge1 hα₀ hαN hτ hα_small hα_past hobs τ θ₀ hθ0_meas hinit_norm k
    hS_all wAct hwAct_meas hwAct_nonneg hwAct_le (fun ω hne ↦ ite_eq_right hne)
  have hK1_const : (L ^ 2 * α ^ 2 / 4 + L ^ 2 * α / (2 * (N : ℝ))) ≤
      α * (τMix : ℝ) * dasaNoiseConstant L σ α N := by
    have hD_ge : 48 * L ^ 2 * σ ^ 2 / (N : ℝ) ≤ dasaNoiseConstant L σ α N := by
      rw [dasaNoiseConstant_def]
      have hpos : 0 ≤ 12 * L ^ 2 * dasaThreshold α N ^ 2 + 48 * α ^ 4 * σ ^ 2 := by positivity
      linarith only [hpos]
    have hα_le_invN : α ≤ (N : ℝ)⁻¹ := by
      rw [← one_div, le_div_iff₀ hN_pos]
      exact hαN
    have h1 : L ^ 2 * α ^ 2 / 4 ≤ L ^ 2 * α / (4 * (N : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left hα_le_invN (show 0 ≤ L ^ 2 * α / 4 by positivity)
      calc
        L ^ 2 * α ^ 2 / 4 = (L ^ 2 * α / 4) * α := by ring
        _ ≤ (L ^ 2 * α / 4) * (N : ℝ)⁻¹ := hm
        _ = L ^ 2 * α / (4 * (N : ℝ)) := by ring
    have h2 : 3 * (L ^ 2 * α / (4 * (N : ℝ))) ≤
        α * (τMix : ℝ) * (48 * L ^ 2 * σ ^ 2 / (N : ℝ)) := by
      have h_ge1 : (1 : ℝ) ≤ (τMix : ℝ) * σ ^ 2 := by nlinarith only [hτ_ge1, hσ_sq_ge1]
      have hm := mul_le_mul_of_nonneg_left h_ge1 (show 0 ≤ 48 * L ^ 2 * α / (N : ℝ) by positivity)
      have hpos : 0 ≤ L ^ 2 * α / (N : ℝ) := by positivity
      linarith only [hm, hpos,
        show 48 * L ^ 2 * α / (N : ℝ) * 1 = 48 * (L ^ 2 * α / (N : ℝ)) by ring,
        show 3 * (L ^ 2 * α / (4 * (N : ℝ))) = (3 / 4 : ℝ) * (L ^ 2 * α / (N : ℝ)) by ring,
        show (48 * L ^ 2 * α / (N : ℝ)) * ((τMix : ℝ) * σ ^ 2) =
          α * (τMix : ℝ) * (48 * L ^ 2 * σ ^ 2 / (N : ℝ)) by ring]
    have h3 : α * (τMix : ℝ) * (48 * L ^ 2 * σ ^ 2 / (N : ℝ)) ≤
        α * (τMix : ℝ) * dasaNoiseConstant L σ α N :=
      mul_le_mul_of_nonneg_left hD_ge (by positivity)
    linarith only [h1, h2, h3,
      show L ^ 2 * α / (2 * (N : ℝ)) = 2 * (L ^ 2 * α / (4 * (N : ℝ))) by ring]
  have hpsi_ae :
      (fun ω ↦ w ω * dasaActiveBiasInner hN g gbar α (θ ω) (fun i j ↦ o i j ω) τ θStar k) ≤ᵐ[P]
      fun ω ↦ α * (τMix : ℝ) * L ^ 2 * (wAct ω * iterError (θ ω) θStar k ^ 2) +
        (L ^ 2 * α ^ 2 / 4 + L ^ 2 * α / (2 * (N : ℝ))) * wAct ω +
        ((dasaQuota N : ℝ)⁻¹) * ∑ i ∈ S, wAct ω * (T1 i ω + T2 i ω + T3 i ω) +
        wAct ω * Kbar2Act ω := by
    filter_upwards [hS_k] with ω hSω
    by_cases hact : dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1
    · have hw_eq : wAct ω = w ω := ite_eq_left hact
      rw [dasaActiveBiasInner_def, ite_eq_left hact, ← hw_eq, dasaBiasInner_def]
      set I := dasaActiveSet N (stalenessVec (θ ω) τ k)
      have hK1 : ⟪dasaAvgActiveDrift gbar (θ ω) τ k - gbar (θ ω k), θ ω k - θStar⟫_ℝ ≤
          α * iterError (θ ω) θStar k ^ 2 + L ^ 2 * α ^ 2 / 4 + L ^ 2 * α / (2 * (N : ℝ)) := by
        have hk1_neg := bound_K1_of_active hN (fun x ↦ -gbar x) (le_of_lt hL) hα₀
          (fun θ₁ θ₂ ↦ by rw [neg_sub_neg, norm_sub_rev]; exact hlip_gbar θ₁ θ₂)
          (θ ω) τ θStar k hact
        have havg_neg : dasaAvgActiveDrift (fun x ↦ -gbar x) (θ ω) τ k =
            -dasaAvgActiveDrift gbar (θ ω) τ k := by
          simp only [dasaAvgActiveDrift_def, Finset.sum_neg_distrib, smul_neg]
        rw [havg_neg, neg_sub_neg] at hk1_neg
        exact hk1_neg
      have hvec_split : dasaDirection hN g α (θ ω) (fun i j ↦ o i j ω) τ k - gbar (θ ω k) =
          (dasaAvgActiveDrift gbar (θ ω) τ k - gbar (θ ω k)) +
          (((dasaQuota N : ℝ)⁻¹) • ∑ i ∈ I,
            (gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) -
              gbar (θ ω ((k : ℤ) - (τ i k : ℤ))))) +
          (-(((dasaQuota N : ℝ)⁻¹) • ∑ i ∈ I,
            dasaDeltaG g gbar (θ ω) (fun i j ↦ o i j ω) τ τMix k i)) +
          (((dasaQuota N : ℝ)⁻¹) • ∑ i ∈ I,
            (g (θ ω ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω) -
              g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
                (o i ((k : ℤ) - (τ i k : ℤ)) ω))) := by
        rw [dasaDirection_of_indicator_eq_one hN g α (θ ω) (fun i j ↦ o i j ω) τ k hact,
          dasaAvgActiveDrift_def]
        dsimp only [I]
        rw [← smul_neg, ← Finset.sum_neg_distrib]
        have hab : ∀ a b c d e : E, (a - b) + c + d + e = (a + c + d + e) - b :=
          fun _ _ _ _ _ ↦ by abel
        rw [hab, ← smul_add, ← smul_add, ← smul_add,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        congr 2
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [dasaDeltaG_def]; abel
      have hinner_split :
          ⟪dasaDirection hN g α (θ ω) (fun i j ↦ o i j ω) τ k - gbar (θ ω k),
            θ ω k - θStar⟫_ℝ =
          ⟪dasaAvgActiveDrift gbar (θ ω) τ k - gbar (θ ω k), θ ω k - θStar⟫_ℝ +
            ((dasaQuota N : ℝ)⁻¹) * ∑ i ∈ S, (T1 i ω + T2 i ω + T3 i ω) + Kbar2Act ω := by
        rw [hvec_split, inner_add_left, inner_add_left, inner_add_left]
        have hI_S : I = S := hSω
        have ht1 : ⟪((dasaQuota N : ℝ)⁻¹) • ∑ i ∈ I,
              (gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) -
                gbar (θ ω ((k : ℤ) - (τ i k : ℤ)))),
              θ ω k - θStar⟫_ℝ = ((dasaQuota N : ℝ)⁻¹) * ∑ i ∈ S, T1 i ω := by
          rw [real_inner_smul_left, sum_inner, hI_S]; congr 1
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          dsimp [T1]
          rw [ite_eq_left ⟨hact, by change i ∈ I; rwa [hSω]⟩]
          exact real_inner_comm _ _
        have ht2 : ⟪-(((dasaQuota N : ℝ)⁻¹) • ∑ i ∈ I,
              dasaDeltaG g gbar (θ ω) (fun i j ↦ o i j ω) τ τMix k i),
              θ ω k - θStar⟫_ℝ =
            ((dasaQuota N : ℝ)⁻¹) * ∑ i ∈ S, T2 i ω + Kbar2Act ω := by
          have hanc_split : θ ω k - θStar = (θ_anchor ω - θStar) + (θ ω k - θ_anchor ω) := by abel
          rw [inner_neg_left, real_inner_smul_left, sum_inner, hI_S]
          have hsum_sp : ∑ i ∈ S,
              ⟪dasaDeltaG g gbar (θ ω) (fun i j ↦ o i j ω) τ τMix k i, θ ω k - θStar⟫_ℝ =
              (∑ i ∈ S, ⟪dasaDeltaG g gbar (θ ω) (fun i j ↦ o i j ω) τ τMix k i,
                θ_anchor ω - θStar⟫_ℝ) +
              (∑ i ∈ S, ⟪dasaDeltaG g gbar (θ ω) (fun i j ↦ o i j ω) τ τMix k i,
                θ ω k - θ_anchor ω⟫_ℝ) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← inner_add_right, ← hanc_split]
          rw [hsum_sp, mul_add]
          have h1' : -(((dasaQuota N : ℝ)⁻¹) * ∑ i ∈ S,
              ⟪dasaDeltaG g gbar (θ ω) (fun i j ↦ o i j ω) τ τMix k i,
                θ_anchor ω - θStar⟫_ℝ) = ((dasaQuota N : ℝ)⁻¹) * ∑ i ∈ S, T2 i ω := by
            rw [← mul_neg, ← Finset.sum_neg_distrib]; congr 1
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            dsimp [T2]
            rw [ite_eq_left ⟨hact, by change i ∈ I; rwa [hSω]⟩]
            congr 1; exact real_inner_comm _ _
          have h2' : -(((dasaQuota N : ℝ)⁻¹) * ∑ i ∈ S,
              ⟪dasaDeltaG g gbar (θ ω) (fun i j ↦ o i j ω) τ τMix k i,
                θ ω k - θ_anchor ω⟫_ℝ) = Kbar2Act ω := by
            dsimp [Kbar2Act]
            have hact_set_eq : dasaActiveSet N (stalenessVec (θ ω) τ k) = S := hSω
            rw [ite_eq_left hact, hact_set_eq, real_inner_comm, real_inner_smul_left, sum_inner]
          linarith only [h1', h2']
        have ht3 : ⟪((dasaQuota N : ℝ)⁻¹) • ∑ i ∈ I,
              (g (θ ω ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω) -
                g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
                  (o i ((k : ℤ) - (τ i k : ℤ)) ω)),
              θ ω k - θStar⟫_ℝ = ((dasaQuota N : ℝ)⁻¹) * ∑ i ∈ S, T3 i ω := by
          rw [real_inner_smul_left, sum_inner, hI_S]; congr 1
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          dsimp [T3]
          rw [ite_eq_left ⟨hact, by change i ∈ I; rwa [hSω]⟩]
          exact real_inner_comm _ _
        have hsum123 : ∑ i ∈ S, (T1 i ω + T2 i ω + T3 i ω) =
            (∑ i ∈ S, T1 i ω) + (∑ i ∈ S, T2 i ω) + (∑ i ∈ S, T3 i ω) := by
          simp only [Finset.sum_add_distrib]
        rw [ht1, ht2, ht3, hsum123]; ring
      have hK1_le : α * iterError (θ ω) θStar k ^ 2 ≤
          α * (τMix : ℝ) * L ^ 2 * iterError (θ ω) θStar k ^ 2 := by
        have h_ge1 : (1 : ℝ) ≤ (τMix : ℝ) * L ^ 2 := by nlinarith only [hτ_ge1, hL_sq_ge1]
        have hm := mul_le_mul_of_nonneg_left h_ge1
          (show 0 ≤ α * iterError (θ ω) θStar k ^ 2 by positivity)
        linarith only [hm,
          show (α * iterError (θ ω) θStar k ^ 2) * ((τMix : ℝ) * L ^ 2) =
            α * (τMix : ℝ) * L ^ 2 * iterError (θ ω) θStar k ^ 2 by ring]
      have hstep_pt : ⟪dasaDirection hN g α (θ ω) (fun i j ↦ o i j ω) τ k - gbar (θ ω k),
          θ ω k - θStar⟫_ℝ ≤
          α * (τMix : ℝ) * L ^ 2 * iterError (θ ω) θStar k ^ 2 +
            (L ^ 2 * α ^ 2 / 4 + L ^ 2 * α / (2 * (N : ℝ))) +
            ((dasaQuota N : ℝ)⁻¹) * ∑ i ∈ S, (T1 i ω + T2 i ω + T3 i ω) + Kbar2Act ω := by
        linarith only [hinner_split, hK1, hK1_le]
      have hmul := mul_le_mul_of_nonneg_left hstep_pt (hwAct_nonneg ω)
      have heq_rhs : wAct ω * (α * (τMix : ℝ) * L ^ 2 * iterError (θ ω) θStar k ^ 2 +
          (L ^ 2 * α ^ 2 / 4 + L ^ 2 * α / (2 * (N : ℝ))) +
          ((dasaQuota N : ℝ)⁻¹) * ∑ i ∈ S, (T1 i ω + T2 i ω + T3 i ω) + Kbar2Act ω) =
          α * (τMix : ℝ) * L ^ 2 * (wAct ω * iterError (θ ω) θStar k ^ 2) +
            (L ^ 2 * α ^ 2 / 4 + L ^ 2 * α / (2 * (N : ℝ))) * wAct ω +
            ((dasaQuota N : ℝ)⁻¹) * ∑ i ∈ S, wAct ω * (T1 i ω + T2 i ω + T3 i ω) +
            wAct ω * Kbar2Act ω := by
        simp_rw [mul_add, Finset.mul_sum]
        exact congrArg₂ (· + ·)
          (congrArg₂ (· + ·) (congrArg₂ (· + ·) (by ring) (by ring))
            (Finset.sum_congr rfl fun _ _ ↦ by ring)) rfl
      linarith only [hmul, heq_rhs]
    · rw [dasaActiveBiasInner_def, ite_eq_right hact, mul_zero]
      have hw0 : wAct ω = 0 := ite_eq_right hact
      rw [hw0]
      simp only [zero_mul, Finset.sum_const_zero, mul_zero, add_zero, le_rfl]
  have hint_psi : Integrable (fun ω ↦
      dasaActiveBiasInner hN g gbar α (θ ω) (fun i j ↦ o i j ω) τ θStar k) P :=
    integrable_dasaActiveBiasInner P hN hg hg_meas hlip_gbar hroot hroot_norm hα₀ o ℱ ho_meas
      τ θ₀ hθ0_meas hinit_norm k
  have h123_int : ∀ i ∈ S, Integrable (fun ω ↦ wAct ω * (T1 i ω + T2 i ω + T3 i ω)) P := by
    intro i hi
    have heq : (fun ω ↦ wAct ω * (T1 i ω + T2 i ω + T3 i ω)) =
        fun ω ↦ wAct ω * T1 i ω + wAct ω * T2 i ω + wAct ω * T3 i ω := by ext ω; ring
    rw [heq]
    exact (((hT1_bound i hi).1.bdd_mul hwAct_aem hwAct_bdd).add
      ((hT2_bound i hi).1.bdd_mul hwAct_aem hwAct_bdd)).add
      ((hT3_bound i hi).1.bdd_mul hwAct_aem hwAct_bdd)
  have hsum_int : ∀ s : Finset (Fin N), s ⊆ S →
      Integrable (fun ω ↦ ∑ i ∈ s, wAct ω * (T1 i ω + T2 i ω + T3 i ω)) P ∧
      ∫ ω, ∑ i ∈ s, wAct ω * (T1 i ω + T2 i ω + T3 i ω) ∂P =
        ∑ i ∈ s, ∫ ω, wAct ω * (T1 i ω + T2 i ω + T3 i ω) ∂P := by
    intro s hs; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have ha_m := h123_int a (hs (Finset.mem_insert_self a s))
      have ih' := ih (Finset.Subset.trans (Finset.subset_insert a s) hs)
      exact ⟨ha_m.add ih'.1, by rw [integral_add ha_m ih'.1, ih'.2]⟩
  have hS_sum_int := hsum_int S Finset.Subset.rfl
  have hS_sum_bound :
      ((dasaQuota N : ℝ)⁻¹) * (∫ ω, ∑ i ∈ S, wAct ω * (T1 i ω + T2 i ω + T3 i ω) ∂P) ≤
        106 * α * (τMix : ℝ) * L ^ 2 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
          112 * α * (τMix : ℝ) * dasaNoiseConstant L σ α N + 2 * α ^ 3 * σ ^ 2 := by
    rw [hS_sum_int.2]
    have h_each : ∀ i ∈ S, ∫ ω, wAct ω * (T1 i ω + T2 i ω + T3 i ω) ∂P ≤
        106 * α * (τMix : ℝ) * L ^ 2 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
          112 * α * (τMix : ℝ) * dasaNoiseConstant L σ α N + 2 * α ^ 3 * σ ^ 2 := by
      intro i hi
      have h1i : Integrable (fun ω ↦ wAct ω * T1 i ω) P :=
        (hT1_bound i hi).1.bdd_mul hwAct_aem hwAct_bdd
      have h2i : Integrable (fun ω ↦ wAct ω * T2 i ω) P :=
        (hT2_bound i hi).1.bdd_mul hwAct_aem hwAct_bdd
      have h3i : Integrable (fun ω ↦ wAct ω * T3 i ω) P :=
        (hT3_bound i hi).1.bdd_mul hwAct_aem hwAct_bdd
      have h12i : Integrable (fun ω ↦ wAct ω * T1 i ω + wAct ω * T2 i ω) P := h1i.add h2i
      have heq : (fun ω ↦ wAct ω * (T1 i ω + T2 i ω + T3 i ω)) =
          fun ω ↦ (wAct ω * T1 i ω + wAct ω * T2 i ω) + wAct ω * T3 i ω := by
        ext ω; ring
      rw [heq, integral_add h12i h3i, integral_add h1i h2i]
      have b1 := (hT1_bound i hi).2
      have b2 := (hT2_bound i hi).2
      have b3 := (hT3_bound i hi).2
      have h2a : 8 * α * L ^ 2 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) ≤
          8 * α * (τMix : ℝ) * L ^ 2 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) := by
        have hnn : 0 ≤ 8 * α * L ^ 2 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) :=
          mul_nonneg (by positivity)
            (integral_nonneg fun ω ↦ mul_nonneg (hwAct_nonneg ω) (sq_nonneg _))
        calc
          _ = (8 * α * L ^ 2 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P)) * 1 := by ring
          _ ≤ (8 * α * L ^ 2 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P)) * (τMix : ℝ) :=
              mul_le_mul_of_nonneg_left hτ_ge1 hnn
          _ = _ := by ring
      have h2b : 3 * α * dasaNoiseConstant L σ α N ≤
          4 * α * (τMix : ℝ) * dasaNoiseConstant L σ α N := by
        have hpos : 0 ≤ α * dasaNoiseConstant L σ α N :=
          mul_nonneg (le_of_lt hα₀) (dasaNoiseConstant_nonneg L σ α N)
        have h1 : 3 * α * dasaNoiseConstant L σ α N ≤
            4 * α * dasaNoiseConstant L σ α N := by
          linarith only [hpos]
        calc
          _ ≤ 4 * α * dasaNoiseConstant L σ α N := h1
          _ = (4 * α * dasaNoiseConstant L σ α N) * 1 := by ring
          _ ≤ (4 * α * dasaNoiseConstant L σ α N) * (τMix : ℝ) :=
              mul_le_mul_of_nonneg_left hτ_ge1 (by linarith only [hpos])
          _ = _ := by ring
      linarith only [b1, b2, b3, h2a, h2b]
    have hM_ne : (dasaQuota N : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := dasaQuota_pos hN; omega)
    calc
      _ ≤ ((dasaQuota N : ℝ)⁻¹) * ∑ _i ∈ S,
            (106 * α * (τMix : ℝ) * L ^ 2 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
              112 * α * (τMix : ℝ) * dasaNoiseConstant L σ α N + 2 * α ^ 3 * σ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum h_each) (by positivity)
      _ = ((dasaQuota N : ℝ)⁻¹ * (S.card : ℝ)) *
            (106 * α * (τMix : ℝ) * L ^ 2 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
              112 * α * (τMix : ℝ) * dasaNoiseConstant L σ α N + 2 * α ^ 3 * σ ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ = 106 * α * (τMix : ℝ) * L ^ 2 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
            112 * α * (τMix : ℝ) * dasaNoiseConstant L σ α N + 2 * α ^ 3 * σ ^ 2 := by
          rw [hS_card, inv_mul_cancel₀ hM_ne, one_mul]
  have hrhs_int : Integrable (fun ω ↦
      α * (τMix : ℝ) * L ^ 2 * (wAct ω * iterError (θ ω) θStar k ^ 2) +
        (L ^ 2 * α ^ 2 / 4 + L ^ 2 * α / (2 * (N : ℝ))) * wAct ω +
        ((dasaQuota N : ℝ)⁻¹) * ∑ i ∈ S, wAct ω * (T1 i ω + T2 i ω + T3 i ω) +
        wAct ω * Kbar2Act ω) P :=
    ((((hint_curr.bdd_mul hwAct_aem hwAct_bdd).const_mul _).add (hwAct_int.const_mul _)).add
      (hS_sum_int.1.const_mul _)).add hKbar2_bound.1
  have h12_int : Integrable (fun ω ↦
      α * (τMix : ℝ) * L ^ 2 * (wAct ω * iterError (θ ω) θStar k ^ 2) +
        (L ^ 2 * α ^ 2 / 4 + L ^ 2 * α / (2 * (N : ℝ))) * wAct ω) P :=
    ((hint_curr.bdd_mul hwAct_aem hwAct_bdd).const_mul _).add (hwAct_int.const_mul _)
  have h123_all_int : Integrable (fun ω ↦
      α * (τMix : ℝ) * L ^ 2 * (wAct ω * iterError (θ ω) θStar k ^ 2) +
        (L ^ 2 * α ^ 2 / 4 + L ^ 2 * α / (2 * (N : ℝ))) * wAct ω +
        ((dasaQuota N : ℝ)⁻¹) * ∑ i ∈ S, wAct ω * (T1 i ω + T2 i ω + T3 i ω)) P :=
    h12_int.add (hS_sum_int.1.const_mul _)
  have hmono_all := integral_mono_ae (hint_psi.bdd_mul hw_aem hw_bdd) hrhs_int hpsi_ae
  rw [integral_add h123_all_int hKbar2_bound.1,
    integral_add h12_int (hS_sum_int.1.const_mul _),
    integral_add ((hint_curr.bdd_mul hwAct_aem hwAct_bdd).const_mul _) (hwAct_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at hmono_all
  have hK1_w := mul_le_mul_of_nonneg_left hwAct_int_le1
    (show 0 ≤ L ^ 2 * α ^ 2 / 4 + L ^ 2 * α / (2 * (N : ℝ)) by positivity)
  have herr_L2 : 363 * α * (τMix : ℝ) * L ^ 2 *
      (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) ≤
      469 * α * (τMix : ℝ) * L ^ 2 *
      (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) := by
    have h1 := mul_le_mul_of_nonneg_left herr_wAct_le
      (show 0 ≤ 363 * α * (τMix : ℝ) * L ^ 2 by positivity)
    have h2 : 0 ≤ α * (τMix : ℝ) * L ^ 2 *
        (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) :=
      mul_nonneg (by positivity)
        (integral_nonneg fun ω ↦ mul_nonneg (hw_nonneg ω) (sq_nonneg _))
    linarith only [h1, h2]
  dsimp only [θ] at herr_L2
  have hD_nn : 0 ≤ α * (τMix : ℝ) * dasaNoiseConstant L σ α N :=
    mul_nonneg (by positivity) (dasaNoiseConstant_nonneg L σ α N)
  have ha3_nn : 0 ≤ α ^ 3 * σ ^ 2 := by positivity
  linarith only [hmono_all, hK1_w, hK1_const, hS_sum_bound, hKbar2_bound.2,
    herr_L2, hD_nn, ha3_nn]

end Papers.arxiv_2403_17247
