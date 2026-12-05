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

/-!
# Mixing-Anchored Bias Bounds ($\bar{K}_1$ and $\bar{K}_2$) for Lemma 5 (`\label{lemma:psik}`)

Proves the weighted and unweighted mixing-anchored components `bound_psi_k_Kbar1_weighted`,
`bound_psi_k_Kbar1`, `bound_psi_k_Kbar2_weighted`, and `bound_psi_k_Kbar2` in the decomposition
of the update-gated stochastic-Markov bias inner product $\mathcal{X}_k \psi_k$
(equations 27–38 of Dal Fabbro et al., `arXiv:2403.17247v1`) for every step $k \in \mathbb{N}$
without assuming $k \ge 2\tau_{\mathrm{mix}} + \tau_{\max}$.

## Main declarations

* `Papers.«arxiv-2403.17247».bound_psi_k_Kbar1_weighted`,
  `Papers.«arxiv-2403.17247».bound_psi_k_Kbar1`: per-agent mixing-anchor inner-product bound
  $\mathbb{E}[w T_{2,i}] \le 8\alpha L^2 \mathbb{E}[w \delta_k^2] + 4\alpha D_{\mathrm{gen}}
  \mathbb{E}[w]$.
* `Papers.«arxiv-2403.17247».bound_psi_k_Kbar2_weighted`,
  `Papers.«arxiv-2403.17247».bound_psi_k_Kbar2`: active-quorum mixing-anchor residual bound
  $\mathbb{E}[w \bar{K}_{2,\mathrm{act}}] \le 256\alpha\tau_{\mathrm{mix}} L^2
  \mathbb{E}[w \delta_k^2] + 350\alpha\tau_{\mathrm{mix}} D_{\mathrm{gen}} \mathbb{E}[w]$.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped InnerProductSpace

namespace Papers.arxiv_2403_17247

private lemma measurable_dasaHatDelay {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {N : ℕ} (hN : 1 ≤ N) {g : E → 𝒪 → E} (hg_meas : Measurable (Function.uncurry g))
    (α : ℝ) {o : Fin N → ℤ → Ω → 𝒪} {ℱ : Fin N → Filtration ℕ mΩ}
    (ho_meas : ∀ i (t : ℤ), Measurable[jointFiltration ℱ t.toNat] (o i t))
    (τ : Fin N → ℕ → ℕ) (θ₀ : Ω → E)
    (hθ0_meas : StronglyMeasurable[jointFiltration ℱ 0] θ₀) (k : ℕ) :
    Measurable[jointFiltration ℱ k] (fun ω ↦
      if dasaIndicator hN (dasaThreshold α N)
          (stalenessVec (dasaIterate hN g α (fun l j ↦ o l j ω) τ (θ₀ ω)) τ k) = 1 then
        dasaHatDelay (dasaIterate hN g α (fun l j ↦ o l j ω) τ (θ₀ ω)) τ k
      else 0) := by
  let θ := fun ω ↦ dasaIterate hN g α (fun l j ↦ o l j ω) τ (θ₀ ω)
  obtain ⟨hact_set, hmem_set⟩ :=
    activeSet_jointFiltration_measurableSet hN hg_meas α ho_meas τ θ₀ hθ0_meas k
  have hsup_meas : ∀ s : Finset (Fin N),
      Measurable[jointFiltration ℱ k] (fun ω ↦ s.sup (fun j : Fin N ↦
        if j ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then τ j k else 0)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [measurable_const]
    | @insert a s _ ih =>
      simp only [Finset.sup_insert]
      exact (Measurable.ite (hmem_set a) measurable_const measurable_const).sup ih
  have heq : (fun ω ↦ dasaHatDelay (θ ω) τ k) =
      fun ω ↦ Finset.univ.sup (fun j : Fin N ↦
        if j ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then τ j k else 0) := by
    ext ω
    rw [dasaHatDelay_def]
    refine le_antisymm (Finset.sup_le fun j hj ↦ ?_) (Finset.sup_le fun j _ ↦ ?_)
    · have hite : (if j ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then τ j k else 0) = τ j k :=
        ite_eq_left hj
      rw [← hite]
      exact Finset.le_sup (f := fun l ↦
        if l ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then τ l k else 0)
        (Finset.mem_univ j)
    · by_cases hj : j ∈ dasaActiveSet N (stalenessVec (θ ω) τ k)
      · rw [ite_eq_left hj]
        exact Finset.le_sup (f := fun l ↦ τ l k) hj
      · rw [ite_eq_right hj]
        exact Nat.zero_le _
  have hhat : Measurable[jointFiltration ℱ k] (fun ω ↦ dasaHatDelay (θ ω) τ k) := by
    rw [heq]
    exact hsup_meas Finset.univ
  exact Measurable.ite hact_set hhat measurable_const

/-- Weighted per-agent mixing-anchor inner-product bound ($\bar{K}_1$ component in Lemma 5,
`\label{lemma:psik}`), holding for every step $k \in \mathbb{N}$ and any measurable weight
$w : \Omega \to [0, 1]$ satisfying `IsQuorumAdaptedAtMixWeighted`. -/
lemma bound_psi_k_Kbar1_weighted {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (gbar : E → E)
    (θStar : E) {L σ α : ℝ} {τMix : ℕ}
    (hg : IsLipschitzNoisyOperator g L σ)
    (hg_meas : Measurable (Function.uncurry g))
    (hlip_gbar : ∀ θ₁ θ₂ : E, ‖gbar θ₁ - gbar θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hroot_norm : ‖θStar‖ ≤ σ)
    (hL_ge1 : 1 ≤ L) (hσ_ge1 : 1 ≤ σ) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hτ : 1 ≤ τMix)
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
    (hquorum_meas : IsQuorumAdaptedAtMixWeighted hN g α τMix o ℱ τ θ₀ θStar k w)
    (i : Fin N) :
    let θ := fun ω ↦ dasaIterate hN g α (fun l j ↦ o l j ω) τ (θ₀ ω)
    let θ_anchor : Ω → E := fun ω ↦ θ ω (dasaMixAnchor (θ ω) τ τMix k)
    let T2 : Ω → ℝ := fun ω ↦
      if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 ∧
        i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then
        w ω * -⟪θ_anchor ω - θStar,
          dasaDeltaG g gbar (θ ω) (fun l j ↦ o l j ω) τ τMix k i⟫_ℝ else 0
    Integrable T2 P ∧
    ∫ ω, T2 ω ∂P ≤
      8 * α * L ^ 2 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        4 * α * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P) := by
  intro θ θ_anchor T2
  let τMax : ℕ := Finset.univ.sup (fun j : Fin N ↦ τ j k)
  have hτ_le : ∀ j : Fin N, τ j k ≤ τMax :=
    fun j ↦ Finset.le_sup (f := fun l : Fin N ↦ τ l k) (Finset.mem_univ j)
  have hL : 0 < L := by linarith
  have ho_meas := ho_jointFiltration_measurable hobs
  have hm_k : jointFiltration ℱ k ≤ mΩ := (jointFiltration ℱ).le k
  have hw_meas_mΩ : Measurable w := hw_meas.mono ((jointFiltration ℱ).le k) le_rfl
  have hw_aem : AEStronglyMeasurable w P := hw_meas_mΩ.aestronglyMeasurable
  have hw_int : Integrable w P :=
    Integrable.of_bound hw_aem 1 (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hw_nonneg ω)]; exact hw_le ω)
  have hw_bdd : ∀ᵐ ω ∂P, ‖w ω‖ ≤ 1 := Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (hw_nonneg ω)]; exact hw_le ω
  obtain ⟨hact_set, hmem_set⟩ :=
    activeSet_jointFiltration_measurableSet hN hg_meas α ho_meas τ θ₀ hθ0_meas k
  have hcont_gbar : Continuous gbar :=
    Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / L, div_pos hε hL, fun y hy ↦ by
      rw [dist_eq_norm] at hy ⊢
      exact lt_of_le_of_lt (hlip_gbar y x) ((lt_div_iff₀' hL).mp hy)⟩
  let τHat : Ω → ℕ := fun ω ↦
    if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 then
      dasaHatDelay (θ ω) τ k
    else 0
  have hτHat_meas : Measurable[jointFiltration ℱ k] τHat :=
    measurable_dasaHatDelay hN hg_meas α ho_meas τ θ₀ hθ0_meas k
  have hτHat_le : ∀ ω, τHat ω ≤ τMax := fun ω ↦ by
    dsimp [τHat]; split_ifs
    · exact dasaHatDelay_le_of_forall (θ ω) τ k τMax hτ_le
    · exact Nat.zero_le _
  have hτHat_stale : ∀ ω, driftError (θ ω) k (τHat ω) ≤ dasaThreshold α N := fun ω ↦ by
    dsimp [τHat]; split_ifs with hact
    · have hne : (dasaActiveSet N (stalenessVec (θ ω) τ k)).Nonempty :=
        Finset.card_pos.mp (by rw [card_dasaActiveSet hN]; exact dasaQuota_pos hN)
      obtain ⟨i₀, hi₀, hsup⟩ :=
        Finset.exists_mem_eq_sup (dasaActiveSet N (stalenessVec (θ ω) τ k)) hne (fun j ↦ τ j k)
      change driftError (θ ω) k (dasaHatDelay (θ ω) τ k) ≤ _
      rw [dasaHatDelay_def, hsup]
      have hst := staleness_le_threshold_of_mem_activeSet hN (θ ω) τ α k hact hi₀
      simpa [stalenessVec_apply, driftError_def, norm_sub_rev] using hst
    · rw [driftError_def]; simp [dasaThreshold_nonneg (le_of_lt hα₀) N]
  have hgrp_hat := bounds_grouped_weighted P hN hg hg_meas hobs hroot_norm hL_ge1 hα₀ hα₁
    hα_small hα_past τ θ₀ hθ0_meas hinit_norm k τMax τHat hτHat_meas hτHat_le hτHat_stale
    w hw_meas hw_nonneg hw_le
  let Zi : Ω → E := fun ω ↦
    if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 ∧
      i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then
      w ω • -(θ_anchor ω - θStar)
    else 0
  have hT2_eq : T2 = fun ω ↦
      ⟪Zi ω, dasaDeltaG g gbar (θ ω) (fun l j ↦ o l j ω) τ τMix k i⟫_ℝ := by
    ext ω; dsimp [T2, Zi]
    split_ifs with h1
    · rw [real_inner_smul_left, inner_neg_left]
    · rw [inner_zero_left]
  let tBar : ℕ := ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)).toNat
  have ht_mix : (τMix : ℤ) ≤ ((k : ℤ) - (τ i k : ℤ)) - (tBar : ℤ) ∨
      (((k : ℤ) - (τ i k : ℤ)) < (τMix : ℤ) ∧ tBar = 0) := by
    by_cases hle : (τMix : ℤ) ≤ (k : ℤ) - (τ i k : ℤ)
    · exact Or.inl (by dsimp [tBar]; omega)
    · exact Or.inr ⟨by omega, by dsimp [tBar]; omega⟩
  have hZi_meas : StronglyMeasurable[jointFiltration ℱ tBar] Zi := hquorum_meas i
  obtain ⟨B_anc, hB_anc0, hB_anc⟩ :=
    dasaIterate_norm_sub_bound hN hg (le_of_lt hα₀) o τ θ₀ θStar hroot_norm hinit_norm k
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
  obtain ⟨B_Θi, hB_Θi0, hB_Θi⟩ :=
    dasaIterate_int_norm_le hN hg (le_of_lt hα₀) o τ θ₀ θStar hroot_norm hinit_norm
      ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))
  have hinner_raw := integral_inner_deltaG_le hg hg_meas hlip_gbar hobs i
    ((k : ℤ) - (τ i k : ℤ)) tBar ht_mix hZi_meas hZi_bdd hΘi_meas hB_Θi
  let τAct : Ω → ℕ := fun ω ↦
    if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 ∧
      i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then τ i k else 0
  let ΘiAct : Ω → E := fun ω ↦ θ ω ((k : ℤ) - (τMix : ℤ) - (τAct ω : ℤ))
  have hτAct_meas : Measurable[jointFiltration ℱ k] τAct :=
    Measurable.ite (hact_set.inter (hmem_set i)) measurable_const measurable_const
  have hτAct_le : ∀ ω, τAct ω ≤ τMax := fun ω ↦ by
    dsimp [τAct]; split_ifs
    · exact hτ_le i
    · exact Nat.zero_le _
  have hτAct_stale : ∀ ω, driftError (θ ω) k (τAct ω) ≤ dasaThreshold α N := fun ω ↦ by
    dsimp [τAct]; split_ifs with h
    · have hst := staleness_le_threshold_of_mem_activeSet hN (θ ω) τ α k h.1 h.2
      simpa [stalenessVec_apply, driftError_def, norm_sub_rev] using hst
    · rw [driftError_def]; simp [dasaThreshold_nonneg (le_of_lt hα₀) N]
  have hgrpi := bounds_grouped_weighted P hN hg hg_meas hobs hroot_norm hL_ge1 hα₀ hα₁
    hα_small hα_past τ θ₀ hθ0_meas hinit_norm k τMax τAct hτAct_meas hτAct_le hτAct_stale
    w hw_meas hw_nonneg hw_le
  let Zi_sqrt : Ω → E := fun ω ↦
    if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 ∧
      i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then
      Real.sqrt (w ω) • -(θ_anchor ω - θStar)
    else 0
  let ΔG_sqrt : Ω → E := fun ω ↦
    Real.sqrt (w ω) • dasaDeltaG g gbar (θ ω) (fun l j ↦ o l j ω) τ τMix k i
  let θ_sub : Ω → E := fun ω ↦ Real.sqrt (w ω) • ΘiAct ω
  have hT2_sqrt_eq : T2 = fun ω ↦ ⟪Zi_sqrt ω, ΔG_sqrt ω⟫_ℝ := by
    ext ω; dsimp [T2, Zi_sqrt, ΔG_sqrt]
    split_ifs
    · rw [real_inner_smul_left, real_inner_smul_right, inner_neg_left, ← mul_assoc,
        Real.mul_self_sqrt (hw_nonneg ω)]
    · rw [inner_zero_left]
  have hinner_le :
      ∫ ω, ⟪Zi_sqrt ω, ΔG_sqrt ω⟫_ℝ ∂P ≤
      ∫ ω, ‖Zi_sqrt ω‖ * (α ^ 2 * (‖θ_sub ω‖ + σ * Real.sqrt (w ω))) ∂P := by
    have heq_lhs :
        (fun ω ↦ ⟪Zi_sqrt ω, ΔG_sqrt ω⟫_ℝ) =
        (fun ω ↦ ⟪Zi ω, gbar (Θi ω) - g (Θi ω) (o i ((k : ℤ) - (τ i k : ℤ)) ω)⟫_ℝ) := by
      ext ω
      rw [← congrFun hT2_sqrt_eq ω, congrFun hT2_eq ω, dasaDeltaG_def]
    have heq_rhs : (fun ω ↦ ‖Zi ω‖ * (α ^ 2 * (‖Θi ω‖ + σ))) =
        (fun ω ↦ ‖Zi_sqrt ω‖ * (α ^ 2 * (‖θ_sub ω‖ + σ * Real.sqrt (w ω)))) := by
      ext ω
      dsimp [Zi, Zi_sqrt, Θi, θ_sub, ΘiAct, τAct]
      split_ifs with h
      · have hring : (k : ℤ) - (τ i k : ℤ) - (τMix : ℤ) =
            (k : ℤ) - (τMix : ℤ) - (τ i k : ℤ) := by ring
        rw [hring, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (hw_nonneg ω),
          Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have hsq : w ω = Real.sqrt (w ω) * Real.sqrt (w ω) :=
          (Real.mul_self_sqrt (hw_nonneg ω)).symm
        calc
          w ω * ‖-(θ_anchor ω - θStar)‖ *
              (α ^ 2 * (‖θ ω ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ))‖ + σ))
              = (Real.sqrt (w ω) * Real.sqrt (w ω)) * ‖-(θ_anchor ω - θStar)‖ *
                  (α ^ 2 * (‖θ ω ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ))‖ + σ)) := by rw [← hsq]
          _ = Real.sqrt (w ω) * ‖-(θ_anchor ω - θStar)‖ *
                (α ^ 2 * (Real.sqrt (w ω) * ‖θ ω ((k : ℤ) - (τMix : ℤ) - (τ i k : ℤ))‖ +
                  σ * Real.sqrt (w ω))) := by ring
      · simp
    rw [heq_lhs, ← heq_rhs]
    exact hinner_raw
  have hZi_sqrt_sq_le : ∀ ω, ‖Zi_sqrt ω‖ ^ 2 ≤
      w ω * iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (τHat ω : ℤ)) ^ 2 := by
    intro ω
    dsimp [Zi_sqrt, θ_anchor, τHat]
    rw [dasaMixAnchor_def]
    split_ifs with hc hact
    · rw [norm_smul, norm_neg, Real.norm_of_nonneg (Real.sqrt_nonneg _), iterError_def]
      have hring : (k : ℤ) - (dasaHatDelay (θ ω) τ k : ℤ) - (τMix : ℤ) =
          (k : ℤ) - (τMix : ℤ) - (dasaHatDelay (θ ω) τ k : ℤ) := by ring
      rw [hring, mul_pow, Real.sq_sqrt (hw_nonneg ω)]
    · exact False.elim (hact hc.1)
    · rw [norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (hw_nonneg ω) (sq_nonneg _)
    · rw [norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (hw_nonneg ω) (sq_nonneg _)
  have hZi_sqrt_meas : AEStronglyMeasurable Zi_sqrt P := by
    let θ_anc2 : Ω → E := fun ω ↦
      if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 then
        θ_anchor ω
      else θ ω k
    have heq_f : Zi_sqrt = {ω | dasaIndicator hN (dasaThreshold α N)
        (stalenessVec (θ ω) τ k) = 1 ∧
        i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k)}.indicator
        (fun ω ↦ Real.sqrt (w ω) • -(θ_anc2 ω - θStar)) := by
      ext ω
      dsimp [Zi_sqrt, θ_anc2, Set.indicator]
      split_ifs with h1 h2
      · rfl
      · exact False.elim (h2 h1.1)
      · rfl
    rw [heq_f]
    have hanc2_m : AEStronglyMeasurable θ_anc2 P := by
      have heq_a : θ_anc2 = fun ω ↦
          ∑ d ∈ Finset.range (τMax + 1),
            {ω' | τHat ω' = d ∧
              dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω') τ k) = 1}.indicator
              (fun ω' ↦ θ ω' ((k : ℤ) - (d : ℤ) - (τMix : ℤ))) ω +
            {ω' | dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω') τ k) ≠ 1}.indicator
              (fun ω' ↦ θ ω' k) ω := by
        ext ω
        dsimp [θ_anc2, θ_anchor, τHat]
        rw [dasaMixAnchor_def]
        by_cases hact : dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1
        · rw [ite_eq_left hact, Set.indicator_of_notMem (by simp [hact]), add_zero,
            Finset.sum_eq_single (dasaHatDelay (θ ω) τ k)]
          · simp [hact]
          · intro d _ hd
            exact Set.indicator_of_notMem (fun h ↦ hd (by simpa [hact] using h.1.symm)) _
          · intro hn; exfalso; apply hn
            exact Finset.mem_range.mpr
              (Nat.lt_succ_of_le (dasaHatDelay_le_of_forall (θ ω) τ k τMax hτ_le))
        · rw [ite_eq_right hact, Set.indicator_of_mem (by simp [hact]), Finset.sum_eq_zero]
          · simp
          · intro d _
            exact Set.indicator_of_notMem (by simp [hact]) _
      rw [heq_a]
      refine (Finset.aestronglyMeasurable_fun_sum _ fun d _ ↦ ?_).add ?_
      · have hset : MeasurableSet[mΩ] {ω' | τHat ω' = d ∧
            dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω') τ k) = 1} :=
          hm_k _ ((hτHat_meas (MeasurableSet.singleton d)).inter hact_set)
        exact (((dasaIterate_int_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas
          ((k : ℤ) - (d : ℤ) - (τMix : ℤ))).mono
          ((jointFiltration ℱ).le _)).aestronglyMeasurable).indicator hset
      · exact (((dasaIterate_int_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas
          (k : ℤ)).mono hm_k).aestronglyMeasurable).indicator (hm_k _ hact_set.compl)
    have hneg_m : AEStronglyMeasurable (fun ω ↦ -(θ_anc2 ω - θStar)) P :=
      (hanc2_m.sub aestronglyMeasurable_const).neg
    exact ((Real.continuous_sqrt.comp_aestronglyMeasurable hw_aem).smul hneg_m).indicator
      (hm_k _ (hact_set.inter (hmem_set i)))
  have hZi_sqrt_bdd : ∀ ω, ‖Zi_sqrt ω‖ ≤ B_anc := by
    intro ω
    dsimp [Zi_sqrt, θ_anchor, θ]
    rw [dasaMixAnchor_def]
    split_ifs
    · rw [norm_smul, norm_neg, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hb := hB_anc ((k : ℤ) - (dasaHatDelay (θ ω) τ k : ℤ) - (τMix : ℤ)) ω (by omega)
      have hsq1 : Real.sqrt (w ω) ≤ 1 := Real.sqrt_le_one.mpr (hw_le ω)
      nlinarith [Real.sqrt_nonneg (w ω), hB_anc0]
    · rw [norm_zero]; exact hB_anc0
  have hint_Zi : Integrable (fun ω ↦ ‖Zi_sqrt ω‖ ^ 2) P :=
    integrable_sq_of_norm_le hZi_sqrt_meas hB_anc0 hZi_sqrt_bdd
  have hΘiAct_meas : AEStronglyMeasurable ΘiAct P := by
    refine StronglyMeasurable.aestronglyMeasurable ?_
    have heq_f : ΘiAct = fun ω ↦
        ∑ d ∈ Finset.range (τMax + 1),
          {ω' | τAct ω' = d}.indicator
            (fun ω' ↦ θ ω' ((k : ℤ) - (τMix : ℤ) - (d : ℤ))) ω := by
      ext ω
      rw [Finset.sum_eq_single (τAct ω)]
      · simp; rfl
      · intro d _ hd
        exact Set.indicator_of_notMem (by simp [Ne.symm hd]) _
      · intro hn; exfalso; apply hn
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hτAct_le ω))
    rw [heq_f]
    refine Finset.stronglyMeasurable_fun_sum _ fun d _ ↦ ?_
    have hset : MeasurableSet[mΩ] {ω' | τAct ω' = d} :=
      hm_k _ (hτAct_meas (MeasurableSet.singleton d))
    exact ((dasaIterate_int_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas
      ((k : ℤ) - (τMix : ℤ) - (d : ℤ))).mono ((jointFiltration ℱ).le _)).indicator hset
  have hint_ΘiAct_sub : Integrable (fun ω ↦ ‖ΘiAct ω - θStar‖ ^ 2) P := by
    refine integrable_piecewise_nat hm_k hτAct_meas hτAct_le
      (fun d ω ↦ ‖θ ω ((k : ℤ) - (τMix : ℤ) - (d : ℤ)) - θStar‖ ^ 2) fun d _ ↦ ?_
    exact integrable_dasaIterate_sub_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
      τ θ₀ θStar hθ0_meas hroot_norm hinit_norm ((k : ℤ) - (τMix : ℤ) - (d : ℤ))
  have hsub_eq : (fun ω ↦ ‖θ_sub ω - Real.sqrt (w ω) • θStar‖ ^ 2) =
      fun ω ↦ w ω * iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (τAct ω : ℤ)) ^ 2 := by
    ext ω
    dsimp [θ_sub, ΘiAct]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (hw_nonneg ω), iterError_def]
  have hint_sub_w : Integrable (fun ω ↦ ‖θ_sub ω - Real.sqrt (w ω) • θStar‖ ^ 2) P := by
    rw [hsub_eq]
    simpa [iterError_def] using hint_ΘiAct_sub.bdd_mul hw_aem hw_bdd
  have hint_Zi_bound : ∫ ω, ‖Zi_sqrt ω‖ ^ 2 ∂P ≤
      3 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        (36 * dasaDriftConstantGeneral L σ α N τMix + 4 * dasaThreshold α N ^ 2) *
          (∫ ω, w ω ∂P) := by
    have hint_base : Integrable (fun ω ↦
        iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (τHat ω : ℤ)) ^ 2) P := by
      refine integrable_piecewise_nat hm_k hτHat_meas hτHat_le
        (fun d ω ↦ iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (d : ℤ)) ^ 2) fun d _ ↦ ?_
      simp_rw [iterError_def]
      exact integrable_dasaIterate_sub_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
        τ θ₀ θStar hθ0_meas hroot_norm hinit_norm ((k : ℤ) - (τMix : ℤ) - (d : ℤ))
    exact le_trans (integral_mono hint_Zi (hint_base.bdd_mul hw_aem hw_bdd) hZi_sqrt_sq_le)
      hgrp_hat.2.2
  have hsub_i_bound : ∫ ω, ‖θ_sub ω - Real.sqrt (w ω) • θStar‖ ^ 2 ∂P ≤
      3 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        (36 * dasaDriftConstantGeneral L σ α N τMix + 4 * dasaThreshold α N ^ 2) *
          (∫ ω, w ω ∂P) := by
    rw [hsub_eq]
    exact hgrpi.2.2
  have hint_T2 : Integrable T2 P := by
    rw [hT2_eq]
    have hΔG_m : AEStronglyMeasurable
        (fun ω ↦ dasaDeltaG g gbar (θ ω) (fun l j ↦ o l j ω) τ τMix k i) P := by
      have heq_f :
          (fun ω ↦ dasaDeltaG g gbar (θ ω) (fun l j ↦ o l j ω) τ τMix k i) =
          (fun ω ↦ gbar (Θi ω)) -
          (fun ω ↦ g (Θi ω) (o i ((k : ℤ) - (τ i k : ℤ)) ω)) := by
        ext ω; rw [dasaDeltaG_def]; rfl
      rw [heq_f]
      have h1 : AEStronglyMeasurable (fun ω ↦ gbar (Θi ω)) P :=
        (hcont_gbar.comp_stronglyMeasurable
          (hΘi_meas.mono ((jointFiltration ℱ).le tBar))).aestronglyMeasurable
      have h2 : AEStronglyMeasurable
          (fun ω ↦ g (Θi ω) (o i ((k : ℤ) - (τ i k : ℤ)) ω)) P := by
        have had := Measurable.mono (ho_meas i ((k : ℤ) - (τ i k : ℤ)))
          ((jointFiltration ℱ).le _) le_rfl
        have hΘm := (hΘi_meas.mono ((jointFiltration ℱ).le tBar)).measurable
        exact (hg_meas.comp (hΘm.prodMk had)).aestronglyMeasurable
      exact h1.sub h2
    have hΔG_bdd : ∀ ω,
        ‖dasaDeltaG g gbar (θ ω) (fun l j ↦ o l j ω) τ τMix k i‖ ≤
          (‖gbar 0‖ + L * B_Θi) + L * (B_Θi + σ) := by
      intro ω
      rw [dasaDeltaG_def]
      have h1 : ‖gbar (Θi ω)‖ ≤ ‖gbar 0‖ + L * B_Θi := by
        have hl := hlip_gbar (Θi ω) 0
        rw [sub_zero] at hl
        have h2 := hB_Θi ω
        calc
          ‖gbar (Θi ω)‖ = ‖gbar 0 + (gbar (Θi ω) - gbar 0)‖ := by abel_nf
          _ ≤ ‖gbar 0‖ + ‖gbar (Θi ω) - gbar 0‖ := norm_add_le _ _
          _ ≤ ‖gbar 0‖ + L * B_Θi := by nlinarith
      have h2 : ‖g (Θi ω) (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ≤ L * (B_Θi + σ) := by
        have h3 := hg.norm_le (Θi ω) (o i ((k : ℤ) - (τ i k : ℤ)) ω)
        have h4 := hB_Θi ω
        nlinarith
      exact le_trans (norm_sub_le _ _) (add_le_add h1 h2)
    refine (memLp_two_of_norm_le
      (((hZi_meas.mono ((jointFiltration ℱ).le tBar)).aestronglyMeasurable).inner hΔG_m)
      (C := B_anc * ((‖gbar 0‖ + L * B_Θi) + L * (B_Θi + σ))) fun ω ↦
        le_trans (abs_real_inner_le_norm _ _)
          (mul_le_mul (hZi_bdd ω) (hΔG_bdd ω) (norm_nonneg _) (by positivity))).integrable
      one_le_two
  refine ⟨hint_T2, ?_⟩
  rw [hT2_sqrt_eq]
  have hθ_sub_meas : AEStronglyMeasurable θ_sub P :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hw_aem).smul hΘiAct_meas
  exact bound_K22_barK1_step P Zi_sqrt θ_sub θStar hL_ge1 hσ_ge1 hα₀ hτ hroot_norm hα_small
    ΔG_sqrt w hw_nonneg hw_aem hw_int
    hinner_le hZi_sqrt_meas hθ_sub_meas hint_Zi hint_sub_w
    (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P)
    (integral_nonneg fun ω ↦ mul_nonneg (hw_nonneg ω) (sq_nonneg _))
    hint_Zi_bound hsub_i_bound

/-- Per-agent mixing-anchor inner-product bound ($\bar{K}_1$ component in Lemma 5,
`\label{lemma:psik}`), holding for every step $k \in \mathbb{N}$. -/
lemma bound_psi_k_Kbar1 {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (gbar : E → E)
    (θStar : E) {L σ α : ℝ} {τMix : ℕ}
    (hg : IsLipschitzNoisyOperator g L σ)
    (hg_meas : Measurable (Function.uncurry g))
    (hlip_gbar : ∀ θ₁ θ₂ : E, ‖gbar θ₁ - gbar θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hroot_norm : ‖θStar‖ ≤ σ)
    (hL_ge1 : 1 ≤ L) (hσ_ge1 : 1 ≤ σ) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hτ : 1 ≤ τMix)
    (hα_small : 768 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 ≤ 1)
    (hα_past : 25 * α * L ^ 2 * (τMix : ℝ) ≤ 1 / 4)
    {o : Fin N → ℤ → Ω → 𝒪} {ℱ : Fin N → Filtration ℕ mΩ} {κ : Fin N → Kernel 𝒪 𝒪}
    [∀ i, IsMarkovKernel (κ i)]
    (hobs : IsDasaMarkovObservations P g gbar o ℱ κ α σ τMix)
    (τ : Fin N → ℕ → ℕ) (θ₀ : Ω → E)
    (hθ0_meas : StronglyMeasurable[jointFiltration ℱ 0] θ₀)
    (hinit_norm : ∀ ω, ‖θ₀ ω‖ ≤ σ)
    (k : ℕ)
    (hquorum_meas : IsQuorumAdaptedAtMix hN g α τMix o ℱ τ θ₀ θStar k)
    (i : Fin N) :
    let θ := fun ω ↦ dasaIterate hN g α (fun l j ↦ o l j ω) τ (θ₀ ω)
    let θ_anchor : Ω → E := fun ω ↦ θ ω (dasaMixAnchor (θ ω) τ τMix k)
    let T2 : Ω → ℝ := fun ω ↦
      if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 ∧
        i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then
        -⟪θ_anchor ω - θStar,
          dasaDeltaG g gbar (θ ω) (fun l j ↦ o l j ω) τ τMix k i⟫_ℝ else 0
    Integrable T2 P ∧
    ∫ ω, T2 ω ∂P ≤
      8 * α * L ^ 2 * (∫ ω, iterError (θ ω) θStar k ^ 2 ∂P) +
        4 * α * dasaNoiseConstantGeneral L σ α N := by
  have hw := bound_psi_k_Kbar1_weighted P hN g gbar θStar hg hg_meas hlip_gbar hroot_norm
    hL_ge1 hσ_ge1 hα₀ hα₁ hτ hα_small hα_past hobs τ θ₀ hθ0_meas hinit_norm k
    (fun _ ↦ 1) measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
    (fun j ↦ by have hj := hquorum_meas j; simpa only [one_smul] using hj) i
  simpa only [one_mul, integral_const, probReal_univ, one_smul, mul_one] using hw

private lemma bound_psi_k_Kbar2_anc_weighted {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (gbar : E → E) {L σ α : ℝ} {τMix : ℕ}
    (hg : IsLipschitzNoisyOperator g L σ)
    (hg_meas : Measurable (Function.uncurry g))
    (θStar : E) (hroot_n : ‖θStar‖ ≤ σ)
    (hL_ge1 : 1 ≤ L) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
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
    (hw_nonneg : ∀ ω, 0 ≤ w ω) (hw_le : ∀ ω, w ω ≤ 1) :
    let θ := fun ω ↦ dasaIterate hN g α (fun l j ↦ o l j ω) τ (θ₀ ω)
    let θ_anc2 : Ω → E := fun ω ↦
      if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 then
        θ ω (dasaMixAnchor (θ ω) τ τMix k)
      else θ ω k
    MemLp (fun ω ↦ θ ω k - θ_anc2 ω) 2 P ∧
    Integrable (fun ω ↦ ‖θ ω k - θ_anc2 ω‖ ^ 2) P ∧
    ∫ ω, w ω * ‖θ ω k - θ_anc2 ω‖ ^ 2 ∂P ≤
      384 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        (18 * dasaDriftConstantGeneral L σ α N τMix + 4 * dasaThreshold α N ^ 2) *
          (∫ ω, w ω ∂P) := by
  intro θ θ_anc2
  let τMax : ℕ := Finset.univ.sup (fun j : Fin N ↦ τ j k)
  have hτ_le : ∀ j : Fin N, τ j k ≤ τMax :=
    fun j ↦ Finset.le_sup (f := fun l : Fin N ↦ τ l k) (Finset.mem_univ j)
  have ho_meas := ho_jointFiltration_measurable hobs
  have hm_k : jointFiltration ℱ k ≤ mΩ := (jointFiltration ℱ).le k
  have hw_meas_mΩ : Measurable w := hw_meas.mono ((jointFiltration ℱ).le k) le_rfl
  have hw_aem : AEStronglyMeasurable w P := hw_meas_mΩ.aestronglyMeasurable
  have hw_bdd : ∀ᵐ ω ∂P, ‖w ω‖ ≤ 1 := Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (hw_nonneg ω)]; exact hw_le ω
  obtain ⟨hact_set, _⟩ :=
    activeSet_jointFiltration_measurableSet hN hg_meas α ho_meas τ θ₀ hθ0_meas k
  let τHat : Ω → ℕ := fun ω ↦
    if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 then
      dasaHatDelay (θ ω) τ k
    else 0
  have hτHat_meas : Measurable[jointFiltration ℱ k] τHat :=
    measurable_dasaHatDelay hN hg_meas α ho_meas τ θ₀ hθ0_meas k
  have hτHat_le : ∀ ω, τHat ω ≤ τMax := fun ω ↦ by
    dsimp [τHat]; split_ifs
    · exact dasaHatDelay_le_of_forall (θ ω) τ k τMax hτ_le
    · exact Nat.zero_le _
  have hτHat_stale : ∀ ω, driftError (θ ω) k (τHat ω) ≤ dasaThreshold α N := fun ω ↦ by
    dsimp [τHat]; split_ifs with hact
    · have hne : (dasaActiveSet N (stalenessVec (θ ω) τ k)).Nonempty :=
        Finset.card_pos.mp (by rw [card_dasaActiveSet hN]; exact dasaQuota_pos hN)
      obtain ⟨i₀, hi₀, hsup⟩ :=
        Finset.exists_mem_eq_sup (dasaActiveSet N (stalenessVec (θ ω) τ k)) hne (fun j ↦ τ j k)
      change driftError (θ ω) k (dasaHatDelay (θ ω) τ k) ≤ _
      rw [dasaHatDelay_def, hsup]
      have hst := staleness_le_threshold_of_mem_activeSet hN (θ ω) τ α k hact hi₀
      simpa [stalenessVec_apply, driftError_def, norm_sub_rev] using hst
    · rw [driftError_def]; simp [dasaThreshold_nonneg (le_of_lt hα₀) N]
  have hgrp_hat := bounds_grouped_weighted P hN hg hg_meas hobs hroot_n hL_ge1 hα₀ hα₁
    hα_small hα_past τ θ₀ hθ0_meas hinit_norm k τMax τHat hτHat_meas hτHat_le hτHat_stale
    w hw_meas hw_nonneg hw_le
  obtain ⟨C₁, _, hB₁⟩ :=
    dasaIterate_int_norm_le hN hg (le_of_lt hα₀) o τ θ₀ θStar hroot_n hinit_norm (k : ℤ)
  obtain ⟨C₂, _, hB₂⟩ :=
    dasaIterate_norm_sub_bound hN hg (le_of_lt hα₀) o τ θ₀ θStar hroot_n hinit_norm k
  have hσ0 : 0 ≤ σ := le_trans zero_le_one hg.sigma_ge_one
  have hm_diff_anc : AEStronglyMeasurable (fun ω ↦ θ ω k - θ_anc2 ω) P := by
    have hm1 : AEStronglyMeasurable (fun ω ↦ θ ω k) P :=
      ((dasaIterate_int_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas
        (k : ℤ)).mono hm_k).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable θ_anc2 P := by
      have heq : θ_anc2 = fun ω ↦
          ∑ d ∈ Finset.range (τMax + 1),
            {ω' | τHat ω' = d ∧
              dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω') τ k) = 1}.indicator
              (fun ω' ↦ θ ω' ((k : ℤ) - (d : ℤ) - (τMix : ℤ))) ω +
            {ω' | dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω') τ k) ≠ 1}.indicator
              (fun ω' ↦ θ ω' k) ω := by
        ext ω
        dsimp [θ_anc2, τHat]
        rw [dasaMixAnchor_def]
        by_cases hact : dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1
        · rw [ite_eq_left hact, Set.indicator_of_notMem (by simp [hact]), add_zero,
            Finset.sum_eq_single (dasaHatDelay (θ ω) τ k)]
          · simp [hact]
          · intro d _ hd
            exact Set.indicator_of_notMem (fun h ↦ hd (by simpa [hact] using h.1.symm)) _
          · intro hn; exfalso; apply hn
            exact Finset.mem_range.mpr
              (Nat.lt_succ_of_le (dasaHatDelay_le_of_forall (θ ω) τ k τMax hτ_le))
        · rw [ite_eq_right hact, Set.indicator_of_mem (by simp [hact]),
            Finset.sum_eq_zero]
          · simp
          · intro d _
            exact Set.indicator_of_notMem (by simp [hact]) _
      rw [heq]
      refine (Finset.aestronglyMeasurable_fun_sum _ fun d _ ↦ ?_).add ?_
      · have hset : MeasurableSet[mΩ] {ω' | τHat ω' = d ∧
            dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω') τ k) = 1} :=
          hm_k _ ((hτHat_meas (MeasurableSet.singleton d)).inter hact_set)
        exact (((dasaIterate_int_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas
          ((k : ℤ) - (d : ℤ) - (τMix : ℤ))).mono
          ((jointFiltration ℱ).le _)).aestronglyMeasurable).indicator hset
      · exact hm1.indicator (hm_k _ hact_set.compl)
    exact hm1.sub hm2
  have hb_diff_anc : ∀ ω, ‖θ ω k - θ_anc2 ω‖ ≤ C₁ + max C₁ (C₂ + σ) := by
    intro ω
    have h1b : ‖θ ω k‖ ≤ C₁ := hB₁ ω
    have h2b : ‖θ_anc2 ω‖ ≤ max C₁ (C₂ + σ) := by
      dsimp [θ_anc2]
      rw [dasaMixAnchor_def]
      split_ifs
      · have hsub := hB₂ ((k : ℤ) - (dasaHatDelay (θ ω) τ k : ℤ) - (τMix : ℤ)) ω (by omega)
        have htri : ‖θ ω ((k : ℤ) - (dasaHatDelay (θ ω) τ k : ℤ) - (τMix : ℤ))‖ ≤ C₂ + σ := by
          calc
            _ = ‖(θ ω _ - θStar) + θStar‖ := by rw [sub_add_cancel]
            _ ≤ ‖θ ω _ - θStar‖ + ‖θStar‖ := norm_add_le _ _
            _ ≤ C₂ + σ := add_le_add hsub hroot_n
        exact le_trans htri (le_max_right _ _)
      · exact le_trans h1b (le_max_left _ _)
    exact le_trans (norm_sub_le _ _) (add_le_add h1b h2b)
  have hint_anc2_sq : Integrable (fun ω ↦ ‖θ ω k - θ_anc2 ω‖ ^ 2) P :=
    integrable_sq_of_norm_le hm_diff_anc (by positivity) hb_diff_anc
  refine ⟨memLp_two_of_norm_le hm_diff_anc hb_diff_anc, hint_anc2_sq, ?_⟩
  have hpt : ∀ ω, w ω * ‖θ ω k - θ_anc2 ω‖ ^ 2 ≤
      w ω * driftError (θ ω) k ((τMix : ℤ) + (τHat ω : ℤ)) ^ 2 := by
    intro ω
    refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg ω)
    dsimp [θ_anc2, τHat]
    rw [dasaMixAnchor_def]
    split_ifs
    · rw [driftError_def]
      have hring : (k : ℤ) - (dasaHatDelay (θ ω) τ k : ℤ) - (τMix : ℤ) =
          (k : ℤ) - ((τMix : ℤ) + (dasaHatDelay (θ ω) τ k : ℤ)) := by ring
      rw [hring]
    · simp [driftError_nonneg]
  have hint_rhs : Integrable
      (fun ω ↦ driftError (θ ω) k ((τMix : ℤ) + (τHat ω : ℤ)) ^ 2) P := by
    refine integrable_piecewise_nat hm_k hτHat_meas hτHat_le
      (fun d ω ↦ driftError (θ ω) k ((τMix : ℤ) + (d : ℤ)) ^ 2) fun d _ ↦ ?_
    simp_rw [driftError_def]
    exact integrable_dasaIterate_diff_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
      τ θ₀ θStar hθ0_meas hroot_n hinit_norm
      (k : ℤ) ((k : ℤ) - ((τMix : ℤ) + (d : ℤ)))
  have h1 := le_trans
    (integral_mono (hint_anc2_sq.bdd_mul hw_aem hw_bdd) (hint_rhs.bdd_mul hw_aem hw_bdd) hpt)
    hgrp_hat.2.1
  have hw_int_nn : 0 ≤ ∫ ω, w ω ∂P := integral_nonneg hw_nonneg
  have hε2 : 0 ≤ 2 * dasaThreshold α N ^ 2 * (∫ ω, w ω ∂P) := by positivity
  linarith [show (18 * dasaDriftConstantGeneral L σ α N τMix + 2 * dasaThreshold α N ^ 2) *
      (∫ ω, w ω ∂P) + 2 * dasaThreshold α N ^ 2 * (∫ ω, w ω ∂P) =
    (18 * dasaDriftConstantGeneral L σ α N τMix + 4 * dasaThreshold α N ^ 2) *
      (∫ ω, w ω ∂P) by ring]

/-- Weighted active-quorum mixing-anchor residual bound ($\bar{K}_2$ component in Lemma 5,
`\label{lemma:psik}`), holding for every step $k \in \mathbb{N}$ and measurable weight
$w : \Omega \to [0, 1]$. -/
lemma bound_psi_k_Kbar2_weighted {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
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
    (hw_nonneg : ∀ ω, 0 ≤ w ω) (hw_le : ∀ ω, w ω ≤ 1) :
    let θ := fun ω ↦ dasaIterate hN g α (fun l j ↦ o l j ω) τ (θ₀ ω)
    let θ_anchor : Ω → E := fun ω ↦ θ ω (dasaMixAnchor (θ ω) τ τMix k)
    let Kbar2Act : Ω → ℝ := fun ω ↦
      if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 then
        -⟪θ ω k - θ_anchor ω, ((dasaQuota N : ℝ)⁻¹) •
          ∑ i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k),
            dasaDeltaG g gbar (θ ω) (fun l j ↦ o l j ω) τ τMix k i⟫_ℝ else 0
    Integrable Kbar2Act P ∧
    ∫ ω, w ω * Kbar2Act ω ∂P ≤
      256 * α * (τMix : ℝ) * L ^ 2 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        350 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P) := by
  intro θ θ_anchor Kbar2Act
  let τMax : ℕ := Finset.univ.sup (fun j : Fin N ↦ τ j k)
  have hτ_le : ∀ j : Fin N, τ j k ≤ τMax :=
    fun j ↦ Finset.le_sup (f := fun l : Fin N ↦ τ l k) (Finset.mem_univ j)
  have hL : 0 < L := by linarith
  have hM_le : (dasaQuota N : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (dasaQuota_le hN)
  have hD_nonneg : 0 ≤ dasaNoiseConstantGeneral L σ α N :=
    dasaNoiseConstantGeneral_nonneg L σ α N
  have hw_meas_mΩ : Measurable w := hw_meas.mono ((jointFiltration ℱ).le k) le_rfl
  have hw_aem : AEStronglyMeasurable w P := hw_meas_mΩ.aestronglyMeasurable
  have hw_bdd : ∀ᵐ ω ∂P, ‖w ω‖ ≤ 1 := Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (hw_nonneg ω)]; exact hw_le ω
  have hw_int_nn : 0 ≤ ∫ ω, w ω ∂P := integral_nonneg hw_nonneg
  have hα₁ : α ≤ 1 := by
    have : α * 1 ≤ α * (N : ℝ) := mul_le_mul_of_nonneg_left (Nat.one_le_cast.mpr hN) (le_of_lt hα₀)
    linarith
  have ho_meas := ho_jointFiltration_measurable hobs
  have hm_k : jointFiltration ℱ k ≤ mΩ := (jointFiltration ℱ).le k
  obtain ⟨hact_set, hmem_set⟩ :=
    activeSet_jointFiltration_measurableSet hN hg_meas α ho_meas τ θ₀ hθ0_meas k
  have hcont_gbar : Continuous gbar :=
    Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / L, div_pos hε hL, fun y hy ↦ by
      rw [dist_eq_norm] at hy ⊢
      exact lt_of_le_of_lt (hlip_gbar y x) ((lt_div_iff₀' hL).mp hy)⟩
  let θ_anc2 : Ω → E := fun ω ↦
    if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 then
      θ_anchor ω
    else θ ω k
  have hanc2 := bound_psi_k_Kbar2_anc_weighted P hN g gbar hg hg_meas θStar hroot_norm
    hL_ge1 hα₀ hα₁ hα_small hα_past hobs τ θ₀ hθ0_meas hinit_norm k w hw_meas hw_nonneg hw_le
  let θ_anc_flip : Ω → E := fun ω ↦ (2 : ℝ) • θ ω k - θ_anc2 ω
  have hflip_sub : ∀ ω, θ ω k - θ_anc_flip ω = -(θ ω k - θ_anc2 ω) := by
    intro ω; dsimp [θ_anc_flip]; rw [two_smul]; abel
  have hKbar2_eq : Kbar2Act = fun ω ↦
      ⟪θ ω k - θ_anc_flip ω, ((dasaQuota N : ℝ)⁻¹) •
        ∑ i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k),
          dasaDeltaG g gbar (θ ω) (fun l j ↦ o l j ω) τ τMix k i⟫_ℝ := by
    ext ω
    rw [hflip_sub, inner_neg_left (𝕜 := ℝ) (E := E)]
    dsimp [Kbar2Act, θ_anc2]
    split_ifs
    · rfl
    · rw [sub_self, inner_zero_left, neg_zero]
  obtain ⟨C₁, _, hB₁⟩ :=
    dasaIterate_int_norm_le hN hg (le_of_lt hα₀) o τ θ₀ θStar hroot_norm hinit_norm (k : ℤ)
  obtain ⟨C₂, _, hB₂⟩ :=
    dasaIterate_norm_sub_bound hN hg (le_of_lt hα₀) o τ θ₀ θStar hroot_norm hinit_norm k
  have hσ0 : 0 ≤ σ := le_trans zero_le_one hg.sigma_ge_one
  let actSq : Fin N → Ω → ℝ := fun i ω ↦
    if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 ∧
      i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then
      ‖θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) - θStar‖ ^ 2 else 0
  have hsub_all : ∀ i : Fin N,
      Integrable (actSq i) P ∧
      ∫ ω, w ω * actSq i ω ∂P ≤
        3 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
          (36 * dasaDriftConstantGeneral L σ α N τMix + 4 * dasaThreshold α N ^ 2) *
            (∫ ω, w ω ∂P) := by
    intro i
    let τAct : Ω → ℕ := fun ω ↦
      if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 ∧
        i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k) then τ i k else 0
    have hτAct_meas : Measurable[jointFiltration ℱ k] τAct :=
      Measurable.ite (hact_set.inter (hmem_set i)) measurable_const measurable_const
    have hτAct_le : ∀ ω, τAct ω ≤ τMax := fun ω ↦ by
      dsimp [τAct]; split_ifs
      · exact hτ_le i
      · exact Nat.zero_le _
    have hτAct_stale : ∀ ω, driftError (θ ω) k (τAct ω) ≤ dasaThreshold α N := fun ω ↦ by
      dsimp [τAct]; split_ifs with h
      · have hst := staleness_le_threshold_of_mem_activeSet hN (θ ω) τ α k h.1 h.2
        simpa [stalenessVec_apply, driftError_def, norm_sub_rev] using hst
      · rw [driftError_def]; simp [dasaThreshold_nonneg (le_of_lt hα₀) N]
    have hgrpi := bounds_grouped_weighted P hN hg hg_meas hobs hroot_norm hL_ge1 hα₀ hα₁
      hα_small hα_past τ θ₀ hθ0_meas hinit_norm k τMax τAct hτAct_meas hτAct_le hτAct_stale
      w hw_meas hw_nonneg hw_le
    have hint_i : Integrable (actSq i) P := by
      have heq : actSq i = {ω | dasaIndicator hN (dasaThreshold α N)
          (stalenessVec (θ ω) τ k) = 1 ∧
          i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k)}.indicator
          (fun ω ↦ ‖θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) - θStar‖ ^ 2) := by
        ext ω; simp [actSq, Set.indicator_apply]
      rw [heq]
      exact (integrable_dasaIterate_sub_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
        τ θ₀ θStar hθ0_meas hroot_norm hinit_norm
        ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))).indicator (hm_k _ (hact_set.inter (hmem_set i)))
    have hint_rhs_i : Integrable
        (fun ω ↦ iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (τAct ω : ℤ)) ^ 2) P := by
      refine integrable_piecewise_nat hm_k hτAct_meas hτAct_le
        (fun d ω ↦ iterError (θ ω) θStar ((k : ℤ) - (τMix : ℤ) - (d : ℤ)) ^ 2) fun d _ ↦ ?_
      simp_rw [iterError_def]
      exact integrable_dasaIterate_sub_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
        τ θ₀ θStar hθ0_meas hroot_norm hinit_norm ((k : ℤ) - (τMix : ℤ) - (d : ℤ))
    refine ⟨hint_i, le_trans
      (integral_mono (hint_i.bdd_mul hw_aem hw_bdd) (hint_rhs_i.bdd_mul hw_aem hw_bdd) fun ω ↦ ?_)
      hgrpi.2.2⟩
    refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg ω)
    dsimp [actSq, τAct]
    split_ifs with h
    · rw [iterError_def]
      have hring : (k : ℤ) - (τ i k : ℤ) - (τMix : ℤ) =
          (k : ℤ) - (τMix : ℤ) - (τ i k : ℤ) := by ring
      rw [hring]
    · exact sq_nonneg _
  have hI_meas : ∀ (f : Fin N → Ω → E),
      (∀ i, AEStronglyMeasurable (f i) P) →
      AEStronglyMeasurable (fun ω ↦ ∑ i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k), f i ω) P := by
    intro f hf
    have heq : (fun ω ↦ ∑ i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k), f i ω) =
        fun ω ↦ ∑ i : Fin N,
          {ω' | i ∈ dasaActiveSet N (stalenessVec (θ ω') τ k)}.indicator (f i) ω := by
      ext ω
      rw [← Finset.sum_indicator_subset _ (Finset.subset_univ _)]
      simp [Set.indicator_apply]
    rw [heq]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (hf i).indicator (hm_k _ (hmem_set i))
  have hint_G1 : Integrable (fun ω ↦
      ‖∑ i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k),
        gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))‖ ^ 2) P := by
    have hm_G1 := hI_meas (fun i ω ↦ gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))) fun i ↦
      (hcont_gbar.comp_stronglyMeasurable
        ((dasaIterate_int_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas
          ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))).mono
          ((jointFiltration ℱ).le _))).aestronglyMeasurable
    refine integrable_sq_of_norm_le hm_G1 (C := (N : ℝ) * (L * C₂)) (by positivity) fun ω ↦ ?_
    calc
      ‖∑ i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k),
          gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))‖
          ≤ ∑ i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k),
              ‖gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k), (L * C₂) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hl := hlip_gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) θStar
            rw [hroot, sub_zero] at hl
            have hb2 := hB₂ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) ω (by omega)
            exact le_trans hl (mul_le_mul_of_nonneg_left hb2 (le_of_lt hL))
      _ ≤ (N : ℝ) * (L * C₂) := by
            rw [Finset.sum_const, card_dasaActiveSet hN, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hM_le (by positivity)
  have hint_G2 : Integrable (fun ω ↦
      ‖∑ i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k),
        g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
          (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ^ 2) P := by
    have hm_G2 := hI_meas
      (fun i ω ↦ g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
        (o i ((k : ℤ) - (τ i k : ℤ)) ω)) fun i ↦ by
      have had := Measurable.mono (ho_meas i ((k : ℤ) - (τ i k : ℤ)))
        ((jointFiltration ℱ).le _) le_rfl
      have hΘm := ((dasaIterate_int_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas
        ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))).mono ((jointFiltration ℱ).le _)).measurable
      exact (hg_meas.comp (hΘm.prodMk had)).aestronglyMeasurable
    refine integrable_sq_of_norm_le hm_G2 (C := (N : ℝ) * (L * (C₂ + 2 * σ))) (by positivity)
      fun ω ↦ ?_
    calc
      ‖∑ i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k),
          g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
            (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖
          ≤ ∑ i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k),
              ‖g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
                (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k), (L * (C₂ + 2 * σ)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hb := hg.norm_le (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
              (o i ((k : ℤ) - (τ i k : ℤ)) ω)
            have htri : ‖θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))‖ + σ ≤ C₂ + 2 * σ := by
              have h1 : ‖θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))‖ ≤
                  ‖θStar‖ + ‖θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) - θStar‖ :=
                norm_le_insert' _ _
              have h2 := hB₂ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) ω (by omega)
              linarith
            exact le_trans hb (mul_le_mul_of_nonneg_left htri (le_of_lt hL))
      _ ≤ (N : ℝ) * (L * (C₂ + 2 * σ)) := by
            rw [Finset.sum_const, card_dasaActiveSet hN, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hM_le (by positivity)
  have hG2_int : ∫ ω, w ω *
      (if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 then
        ‖∑ i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k),
          g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ^ 2
      else 0) ∂P ≤
      12 * (N : ℝ) ^ 2 * L ^ 2 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        4 * (N : ℝ) ^ 2 * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P) := by
    have hint_G2_act : Integrable (fun ω ↦
        if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 then
          ‖∑ i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k),
            g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ^ 2
        else 0) P := by
      have heq : (fun ω ↦
          if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 then
            ‖∑ i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k),
              g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ^ 2
          else 0) =
          {ω | dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1}.indicator
            (fun ω ↦ ‖∑ i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k),
              g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
                (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ^ 2) := by
        ext ω; simp [Set.indicator_apply]
      rw [heq]
      exact hint_G2.indicator (hm_k _ hact_set)
    have hG2_pt : ∀ ω, w ω *
        (if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 then
          ‖∑ i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k),
            g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ^ 2
        else 0) ≤
        2 * (N : ℝ) * L ^ 2 * ∑ i : Fin N, w ω * actSq i ω +
          8 * (N : ℝ) ^ 2 * L ^ 2 * σ ^ 2 * w ω := by
      intro ω
      by_cases hact : dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1
      · rw [ite_eq_left hact]
        set I := dasaActiveSet N (stalenessVec (θ ω) τ k)
        have hcard : I.card = dasaQuota N := card_dasaActiveSet hN _
        have hunw : ‖∑ i ∈ I, g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
            (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ^ 2 ≤
            2 * (N : ℝ) * L ^ 2 * ∑ i : Fin N, actSq i ω +
              8 * (N : ℝ) ^ 2 * L ^ 2 * σ ^ 2 := by
          calc
            ‖∑ i ∈ I, g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
                (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ^ 2
                ≤ (I.card : ℝ) * ∑ i ∈ I,
                    ‖g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
                      (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ^ 2 := sum_norm_sq_le I _
            _ ≤ (N : ℝ) * ∑ i ∈ I,
                  (L * (‖θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) - θStar‖ + 2 * σ)) ^ 2 := by
                  refine mul_le_mul (by simpa [hcard] using hM_le)
                    (Finset.sum_le_sum fun i _ ↦ ?_)
                    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
                  have hb := hg.norm_le (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
                    (o i ((k : ℤ) - (τ i k : ℤ)) ω)
                  have htri : ‖θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))‖ + σ ≤
                      ‖θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) - θStar‖ + 2 * σ := by
                    have h1 : ‖θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))‖ ≤
                        ‖θStar‖ + ‖θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) - θStar‖ :=
                      norm_le_insert' _ _
                    linarith
                  have hb' : ‖g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
                      (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ≤
                      L * (‖θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) - θStar‖ + 2 * σ) :=
                    le_trans hb (mul_le_mul_of_nonneg_left htri (le_of_lt hL))
                  exact sq_le_sq.mpr (by
                    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
                    exact hb')
            _ = (N : ℝ) * ∑ i : Fin N,
                  (if i ∈ I then
                    (L * (‖θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) - θStar‖ + 2 * σ)) ^ 2
                  else 0) := by
                  rw [← Finset.sum_filter]
                  have hfilt : Finset.univ.filter (fun i : Fin N ↦ i ∈ I) = I := by
                    ext i; simp
                  rw [hfilt]
            _ ≤ (N : ℝ) * ∑ i : Fin N,
                  (2 * L ^ 2 * actSq i ω + 8 * L ^ 2 * σ ^ 2) := by
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
                    (Nat.cast_nonneg _)
                  by_cases hi : i ∈ I
                  · rw [ite_eq_left hi]
                    have hact_i : actSq i ω =
                        ‖θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) - θStar‖ ^ 2 :=
                      ite_eq_left ⟨hact, hi⟩
                    rw [hact_i]
                    have h2 := norm_add_two_sq_le
                      ‖θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) - θStar‖ (2 * σ)
                    simp only [Real.norm_eq_abs, sq_abs] at h2
                    have hsq_eq :
                        (L * (‖θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) - θStar‖ + 2 * σ)) ^ 2 =
                          L ^ 2 *
                            (‖θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) - θStar‖ + 2 * σ) ^ 2 := by
                      ring
                    rw [hsq_eq]
                    nlinarith [sq_nonneg L]
                  · rw [ite_eq_right hi]
                    have hact_nn : 0 ≤ actSq i ω := ite_nonneg (sq_nonneg _) le_rfl
                    positivity
            _ = 2 * (N : ℝ) * L ^ 2 * ∑ i : Fin N, actSq i ω +
                  8 * (N : ℝ) ^ 2 * L ^ 2 * σ ^ 2 := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                    nsmul_eq_mul, ← Finset.mul_sum]
                  ring
        have hmul := mul_le_mul_of_nonneg_left hunw (hw_nonneg ω)
        have heq : w ω * (2 * (N : ℝ) * L ^ 2 * ∑ i : Fin N, actSq i ω +
            8 * (N : ℝ) ^ 2 * L ^ 2 * σ ^ 2) =
            2 * (N : ℝ) * L ^ 2 * ∑ i : Fin N, w ω * actSq i ω +
              8 * (N : ℝ) ^ 2 * L ^ 2 * σ ^ 2 * w ω := by
          simp_rw [mul_add, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun i _ ↦ by ring
          · ring
        linarith
      · rw [ite_eq_right hact, mul_zero]
        have hsum_nn : 0 ≤ ∑ i : Fin N, w ω * actSq i ω :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nonneg ω) (ite_nonneg (sq_nonneg _) le_rfl)
        have := hw_nonneg ω
        positivity
    have hsum_sub : Integrable (fun ω ↦ ∑ i : Fin N, w ω * actSq i ω) P ∧
        ∫ ω, ∑ i : Fin N, w ω * actSq i ω ∂P = ∑ i : Fin N, ∫ ω, w ω * actSq i ω ∂P := by
      have h : ∀ s : Finset (Fin N),
          Integrable (fun ω ↦ ∑ i ∈ s, w ω * actSq i ω) P ∧
          ∫ ω, ∑ i ∈ s, w ω * actSq i ω ∂P = ∑ i ∈ s, ∫ ω, w ω * actSq i ω ∂P := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          have ha_int := (hsub_all a).1.bdd_mul hw_aem hw_bdd
          exact ⟨ha_int.add ih.1, by rw [integral_add ha_int ih.1, ih.2]⟩
      exact h Finset.univ
    have hw_int : Integrable w P :=
      Integrable.of_bound hw_aem 1 hw_bdd
    have hrhs2 : Integrable (fun ω ↦
        2 * (N : ℝ) * L ^ 2 * ∑ i : Fin N, w ω * actSq i ω +
          8 * (N : ℝ) ^ 2 * L ^ 2 * σ ^ 2 * w ω) P :=
      (hsum_sub.1.const_mul _).add (hw_int.const_mul _)
    have h1 := integral_mono (hint_G2_act.bdd_mul hw_aem hw_bdd) hrhs2 hG2_pt
    rw [integral_add (hsum_sub.1.const_mul _) (hw_int.const_mul _),
      integral_const_mul, integral_const_mul, hsum_sub.2] at h1
    have hsum_le : ∑ i : Fin N, ∫ ω, w ω * actSq i ω ∂P ≤
        (N : ℝ) * (3 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
          (36 * dasaDriftConstantGeneral L σ α N τMix + 4 * dasaThreshold α N ^ 2) *
            (∫ ω, w ω ∂P)) := by
      calc
        _ ≤ ∑ _i : Fin N,
              (3 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
                (36 * dasaDriftConstantGeneral L σ α N τMix + 4 * dasaThreshold α N ^ 2) *
                  (∫ ω, w ω ∂P)) :=
            Finset.sum_le_sum fun i _ ↦ (hsub_all i).2
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ 2 * (N : ℝ) * L ^ 2 by positivity)
    have h36B_L2 : 36 * L ^ 2 * dasaDriftConstantGeneral L σ α N τMix ≤
        (7 / 6 : ℝ) * dasaNoiseConstantGeneral L σ α N := by
      rw [dasaDriftConstantGeneral_def]
      have h1' : 36 * (24 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2) ≤ 7 / 6 := by linarith
      nlinarith [mul_le_mul_of_nonneg_right h1' hD_nonneg]
    have h4L2eps2 : 4 * L ^ 2 * dasaThreshold α N ^ 2 ≤
        (1 / 3 : ℝ) * dasaNoiseConstantGeneral L σ α N := by
      rw [dasaNoiseConstantGeneral_def]; nlinarith [show 0 ≤ L ^ 2 * σ ^ 2 by positivity]
    have h8sigma : 8 * (N : ℝ) ^ 2 * L ^ 2 * σ ^ 2 ≤
        (1 / 6 : ℝ) * (N : ℝ) ^ 2 * dasaNoiseConstantGeneral L σ α N := by
      rw [dasaNoiseConstantGeneral_def]
      nlinarith [show 0 ≤ (N : ℝ) ^ 2 * (L ^ 2 * dasaThreshold α N ^ 2) by positivity]
    have hring_a : 2 * (N : ℝ) * L ^ 2 * ((N : ℝ) *
        (3 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
          (36 * dasaDriftConstantGeneral L σ α N τMix + 4 * dasaThreshold α N ^ 2) *
            (∫ ω, w ω ∂P))) =
        6 * (N : ℝ) ^ 2 * L ^ 2 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) +
          (2 * (N : ℝ) ^ 2 * L ^ 2 * (36 * dasaDriftConstantGeneral L σ α N τMix +
            4 * dasaThreshold α N ^ 2)) * (∫ ω, w ω ∂P) := by ring
    have hE_nn : 0 ≤ (N : ℝ) ^ 2 * L ^ 2 * (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P) :=
      mul_nonneg (by positivity) (integral_nonneg fun ω ↦ mul_nonneg (hw_nonneg ω) (sq_nonneg _))
    have h3N2D : 2 * (N : ℝ) ^ 2 * L ^ 2 * (36 * dasaDriftConstantGeneral L σ α N τMix +
        4 * dasaThreshold α N ^ 2) ≤ 3 * (N : ℝ) ^ 2 * dasaNoiseConstantGeneral L σ α N := by
      have h1' : L ^ 2 * (36 * dasaDriftConstantGeneral L σ α N τMix + 4 * dasaThreshold α N ^ 2) ≤
          (3 / 2 : ℝ) * dasaNoiseConstantGeneral L σ α N := by
        have : L ^ 2 * (36 * dasaDriftConstantGeneral L σ α N τMix + 4 * dasaThreshold α N ^ 2) =
            36 * L ^ 2 * dasaDriftConstantGeneral L σ α N τMix +
              4 * L ^ 2 * dasaThreshold α N ^ 2 := by ring
        linarith
      calc
        2 * (N : ℝ) ^ 2 * L ^ 2 * (36 * dasaDriftConstantGeneral L σ α N τMix +
            4 * dasaThreshold α N ^ 2)
            = 2 * (N : ℝ) ^ 2 * (L ^ 2 * (36 * dasaDriftConstantGeneral L σ α N τMix +
                4 * dasaThreshold α N ^ 2)) := by ring
        _ ≤ 2 * (N : ℝ) ^ 2 * ((3 / 2 : ℝ) * dasaNoiseConstantGeneral L σ α N) :=
              mul_le_mul_of_nonneg_left h1' (by positivity)
        _ = 3 * (N : ℝ) ^ 2 * dasaNoiseConstantGeneral L σ α N := by ring
    have hmul_3 := mul_le_mul_of_nonneg_right h3N2D hw_int_nn
    have hmul_8 := mul_le_mul_of_nonneg_right h8sigma hw_int_nn
    have hN2D_w : 0 ≤ (N : ℝ) ^ 2 * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P) :=
      by positivity
    linarith
  have hint_Kbar2 : Integrable Kbar2Act P := by
    have hm_rhs : AEStronglyMeasurable (fun ω ↦ ((dasaQuota N : ℝ)⁻¹) •
        ∑ i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k),
          dasaDeltaG g gbar (θ ω) (fun l j ↦ o l j ω) τ τMix k i) P := by
      refine (hI_meas (fun i ω ↦ dasaDeltaG g gbar (θ ω) (fun l j ↦ o l j ω) τ τMix k i)
        fun i ↦ ?_).const_smul _
      have heq_f :
          (fun ω ↦ dasaDeltaG g gbar (θ ω) (fun l j ↦ o l j ω) τ τMix k i) =
          (fun ω ↦ gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))) -
          (fun ω ↦ g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
            (o i ((k : ℤ) - (τ i k : ℤ)) ω)) := by
        ext ω; rw [dasaDeltaG_def]; rfl
      rw [heq_f]
      have h1 : AEStronglyMeasurable
          (fun ω ↦ gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))) P :=
        (hcont_gbar.comp_stronglyMeasurable
          ((dasaIterate_int_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas
            ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))).mono
            ((jointFiltration ℱ).le _))).aestronglyMeasurable
      have h2 : AEStronglyMeasurable
          (fun ω ↦ g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
            (o i ((k : ℤ) - (τ i k : ℤ)) ω)) P := by
        have had := Measurable.mono (ho_meas i ((k : ℤ) - (τ i k : ℤ)))
          ((jointFiltration ℱ).le _) le_rfl
        have hΘm := ((dasaIterate_int_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas
          ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))).mono ((jointFiltration ℱ).le _)).measurable
        exact (hg_meas.comp (hΘm.prodMk had)).aestronglyMeasurable
      exact h1.sub h2
    have hb_rhs : ∀ ω, ‖((dasaQuota N : ℝ)⁻¹) •
        ∑ i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k),
          dasaDeltaG g gbar (θ ω) (fun l j ↦ o l j ω) τ τMix k i‖ ≤
        (‖gbar 0‖ + L * (C₂ + σ)) + L * (C₂ + 2 * σ) := by
      intro ω
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hsum_le : ‖∑ i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k),
          dasaDeltaG g gbar (θ ω) (fun l j ↦ o l j ω) τ τMix k i‖ ≤
          (dasaQuota N : ℝ) * ((‖gbar 0‖ + L * (C₂ + σ)) + L * (C₂ + 2 * σ)) := by
        calc
          _ ≤ ∑ i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k),
                ‖dasaDeltaG g gbar (θ ω) (fun l j ↦ o l j ω) τ τMix k i‖ := norm_sum_le _ _
          _ ≤ ∑ _i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k),
                ((‖gbar 0‖ + L * (C₂ + σ)) + L * (C₂ + 2 * σ)) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [dasaDeltaG_def]
              have hsub := hB₂ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) ω (by omega)
              have hnorm_x : ‖θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))‖ ≤ C₂ + σ := by
                calc
                  _ = ‖(θ ω _ - θStar) + θStar‖ := by rw [sub_add_cancel]
                  _ ≤ ‖θ ω _ - θStar‖ + ‖θStar‖ := norm_add_le _ _
                  _ ≤ C₂ + σ := add_le_add hsub hroot_norm
              have h1 : ‖gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))‖ ≤
                  ‖gbar 0‖ + L * (C₂ + σ) := by
                have hl := hlip_gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) 0
                rw [sub_zero] at hl
                have htri := norm_add_le (gbar 0)
                  (gbar (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) - gbar 0)
                rw [add_sub_cancel] at htri
                have hmul := mul_le_mul_of_nonneg_left hnorm_x (le_of_lt hL)
                linarith
              have h2 : ‖g (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
                  (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ≤ L * (C₂ + 2 * σ) := by
                have hb := hg.norm_le (θ ω ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)))
                  (o i ((k : ℤ) - (τ i k : ℤ)) ω)
                have hmul_L := mul_le_mul_of_nonneg_left (show ‖θ ω ((k : ℤ) - (τ i k : ℤ) -
                  (τMix : ℤ))‖ + σ ≤ C₂ + 2 * σ by linarith) (le_of_lt hL)
                linarith
              exact le_trans (norm_sub_le _ _) (add_le_add h1 h2)
          _ = _ := by rw [Finset.sum_const, card_dasaActiveSet hN, nsmul_eq_mul]
      have hM_ne : (dasaQuota N : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := dasaQuota_pos hN; omega)
      calc
        _ ≤ ((dasaQuota N : ℝ)⁻¹) * ((dasaQuota N : ℝ) *
              ((‖gbar 0‖ + L * (C₂ + σ)) + L * (C₂ + 2 * σ))) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = _ := by field_simp
    rw [hKbar2_eq]
    have hmem1 : MemLp (fun ω ↦ θ ω k - θ_anc_flip ω) 2 P := by
      rw [show (fun ω ↦ θ ω k - θ_anc_flip ω) = fun ω ↦ -(θ ω k - θ_anc2 ω) from funext hflip_sub]
      exact hanc2.1.neg
    have hmem2 := memLp_two_of_norm_le hm_rhs hb_rhs
    refine (L2.integrable_inner (𝕜 := ℝ) (μ := P) (hmem1.toLp _) (hmem2.toLp _)).congr ?_
    filter_upwards [hmem1.coeFn_toLp, hmem2.coeFn_toLp] with ω h1 h2
    rw [h1, h2]
  refine ⟨hint_Kbar2, ?_⟩
  have hint_wKbar2 : Integrable (fun ω ↦
      w ω * ⟪θ ω k - θ_anc_flip ω, ((dasaQuota N : ℝ)⁻¹) •
        ∑ i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k),
          dasaDeltaG g gbar (θ ω) (fun l j ↦ o l j ω) τ τMix k i⟫_ℝ) P := by
    have h := hint_Kbar2.bdd_mul hw_aem hw_bdd
    rwa [hKbar2_eq] at h
  rw [hKbar2_eq]
  have hflip_norm_sq : (fun ω ↦ w ω * ‖θ ω k - θ_anc_flip ω‖ ^ 2) =
      (fun ω ↦ w ω * ‖θ ω k - θ_anc2 ω‖ ^ 2) := by
    ext ω; rw [hflip_sub, norm_neg]
  have hflip_norm_sq_unw : (fun ω ↦ ‖θ ω k - θ_anc_flip ω‖ ^ 2) =
      (fun ω ↦ ‖θ ω k - θ_anc2 ω‖ ^ 2) := by
    ext ω; rw [hflip_sub, norm_neg]
  exact bound_K22_barK2_step P hN g gbar (fun t ω ↦ θ ω t) θ_anc_flip θStar hL_ge1 hσ_ge1 hα₀
    hαN hτ hα_small hlip_gbar hroot o τ k w hw_nonneg hw_le hw_meas_mΩ
    (∫ ω, w ω * iterError (θ ω) θStar k ^ 2 ∂P)
    (integral_nonneg fun ω ↦ mul_nonneg (hw_nonneg ω) (sq_nonneg _))
    (fun ω hact ↦ by rw [hflip_sub]; dsimp [θ_anc2]; rw [ite_eq_right hact, sub_self, neg_zero])
    (hm_k _ hact_set)
    (by rw [hflip_norm_sq]; exact hanc2.2.2) (fun i ↦ (hsub_all i).2) hG2_int hint_wKbar2
    (by rw [hflip_norm_sq_unw]; exact hanc2.2.1) hint_G1 hint_G2
    (fun i ↦ (hsub_all i).1)

/-- Active-quorum mixing-anchor residual bound ($\bar{K}_2$ component in Lemma 5,
`\label{lemma:psik}`), holding for every step $k \in \mathbb{N}$. -/
lemma bound_psi_k_Kbar2 {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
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
    (k : ℕ) :
    let θ := fun ω ↦ dasaIterate hN g α (fun l j ↦ o l j ω) τ (θ₀ ω)
    let θ_anchor : Ω → E := fun ω ↦ θ ω (dasaMixAnchor (θ ω) τ τMix k)
    let Kbar2Act : Ω → ℝ := fun ω ↦
      if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 then
        -⟪θ ω k - θ_anchor ω, ((dasaQuota N : ℝ)⁻¹) •
          ∑ i ∈ dasaActiveSet N (stalenessVec (θ ω) τ k),
            dasaDeltaG g gbar (θ ω) (fun l j ↦ o l j ω) τ τMix k i⟫_ℝ else 0
    Integrable Kbar2Act P ∧
    ∫ ω, Kbar2Act ω ∂P ≤
      256 * α * (τMix : ℝ) * L ^ 2 * (∫ ω, iterError (θ ω) θStar k ^ 2 ∂P) +
        350 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N := by
  have hw := bound_psi_k_Kbar2_weighted P hN g gbar θStar hg hg_meas hlip_gbar hroot hroot_norm
    hL_ge1 hσ_ge1 hα₀ hαN hτ hα_small hα_past hobs τ θ₀ hθ0_meas hinit_norm k
    (fun _ ↦ 1) measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
  simpa only [one_mul, integral_const, probReal_univ, one_smul, mul_one] using hw

end Papers.arxiv_2403_17247
