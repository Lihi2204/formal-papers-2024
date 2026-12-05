module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed El Alaoui, "Near-optimal shattering
   in the Ising pure p -spin and rarity of solutions returned by stable algorithms",
   arXiv:2412.03511, https://arxiv.org/abs/2412.03511, DOI:
   https://doi.org/10.1016/j.spa.2025.104792. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03511.ReplicaOverlap

import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
import Mathlib.Analysis.InnerProductSpace.PiL2
import Papers.arxiv_2412_03511.PurePSpinAnalytic
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Pure $p$-Spin Two-Replica Small-Distance Exponential Decay

Exponential decay of $\mathbb{E}\mu_{\beta, \mathbf{G}}^{\otimes 2}(d_N(\sigma_1, \sigma_2) < s)$
throughout $0 \le \beta < (1 - 2^{-p})\sqrt{2\log 2}$ and $0 \le s < 1/2$ for all pure $p$-spin
models with $p \ge 4$ (even or odd), under standard Lean axioms, supporting Remark 4.1
(`rmk:separation`) of Ahmed El Alaoui, *Near-optimal shattering in the Ising pure $p$-spin and
rarity of solutions returned by stable algorithms* (`arXiv:2412.03511`).

## Main declarations

- `Papers.arxiv_2412_03511.expected_gibbsMeasure_prod_normHammingDist_lt_le`:
  explicit exponential decay $\le e^{-c N}$ of
  $\mathbb{E}\mu_{\beta, \mathbf{G}}^{\otimes 2}(d_N(\sigma_1, \sigma_2) < s)$ for $p \ge 4$,
  $0 \le \beta < (1 - 2^{-p})\sqrt{2\log 2}$, and $0 \le s < 1/2$.
- `Papers.arxiv_2412_03511.tendsto_expected_gibbsMeasure_prod_normHammingDist_lt`:
  limit $\mathbb{E}\mu_{\beta, \mathbf{G}}^{\otimes 2}(d_N(\sigma_1, \sigma_2) < s) \to 0$.

## Source correspondence

- `main.tex` (`arXiv:2412.03511`):
  - Section 4, Remark 4.1 (`rmk:separation`), lines 475–478 (extended here to exponential decay
    for all pure $p$-spin models $p \ge 4$, both even and odd, throughout
    $0 \le \beta < (1 - 2^{-p})\sqrt{2\log 2}$ via truncated Chernoff bounds and
    `purePSpin_trunc_exponent_le`).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_03511

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Gaussian inner-product MGF and Hamming slice helpers -/

private lemma hasLaw_inner_stdGaussian_sep {N P : ℕ} (v : DisorderSpace N P) :
    HasLaw (fun G : DisorderSpace N P ↦ ⟪v, G⟫)
      (gaussianReal 0 (NNReal.mk (‖v‖ ^ 2) (sq_nonneg ‖v‖)))
      (stdGaussian (DisorderSpace N P)) := by
  let L : StrongDual ℝ (DisorderSpace N P) := innerSL ℝ v
  refine ⟨L.measurable.aemeasurable, ?_⟩
  change (stdGaussian (DisorderSpace N P)).map L = _
  rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian]
  congr 1; ext; simp [L, innerSL_apply_norm]

private lemma integrable_exp_mul_inner_stdGaussian_sep {N P : ℕ}
    (v : DisorderSpace N P) (t : ℝ) :
    Integrable (fun G : DisorderSpace N P ↦ Real.exp (t * ⟪v, G⟫))
      (stdGaussian (DisorderSpace N P)) :=
  (hasLaw_inner_stdGaussian_sep v).integrable_comp (integrable_exp_mul_gaussianReal t)

private lemma integral_exp_mul_inner_stdGaussian_sep {N P : ℕ}
    (v : DisorderSpace N P) (t : ℝ) :
    ∫ G : DisorderSpace N P, Real.exp (t * ⟪v, G⟫) ∂stdGaussian (DisorderSpace N P) =
      Real.exp (‖v‖ ^ 2 * t ^ 2 / 2) := by
  have hmgf := mgf_gaussianReal (hasLaw_inner_stdGaussian_sep v) t
  simpa [mgf] using hmgf

private lemma measurable_partitionFn_sep {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ) :
    Measurable (partitionFn (N := N) (P := P) γ β) := by
  have hcont : Continuous (fun G : DisorderSpace N P ↦ partitionFn γ β G) := by
    have heq : (fun G : DisorderSpace N P ↦ partitionFn γ β G) =
        fun G ↦ ∑ σ : Fin N → Bool, Real.exp (β * ⟪spinFeature (P := P) γ σ, G⟫) := by
      funext G; simp [partitionFn_def, hamiltonian_eq_inner_spinFeature]
    rw [heq]
    exact continuous_finsetSum _ fun σ _ ↦
      Real.continuous_exp.comp
        (continuous_const.mul (innerSL ℝ (spinFeature (P := P) γ σ)).continuous)
  exact hcont.measurable

private lemma continuous_gibbsSingleton_sep {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ) (σ : Fin N → Bool) :
    Continuous (fun G : DisorderSpace N P ↦ (gibbsMeasure γ β G).real {σ}) := by
  have heq : (fun G : DisorderSpace N P ↦ (gibbsMeasure γ β G).real {σ}) =
      fun G ↦ Real.exp (β * ⟪spinFeature (P := P) γ σ, G⟫) / partitionFn γ β G := by
    funext G; simp [gibbsMeasure_real_singleton, hamiltonian_eq_inner_spinFeature]
  rw [heq]
  refine Continuous.div ?_ ?_ (partitionFn_ne_zero γ β)
  · exact Real.continuous_exp.comp
      (continuous_const.mul (innerSL ℝ (spinFeature (P := P) γ σ)).continuous)
  · have hcont : Continuous (fun G : DisorderSpace N P ↦ partitionFn γ β G) := by
      have heqZ : (fun G : DisorderSpace N P ↦ partitionFn γ β G) =
          fun G ↦ ∑ τ : Fin N → Bool, Real.exp (β * ⟪spinFeature (P := P) γ τ, G⟫) := by
        funext G; simp [partitionFn_def, hamiltonian_eq_inner_spinFeature]
      rw [heqZ]
      exact continuous_finsetSum _ fun τ _ ↦
        Real.continuous_exp.comp
          (continuous_const.mul (innerSL ℝ (spinFeature (P := P) γ τ)).continuous)
    exact hcont

private lemma card_overlapSlice_sep {N : ℕ} (σ₀ : Fin N → Bool) {k : ℕ} :
    (Finset.univ.filter fun σ' : Fin N → Bool ↦ hammingDist σ₀ σ' = k).card = N.choose k := by
  rw [show N.choose k = ((Finset.univ : Finset (Fin N)).powersetCard k).card by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]]
  refine Finset.card_bij
    (fun (σ' : Fin N → Bool) _ ↦ Finset.univ.filter fun i : Fin N ↦ σ₀ i ≠ σ' i) ?_ ?_ ?_
  · intro σ' hσ'
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    simpa [hammingDist] using (Finset.mem_filter.mp hσ').2
  · intro σ₁ _ σ₂ _ hset
    funext i
    have hiff : (σ₀ i ≠ σ₁ i) ↔ (σ₀ i ≠ σ₂ i) := by
      simpa [Finset.ext_iff] using Finset.ext_iff.mp hset i
    cases h0 : σ₀ i <;> cases h1 : σ₁ i <;> cases h2 : σ₂ i <;> simp_all
  · intro s hs
    obtain ⟨_, hscard⟩ := Finset.mem_powersetCard.mp hs
    refine ⟨fun i ↦ if i ∈ s then !(σ₀ i) else σ₀ i,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [hammingDist]
      have hfilt : (Finset.univ.filter fun i : Fin N ↦
          σ₀ i ≠ if i ∈ s then !(σ₀ i) else σ₀ i) = s := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with his <;> cases σ₀ i <;> simp [his]
      rw [hfilt, hscard]
    · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with his <;> cases σ₀ i <;> simp [his]

private lemma eventually_lin_exp_le_sep {a₀ a₁ b c r : ℝ} (hb : r < b) :
    ∀ᶠ N : ℕ in atTop,
      (a₀ + a₁ * (N : ℝ)) * Real.exp (-b * (N : ℝ)) + c * Real.exp (-b * (N : ℝ)) ≤
        Real.exp (-r * (N : ℝ)) := by
  have hbr : 0 < b - r := sub_pos.mpr hb
  have ht1 : Tendsto (fun N : ℕ ↦ (a₀ + c) * Real.exp (-(b - r) * (N : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := a₀ + c)).mul (Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hbr)))
  have ht2 : Tendsto (fun N : ℕ ↦ a₁ * ((N : ℝ) * Real.exp (-(b - r) * (N : ℝ))))
      atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (b - r) hbr).comp
      tendsto_natCast_atTop_atTop
    have h' : Tendsto (fun N : ℕ ↦ (N : ℝ) * Real.exp (-(b - r) * (N : ℝ))) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.rpow_one] using h
    simpa using (tendsto_const_nhds (x := a₁)).mul h'
  have hsum : Tendsto (fun N : ℕ ↦ (a₀ + c) * Real.exp (-(b - r) * (N : ℝ)) +
      a₁ * ((N : ℝ) * Real.exp (-(b - r) * (N : ℝ)))) atTop (𝓝 0) := by
    simpa only [add_zero] using ht1.add ht2
  filter_upwards [hsum.eventually (ge_mem_nhds zero_lt_one)] with N hS
  have heq : (a₀ + a₁ * (N : ℝ)) * Real.exp (-b * (N : ℝ)) + c * Real.exp (-b * (N : ℝ)) =
      ((a₀ + c) * Real.exp (-(b - r) * (N : ℝ)) +
        a₁ * ((N : ℝ) * Real.exp (-(b - r) * (N : ℝ)))) * Real.exp (-r * (N : ℝ)) := by
    have h1 : Real.exp (-b * (N : ℝ)) =
        Real.exp (-(b - r) * (N : ℝ)) * Real.exp (-r * (N : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h1]; ring
  rw [heq]
  exact mul_le_of_le_one_left (Real.exp_pos _).le hS

private lemma ite_prod_split {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    {a : ℝ} (ha : 0 ≤ a) :
    (if P then a else 0) ≤
      (if P ∧ Q ∧ R then a else 0) + (if P ∧ ¬ Q then a else 0) +
        (if P ∧ ¬ R then a else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> simp [hP, hQ, hR, ha]

/-! ### Pure $p$-spin replica small-distance exponential decay ($p \ge 4$) -/

/-- Exponential decay of
$\mathbb{E}\mu_{\beta, \mathbf{G}}^{\otimes 2}(d_N(\sigma_1, \sigma_2) < s)$ for the Ising pure
$p$-spin model ($p \ge 4$) throughout $0 \le \beta < (1 - 2^{-p})\sqrt{2\log 2}$ and
$0 \le s < 1/2$. -/
theorem expected_gibbsMeasure_prod_normHammingDist_lt_le {p : ℕ} (hp : 4 ≤ p)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ_hi : β < (1 - (2 : ℝ)⁻¹ ^ p) * Real.sqrt (2 * Real.log 2))
    {s : ℝ} (hs0 : 0 ≤ s) (hs_hi : s < 1 / 2) :
    ∃ c > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∫ G : DisorderSpace N p,
        ((gibbsMeasure (purePSpinWeights p) β G).prod
          (gibbsMeasure (purePSpinWeights p) β G)).real
          {q : (Fin N → Bool) × (Fin N → Bool) | normHammingDist q.1 q.2 < s}
        ∂stdGaussian (DisorderSpace N p) ≤ Real.exp (-c * (N : ℝ)) := by
  classical
  have hp2 : 2 ≤ p := by omega
  let γ := purePSpinWeights p
  have hγ : IsFiniteMixture p γ := isFiniteMixture_purePSpinWeights hp2
  rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
  · exact expected_gibbsMeasure_prod_normHammingDist_lt_zero_beta γ hs0 hs_hi
  have hξ : pSpinCovSeries γ 1 = 1 := by simp [γ, hp2]
  have hβ_c : β < criticalInvTemp p γ :=
    lt_of_lt_of_le hβ_hi (purePSpin_sub_exp_le_criticalInvTemp hp)
  set us : ℝ := 1 - 2 * s
  have hus_pos : 0 < us := by dsimp [us]; linarith
  have hus_le1 : us ≤ 1 := by dsimp [us]; linarith
  set Cp : ℝ := (1 - (2 : ℝ)⁻¹ ^ p) ^ 2 * (2 * Real.log 2)
  have hpow_lt : (2 : ℝ)⁻¹ ^ p < 1 := pow_lt_one₀ (by positivity) (by norm_num) (by omega)
  have hCp_eq : Cp = ((1 - (2 : ℝ)⁻¹ ^ p) * Real.sqrt (2 * Real.log 2)) ^ 2 := by
    dsimp [Cp]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg zero_le_two (Real.log_pos one_lt_two).le)]
  have hΔ_pos : 0 < Cp - β ^ 2 := by
    rw [hCp_eq]
    exact sub_pos.mpr (pow_lt_pow_left₀ hβ_hi hβ_pos.le (by norm_num))
  set η₀ : ℝ := (Cp - β ^ 2) * (us ^ p / (1 + us ^ p))
  have hη₀_pos : 0 < η₀ := by positivity
  set ε : ℝ := min (1 / 2) (η₀ / (8 * β ^ 2))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  set t : ℝ := η₀ / 8
  have ht_pos : 0 < t := by positivity
  have hfe_lim := hasAnnealedFreeEnergyLimit_of_lt_criticalInvTemp hγ hβ_pos.le hβ_c
  rw [hasAnnealedFreeEnergyLimit_iff] at hfe_lim
  obtain ⟨N₁_raw, hN₁_raw⟩ := eventually_atTop.mp (hfe_lim.eventually (lt_mem_nhds (show
    β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2 - t / 2 <
      β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2 by linarith)))
  obtain ⟨c_typ, hc_typ, N₂, hN₂, htyp⟩ :=
    expected_gibbsMeasure_energyNearLevelSet_ge hγ hβ_pos hβ_c hε_pos
  set c_fe : ℝ := (t / 2) ^ 2 / (2 * β ^ 2 * pSpinCovSeries γ 1)
  have hc_fe_pos : 0 < c_fe := by
    have := hγ.covSeries_one_pos
    positivity
  set c_base : ℝ := min (η₀ / 2) (min c_fe c_typ)
  have hc_base_pos : 0 < c_base := lt_min (by positivity) (lt_min hc_fe_pos hc_typ)
  set c : ℝ := c_base / 2
  have hc_pos : 0 < c := half_pos hc_base_pos
  have hc_lt_base : c < c_base := half_lt_self hc_base_pos
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp
    (eventually_lin_exp_le_sep (a₀ := 1) (a₁ := 1) (c := 3) hc_lt_base)
  set N₀ : ℕ := max (max N₁_raw 1) (max N₂ N₃)
  refine ⟨c, hc_pos, N₀, (le_max_right N₁_raw 1).trans (le_max_left _ _), fun N hN ↦ ?_⟩
  have hN₁ : N₁_raw ≤ N := (le_max_left N₁_raw 1).trans ((le_max_left _ _).trans hN)
  have hN1 : 1 ≤ N := (le_max_right N₁_raw 1).trans ((le_max_left _ _).trans hN)
  have hN_N₂ : N₂ ≤ N := (le_max_left N₂ N₃).trans ((le_max_right _ _).trans hN)
  have hN_N₃ : N₃ ≤ N := (le_max_right N₂ N₃).trans ((le_max_right _ _).trans hN)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  let A : Set (DisorderSpace N p) :=
    {G : DisorderSpace N p |
      β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2 - t ≤
        (1 / (N : ℝ)) * Real.log (partitionFn γ β G)}
  have hA_meas : MeasurableSet A :=
    measurableSet_le measurable_const (measurable_const.mul (measurable_partitionFn_sep γ β).log)
  have hAc_prob : (stdGaussian (DisorderSpace N p)).real Aᶜ ≤ Real.exp (-c_fe * (N : ℝ)) := by
    have hfe_N := (hN₁_raw N hN₁).le
    have hsub : Aᶜ ⊆ {G : DisorderSpace N p |
        t / 2 ≤ freeEnergy N p γ β - (1 / (N : ℝ)) * Real.log (partitionFn γ β G)} := by
      intro G hG
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hG
      rw [Set.mem_ofPred_eq]; linarith
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    refine (measureReal_freeEnergy_sub_log_partitionFn_ge_le hN1 hγ hβ_pos
      (by positivity)).trans_eq ?_
    congr 1; dsimp [c_fe]; ring
  let Snear : DisorderSpace N p → Set (Fin N → Bool) := energyNearLevelSet γ β ε
  have hSnear_meas (σ : Fin N → Bool) :
      MeasurableSet {G : DisorderSpace N p | σ ∈ Snear G} := by
    simp_rw [Snear, mem_energyNearLevelSet_iff, hamiltonian_eq_inner_spinFeature]
    exact measurableSet_le (Continuous.measurable ((((innerSL ℝ
      (spinFeature (P := p) γ σ)).continuous.div_const
      ((N : ℝ) * pSpinCovSeries γ 1 * β)).sub continuous_const)).abs) measurable_const
  have hcompl_exp :
      ∫ G : DisorderSpace N p, (gibbsMeasure γ β G).real (Snear G)ᶜ
          ∂stdGaussian (DisorderSpace N p) ≤
        Real.exp (-c_typ * (N : ℝ)) := by
    have hG_int : Integrable (fun G : DisorderSpace N p ↦ (gibbsMeasure γ β G).real (Snear G))
        (stdGaussian (DisorderSpace N p)) :=
      integrable_gibbsMeasure_real_pred γ β Snear hSnear_meas
    have hGc_eq : (fun G : DisorderSpace N p ↦ (gibbsMeasure γ β G).real (Snear G)ᶜ) =
        fun G ↦ 1 - (gibbsMeasure γ β G).real (Snear G) := by
      ext G
      linarith [probReal_add_probReal_compl (μ := gibbsMeasure γ β G) (s := Snear G)
        MeasurableSet.of_discrete]
    rw [hGc_eq, integral_sub (integrable_const 1) hG_int, integral_const, probReal_univ, one_smul]
    linarith [htyp N hN_N₂]
  let mainTerm : DisorderSpace N p → ℝ := fun G ↦
    A.indicator (fun G ↦
      ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
        if normHammingDist σ₁ σ₂ < s ∧ σ₁ ∈ Snear G ∧ σ₂ ∈ Snear G then
          (gibbsMeasure γ β G).real {σ₁} * (gibbsMeasure γ β G).real {σ₂}
        else 0) G
  have hpt_split (G : DisorderSpace N p) :
      ((gibbsMeasure γ β G).prod (gibbsMeasure γ β G)).real
          {q : (Fin N → Bool) × (Fin N → Bool) | normHammingDist q.1 q.2 < s} ≤
        mainTerm G + Aᶜ.indicator (fun _ ↦ (1 : ℝ)) G +
          2 * (gibbsMeasure γ β G).real (Snear G)ᶜ := by
    by_cases hG : G ∈ A
    · have hA_main : mainTerm G = ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
          if normHammingDist σ₁ σ₂ < s ∧ σ₁ ∈ Snear G ∧ σ₂ ∈ Snear G then
            (gibbsMeasure γ β G).real {σ₁} * (gibbsMeasure γ β G).real {σ₂}
          else 0 := Set.indicator_of_mem hG _
      have hAc0 : Aᶜ.indicator (fun _ ↦ (1 : ℝ)) G = 0 :=
        Set.indicator_of_notMem (by simpa using hG) _
      rw [gibbsMeasure_prod_real_eq_sum, hA_main, hAc0, add_zero]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      have hcompl_eq : (gibbsMeasure γ β G).real (Snear G)ᶜ =
          ∑ σ : Fin N → Bool,
            if σ ∉ Snear G then (gibbsMeasure γ β G).real {σ} else 0 := by
        rw [gibbsMeasure_real_apply, Finset.sum_div]
        refine Fintype.sum_congr _ _ fun σ ↦ ?_
        by_cases hmem : σ ∈ Snear G
        · simp [hmem]
        · simp [hmem, gibbsMeasure_real_singleton]
      have hrow1 :
          (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
            if normHammingDist σ₁ σ₂ < s ∧ σ₁ ∉ Snear G then
              (gibbsMeasure γ β G).real {σ₁} * (gibbsMeasure γ β G).real {σ₂}
            else 0) ≤ (gibbsMeasure γ β G).real (Snear G)ᶜ := by
        rw [hcompl_eq]
        refine Finset.sum_le_sum fun σ₁ _ ↦ ?_
        by_cases hσ₁ : σ₁ ∈ Snear G
        · simp [hσ₁]
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hσ₁ h]
          calc (∑ σ₂ : Fin N → Bool,
                if normHammingDist σ₁ σ₂ < s ∧ σ₁ ∉ Snear G then
                  (gibbsMeasure γ β G).real {σ₁} * (gibbsMeasure γ β G).real {σ₂}
                else 0)
              ≤ ∑ σ₂ : Fin N → Bool,
                  (gibbsMeasure γ β G).real {σ₁} * (gibbsMeasure γ β G).real {σ₂} := by
                refine Finset.sum_le_sum fun σ₂ _ ↦ ?_
                split_ifs
                · exact le_rfl
                · exact mul_nonneg measureReal_nonneg measureReal_nonneg
            _ = (gibbsMeasure γ β G).real {σ₁} := by
                have hsum1 : ∑ σ₂ : Fin N → Bool, (gibbsMeasure γ β G).real {σ₂} = 1 := by
                  simp_rw [gibbsMeasure_real_singleton, ← Finset.sum_div, ← partitionFn_def,
                    div_self (partitionFn_ne_zero γ β G)]
                rw [← Finset.mul_sum, hsum1, mul_one]
      have hrow2 :
          (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
            if normHammingDist σ₁ σ₂ < s ∧ σ₂ ∉ Snear G then
              (gibbsMeasure γ β G).real {σ₁} * (gibbsMeasure γ β G).real {σ₂}
            else 0) ≤ (gibbsMeasure γ β G).real (Snear G)ᶜ := by
        rw [Finset.sum_comm, hcompl_eq]
        refine Finset.sum_le_sum fun σ₂ _ ↦ ?_
        by_cases hσ₂ : σ₂ ∈ Snear G
        · simp [hσ₂]
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hσ₂ h]
          calc (∑ σ₁ : Fin N → Bool,
                if normHammingDist σ₁ σ₂ < s ∧ σ₂ ∉ Snear G then
                  (gibbsMeasure γ β G).real {σ₁} * (gibbsMeasure γ β G).real {σ₂}
                else 0)
              ≤ ∑ σ₁ : Fin N → Bool,
                  (gibbsMeasure γ β G).real {σ₁} * (gibbsMeasure γ β G).real {σ₂} := by
                refine Finset.sum_le_sum fun σ₁ _ ↦ ?_
                split_ifs
                · exact le_rfl
                · exact mul_nonneg measureReal_nonneg measureReal_nonneg
            _ = (gibbsMeasure γ β G).real {σ₂} := by
                have hsum1 : ∑ σ₁ : Fin N → Bool, (gibbsMeasure γ β G).real {σ₁} = 1 := by
                  simp_rw [gibbsMeasure_real_singleton, ← Finset.sum_div, ← partitionFn_def,
                    div_self (partitionFn_ne_zero γ β G)]
                rw [← Finset.sum_mul, hsum1, one_mul]
      have hsum_split :
          (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
            if normHammingDist σ₁ σ₂ < s then
              (gibbsMeasure γ β G).real {σ₁} * (gibbsMeasure γ β G).real {σ₂}
            else 0) ≤
          (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
            if normHammingDist σ₁ σ₂ < s ∧ σ₁ ∈ Snear G ∧ σ₂ ∈ Snear G then
              (gibbsMeasure γ β G).real {σ₁} * (gibbsMeasure γ β G).real {σ₂}
            else 0) +
          (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
            if normHammingDist σ₁ σ₂ < s ∧ σ₁ ∉ Snear G then
              (gibbsMeasure γ β G).real {σ₁} * (gibbsMeasure γ β G).real {σ₂}
            else 0) +
          (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
            if normHammingDist σ₁ σ₂ < s ∧ σ₂ ∉ Snear G then
              (gibbsMeasure γ β G).real {σ₁} * (gibbsMeasure γ β G).real {σ₂}
            else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun σ₁ _ ↦ ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun σ₂ _ ↦ ?_
        exact ite_prod_split (mul_nonneg measureReal_nonneg measureReal_nonneg)
      linarith
    · have hmain0 : mainTerm G = 0 := Set.indicator_of_notMem hG _
      have hAc1 : Aᶜ.indicator (fun _ ↦ (1 : ℝ)) G = 1 := Set.indicator_of_mem hG _
      rw [hmain0, hAc1]
      linarith [measureReal_le_one (μ := (gibbsMeasure γ β G).prod (gibbsMeasure γ β G))
        (s := {q : (Fin N → Bool) × (Fin N → Bool) | normHammingDist q.1 q.2 < s}),
        measureReal_nonneg (μ := gibbsMeasure γ β G) (s := (Snear G)ᶜ)]
  have hmain_int : Integrable mainTerm (stdGaussian (DisorderSpace N p)) := by
    have hmeas : Measurable mainTerm := by
      refine Measurable.indicator ?_ hA_meas
      refine Finset.measurable_sum _ fun σ₁ _ ↦ Finset.measurable_sum _ fun σ₂ _ ↦ ?_
      by_cases hd : normHammingDist σ₁ σ₂ < s
      · simp only [hd, true_and]
        exact Measurable.ite ((hSnear_meas σ₁).inter (hSnear_meas σ₂))
          ((continuous_gibbsSingleton_sep γ β σ₁).measurable.mul
            (continuous_gibbsSingleton_sep γ β σ₂).measurable)
          measurable_const
      · simp only [hd, false_and, ↓reduceIte]; exact measurable_const
    refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
    have hnn : 0 ≤ mainTerm G := by
      dsimp [mainTerm]
      by_cases hG : G ∈ A
      · rw [Set.indicator_of_mem hG]
        exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
          split_ifs
          · exact mul_nonneg measureReal_nonneg measureReal_nonneg
          · exact le_rfl
      · rw [Set.indicator_of_notMem hG]
    have hle1 : mainTerm G ≤ 1 := by
      dsimp [mainTerm]
      by_cases hG : G ∈ A
      · rw [Set.indicator_of_mem hG]
        calc (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
                if normHammingDist σ₁ σ₂ < s ∧ σ₁ ∈ Snear G ∧ σ₂ ∈ Snear G then
                  (gibbsMeasure γ β G).real {σ₁} * (gibbsMeasure γ β G).real {σ₂}
                else 0)
            ≤ ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
                (gibbsMeasure γ β G).real {σ₁} * (gibbsMeasure γ β G).real {σ₂} := by
              refine Finset.sum_le_sum fun σ₁ _ ↦ Finset.sum_le_sum fun σ₂ _ ↦ ?_
              split_ifs
              · exact le_rfl
              · exact mul_nonneg measureReal_nonneg measureReal_nonneg
          _ = 1 := by
              have hsum1 : ∑ σ : Fin N → Bool, (gibbsMeasure γ β G).real {σ} = 1 := by
                simp_rw [gibbsMeasure_real_singleton, ← Finset.sum_div, ← partitionFn_def,
                  div_self (partitionFn_ne_zero γ β G)]
              simp_rw [← Finset.mul_sum, hsum1, mul_one, hsum1]
      · rw [Set.indicator_of_notMem hG]; exact zero_le_one
    rw [Real.norm_of_nonneg hnn]; exact hle1
  have hmain_exp_le : ∫ G : DisorderSpace N p, mainTerm G ∂stdGaussian (DisorderSpace N p) ≤
      ((N + 1 : ℕ) : ℝ) * Real.exp (-(η₀ / 2) * (N : ℝ)) := by
    let termFn (σ₁ σ₂ : Fin N → Bool) (G : DisorderSpace N p) : ℝ :=
      if G ∈ A ∧ normHammingDist σ₁ σ₂ < s ∧ σ₁ ∈ Snear G ∧ σ₂ ∈ Snear G then
        (gibbsMeasure γ β G).real {σ₁} * (gibbsMeasure γ β G).real {σ₂}
      else 0
    have hmain_eq : mainTerm = fun G ↦
        ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, termFn σ₁ σ₂ G := by
      funext G
      by_cases hG : G ∈ A
      · simp only [mainTerm, Set.indicator_of_mem hG, termFn, hG, true_and]
      · dsimp only [mainTerm]
        rw [Set.indicator_of_notMem hG]
        symm
        refine Finset.sum_eq_zero fun σ₁ _ ↦ Finset.sum_eq_zero fun σ₂ _ ↦ ?_
        simp only [termFn, hG, false_and, ↓reduceIte]
    have hterm_int (σ₁ σ₂ : Fin N → Bool) :
        Integrable (termFn σ₁ σ₂) (stdGaussian (DisorderSpace N p)) := by
      have hmeas : Measurable (termFn σ₁ σ₂) := by
        by_cases hd : normHammingDist σ₁ σ₂ < s
        · simp only [termFn, hd, true_and]
          exact Measurable.ite (hA_meas.inter ((hSnear_meas σ₁).inter (hSnear_meas σ₂)))
            ((continuous_gibbsSingleton_sep γ β σ₁).measurable.mul
              (continuous_gibbsSingleton_sep γ β σ₂).measurable)
            measurable_const
        · simp only [termFn, hd, false_and, and_false, ↓reduceIte]
          exact measurable_const
      refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable
        (ae_of_all _ fun G ↦ ?_)
      have hnn : 0 ≤ termFn σ₁ σ₂ G := by
        dsimp [termFn]
        split_ifs
        · exact mul_nonneg measureReal_nonneg measureReal_nonneg
        · exact le_rfl
      have hle1 : termFn σ₁ σ₂ G ≤ 1 := by
        dsimp [termFn]
        split_ifs
        · exact (mul_le_mul measureReal_le_one measureReal_le_one
            measureReal_nonneg zero_le_one).trans_eq (one_mul 1)
        · exact zero_le_one
      rw [Real.norm_of_nonneg hnn]; exact hle1
    have hpair_le (σ₁ σ₂ : Fin N → Bool) (hd : normHammingDist σ₁ σ₂ < s) :
        ∫ G : DisorderSpace N p, termFn σ₁ σ₂ G ∂stdGaussian (DisorderSpace N p) ≤
          Real.exp ((N : ℝ) * (β ^ 2 * ((1 - 2 * normHammingDist σ₁ σ₂) ^ p /
            (1 + (1 - 2 * normHammingDist σ₁ σ₂) ^ p)) - 2 * Real.log 2 + η₀ / 2)) := by
      set x : ℝ := normHammingDist σ₁ σ₂
      have hx0 : 0 ≤ x := normHammingDist_nonneg σ₁ σ₂
      set u : ℝ := 1 - 2 * x
      have hu_ge : us ≤ u := by dsimp [us, u, x]; linarith
      have hu_pos : 0 < u := lt_of_lt_of_le hus_pos hu_ge
      have hu_le1 : u ≤ 1 := by dsimp [u, x]; linarith
      have hup_pos : 0 < u ^ p := pow_pos hu_pos p
      set lam : ℝ := β / (1 + u ^ p)
      have hlam_pos : 0 < lam := div_pos hβ_pos (by linarith)
      have hlam_le : lam ≤ β := div_le_self hβ_pos.le (by linarith)
      have hdom (G : DisorderSpace N p) :
          termFn σ₁ σ₂ G ≤
            Real.exp (-(N : ℝ) * (β ^ 2 + 2 * Real.log 2 - 2 * t) +
              2 * (β - lam) * (1 + ε) * β * (N : ℝ)) *
              Real.exp (lam * ⟪spinFeature (P := p) γ σ₁ + spinFeature (P := p) γ σ₂, G⟫) := by
        by_cases hcond : G ∈ A ∧ normHammingDist σ₁ σ₂ < s ∧ σ₁ ∈ Snear G ∧ σ₂ ∈ Snear G
        · rcases hcond with ⟨hGA, hdx, hS1, hS2⟩
          simp only [termFn, hGA, hdx, hS1, hS2, and_self, ↓reduceIte]
          have hZ_lo : Real.exp ((N : ℝ) * (β ^ 2 / 2 + Real.log 2 - t)) ≤ partitionFn γ β G := by
            rw [Set.mem_ofPred_eq, hξ, mul_one] at hGA
            have hmul := mul_le_mul_of_nonneg_left hGA hNpos.le
            rw [← mul_assoc, mul_one_div_cancel hNpos.ne', one_mul] at hmul
            exact (Real.exp_le_exp.mpr hmul).trans_eq (Real.exp_log (partitionFn_pos γ β G))
          have hZ2_lo : Real.exp ((N : ℝ) * (β ^ 2 + 2 * Real.log 2 - 2 * t)) ≤
              partitionFn γ β G ^ 2 := by
            calc Real.exp ((N : ℝ) * (β ^ 2 + 2 * Real.log 2 - 2 * t))
                = (Real.exp ((N : ℝ) * (β ^ 2 / 2 + Real.log 2 - t))) ^ 2 := by
                  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
              _ ≤ partitionFn γ β G ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hZ_lo 2
          have hH1 : hamiltonian γ G σ₁ ≤ (1 + ε) * ((N : ℝ) * β) := by
            dsimp only [Snear] at hS1
            rw [mem_energyNearLevelSet_iff, hξ, mul_one] at hS1
            exact (div_le_iff₀ (mul_pos hNpos hβ_pos)).mp (by linarith [(abs_le.mp hS1).2])
          have hH2 : hamiltonian γ G σ₂ ≤ (1 + ε) * ((N : ℝ) * β) := by
            dsimp only [Snear] at hS2
            rw [mem_energyNearLevelSet_iff, hξ, mul_one] at hS2
            exact (div_le_iff₀ (mul_pos hNpos hβ_pos)).mp (by linarith [(abs_le.mp hS2).2])
          have hH_sum : hamiltonian γ G σ₁ + hamiltonian γ G σ₂ ≤ 2 * (1 + ε) * β * (N : ℝ) := by
            linarith
          have hnum_le :
              Real.exp (β * (hamiltonian γ G σ₁ + hamiltonian γ G σ₂)) ≤
                Real.exp (2 * (β - lam) * (1 + ε) * β * (N : ℝ)) *
                  Real.exp (lam * ⟪spinFeature (P := p) γ σ₁ + spinFeature (P := p) γ σ₂, G⟫) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have hinner : ⟪spinFeature (P := p) γ σ₁ + spinFeature (P := p) γ σ₂, G⟫ =
                hamiltonian γ G σ₁ + hamiltonian γ G σ₂ := by
              rw [inner_add_left, hamiltonian_eq_inner_spinFeature,
                hamiltonian_eq_inner_spinFeature]
            rw [hinner]
            have hmul := mul_le_mul_of_nonneg_left hH_sum (sub_nonneg.mpr hlam_le)
            linarith
          calc (gibbsMeasure γ β G).real {σ₁} * (gibbsMeasure γ β G).real {σ₂}
              = Real.exp (β * (hamiltonian γ G σ₁ + hamiltonian γ G σ₂)) /
                  partitionFn γ β G ^ 2 := by
                rw [gibbsMeasure_real_singleton, gibbsMeasure_real_singleton, div_mul_div_comm,
                  ← Real.exp_add, sq]; congr 2; ring
            _ ≤ Real.exp (β * (hamiltonian γ G σ₁ + hamiltonian γ G σ₂)) /
                  Real.exp ((N : ℝ) * (β ^ 2 + 2 * Real.log 2 - 2 * t)) :=
                div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hZ2_lo
            _ = Real.exp (-(N : ℝ) * (β ^ 2 + 2 * Real.log 2 - 2 * t)) *
                  Real.exp (β * (hamiltonian γ G σ₁ + hamiltonian γ G σ₂)) := by
                rw [div_eq_mul_inv, ← Real.exp_neg]; ring_nf
            _ ≤ Real.exp (-(N : ℝ) * (β ^ 2 + 2 * Real.log 2 - 2 * t)) *
                  (Real.exp (2 * (β - lam) * (1 + ε) * β * (N : ℝ)) *
                    Real.exp (lam *
                      ⟪spinFeature (P := p) γ σ₁ + spinFeature (P := p) γ σ₂, G⟫)) :=
                mul_le_mul_of_nonneg_left hnum_le (Real.exp_pos _).le
            _ = _ := by rw [← mul_assoc, ← Real.exp_add]
        · simp only [termFn, hcond, ↓reduceIte]
          positivity
      have hmgf_int : Integrable (fun G : DisorderSpace N p ↦
          Real.exp (-(N : ℝ) * (β ^ 2 + 2 * Real.log 2 - 2 * t) +
            2 * (β - lam) * (1 + ε) * β * (N : ℝ)) *
            Real.exp (lam * ⟪spinFeature (P := p) γ σ₁ + spinFeature (P := p) γ σ₂, G⟫))
          (stdGaussian (DisorderSpace N p)) :=
        (integrable_exp_mul_inner_stdGaussian_sep _ lam).const_mul _
      have hint_step := integral_mono (hterm_int σ₁ σ₂) hmgf_int hdom
      rw [integral_const_mul, integral_exp_mul_inner_stdGaussian_sep, ← Real.exp_add] at hint_step
      refine hint_step.trans (Real.exp_le_exp.mpr ?_)
      have hnorm_sum :
          ‖spinFeature (P := p) γ σ₁ + spinFeature (P := p) γ σ₂‖ ^ 2 =
            2 * (N : ℝ) * (1 + u ^ p) := by
        rw [norm_add_sq_real, norm_spinFeature_sq hN1 hγ σ₁, norm_spinFeature_sq hN1 hγ σ₂,
          inner_spinFeature_eq hN1 hγ σ₁ σ₂, pSpinOverlap_eq_one_sub_two_normHammingDist hN1, hξ]
        dsimp only [γ]
        rw [pSpinCovSeries_purePSpinWeights hp2]
        dsimp [u, x]
        ring
      rw [hnorm_sum]
      have hlam_alg :
          -(β ^ 2 + 2 * Real.log 2 - 2 * t) + 2 * (β - lam) * β + lam ^ 2 * (1 + u ^ p) =
            β ^ 2 * (u ^ p / (1 + u ^ p)) - 2 * Real.log 2 + 2 * t := by
        have hden : 1 + u ^ p ≠ 0 := by linarith
        dsimp [lam]
        field_simp [hden]
        ring
      have hε_bound : 2 * (β - lam) * ε * β ≤ 2 * ε * β ^ 2 := by
        have h1 : β - lam ≤ β := by linarith
        nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * ε * β)]
      have hε_val : 2 * ε * β ^ 2 ≤ η₀ / 4 := by
        have hle : ε ≤ η₀ / (8 * β ^ 2) := min_le_right _ _
        have hβ2_pos : 0 < 8 * β ^ 2 := by positivity
        have := (le_div_iff₀ hβ2_pos).mp hle
        linarith
      have hexp_rew :
          -(N : ℝ) * (β ^ 2 + 2 * Real.log 2 - 2 * t) + 2 * (β - lam) * (1 + ε) * β * (N : ℝ) +
              2 * (N : ℝ) * (1 + u ^ p) * lam ^ 2 / 2 =
            (N : ℝ) * (-(β ^ 2 + 2 * Real.log 2 - 2 * t) + 2 * (β - lam) * β +
              lam ^ 2 * (1 + u ^ p) + 2 * (β - lam) * ε * β) := by
        ring
      rw [hexp_rew, hlam_alg]
      refine mul_le_mul_of_nonneg_left ?_ hNpos.le
      dsimp [u, x]
      linarith [show t = η₀ / 8 from rfl]
    rw [hmain_eq, integral_finsetSum _ fun σ₁ _ ↦
      integrable_finsetSum _ fun σ₂ _ ↦ hterm_int σ₁ σ₂]
    simp_rw [integral_finsetSum _ fun σ₂ _ ↦ hterm_int _ σ₂]
    have hrow_le (σ₁ : Fin N → Bool) :
        (∑ σ₂ : Fin N → Bool,
          ∫ G : DisorderSpace N p, termFn σ₁ σ₂ G ∂stdGaussian (DisorderSpace N p)) ≤
          ((N + 1 : ℕ) : ℝ) * Real.exp ((N : ℝ) * (-Real.log 2 - η₀ / 2)) := by
      have hby_slice :
          (∑ σ₂ : Fin N → Bool,
            ∫ G : DisorderSpace N p, termFn σ₁ σ₂ G ∂stdGaussian (DisorderSpace N p)) ≤
            ∑ k ∈ Finset.range (N + 1),
              ∑ _σ₂ ∈ Finset.univ.filter (fun σ₂ : Fin N → Bool ↦ hammingDist σ₁ σ₂ = k),
                if (k : ℝ) / (N : ℝ) < s then
                  Real.exp ((N : ℝ) * (β ^ 2 * ((1 - 2 * ((k : ℝ) / (N : ℝ))) ^ p /
                    (1 + (1 - 2 * ((k : ℝ) / (N : ℝ))) ^ p)) - 2 * Real.log 2 + η₀ / 2))
                else 0 := by
        have hpart := Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (Fin N → Bool))) (t := Finset.range (N + 1))
          (g := fun σ₂ ↦ hammingDist σ₁ σ₂)
          (fun σ₂ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
            (by simpa using hammingDist_le_card_fintype (x := σ₁) (y := σ₂))))
          (fun σ₂ ↦ ∫ G : DisorderSpace N p, termFn σ₁ σ₂ G ∂stdGaussian (DisorderSpace N p))
        rw [← hpart]
        refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun σ₂ hσ₂ ↦ ?_
        have hk_eq : normHammingDist σ₁ σ₂ = (k : ℝ) / (N : ℝ) := by
          rw [normHammingDist_def, (Finset.mem_filter.mp hσ₂).2]
        by_cases hd : normHammingDist σ₁ σ₂ < s
        · have hk_lt : (k : ℝ) / (N : ℝ) < s := hk_eq ▸ hd
          simpa [hk_lt, hk_eq] using hpair_le σ₁ σ₂ hd
        · have hk_not : ¬ ((k : ℝ) / (N : ℝ) < s) := by rwa [← hk_eq]
          simp only [hk_not, ↓reduceIte]
          have hterm_zero : termFn σ₁ σ₂ = 0 := by
            funext G; simp only [termFn, hd, false_and, and_false, ↓reduceIte, Pi.zero_apply]
          rw [hterm_zero]; simp
      refine hby_slice.trans ?_
      have hslice_le : ∀ k ∈ Finset.range (N + 1),
          (∑ _σ₂ ∈ Finset.univ.filter (fun σ₂ : Fin N → Bool ↦ hammingDist σ₁ σ₂ = k),
            if (k : ℝ) / (N : ℝ) < s then
              Real.exp ((N : ℝ) * (β ^ 2 * ((1 - 2 * ((k : ℝ) / (N : ℝ))) ^ p /
                (1 + (1 - 2 * ((k : ℝ) / (N : ℝ))) ^ p)) - 2 * Real.log 2 + η₀ / 2))
            else 0) ≤
            Real.exp ((N : ℝ) * (-Real.log 2 - η₀ / 2)) := by
        intro k hk
        have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Finset.sum_const, card_overlapSlice_sep σ₁, nsmul_eq_mul]
        split_ifs with hks
        · set x : ℝ := (k : ℝ) / (N : ℝ)
          have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg k) hNpos.le
          have hux : us ≤ 1 - 2 * x := by dsimp [us]; linarith
          have hmono_rat : us ^ p / (1 + us ^ p) ≤
              (1 - 2 * x) ^ p / (1 + (1 - 2 * x) ^ p) := by
            have hpow_le : us ^ p ≤ (1 - 2 * x) ^ p := pow_le_pow_left₀ hus_pos.le hux p
            have h1 : 0 < 1 + us ^ p := by positivity
            have h2 : 0 < 1 + (1 - 2 * x) ^ p := by
              have : 0 ≤ (1 - 2 * x) ^ p := pow_nonneg (hus_pos.le.trans hux) p
              linarith
            rw [div_le_div_iff₀ h1 h2]
            linarith [mul_le_mul_of_nonneg_right hpow_le zero_le_one]
          have hbin_trunc := purePSpin_trunc_exponent_le hp ⟨hx0, hks.le.trans hs_hi.le⟩
          have hexp_sum : Real.binEntropy x +
              (β ^ 2 * ((1 - 2 * x) ^ p / (1 + (1 - 2 * x) ^ p)) - 2 * Real.log 2 + η₀ / 2) ≤
              -Real.log 2 - η₀ / 2 := by
            have hgap_le :
                (β ^ 2 - Cp) * ((1 - 2 * x) ^ p / (1 + (1 - 2 * x) ^ p)) ≤ -η₀ := by
              have := mul_le_mul_of_nonneg_right hmono_rat hΔ_pos.le
              dsimp [η₀]
              linarith
            dsimp [Cp] at hgap_le
            linarith [hbin_trunc, hgap_le]
          calc (N.choose k : ℝ) *
                Real.exp ((N : ℝ) * (β ^ 2 * ((1 - 2 * x) ^ p / (1 + (1 - 2 * x) ^ p)) -
                  2 * Real.log 2 + η₀ / 2))
              ≤ Real.exp ((N : ℝ) * Real.binEntropy x) *
                  Real.exp ((N : ℝ) * (β ^ 2 * ((1 - 2 * x) ^ p / (1 + (1 - 2 * x) ^ p)) -
                    2 * Real.log 2 + η₀ / 2)) :=
                mul_le_mul_of_nonneg_right (Real.choose_le_exp_mul_binEntropy hN1 hk_le)
                  (Real.exp_pos _).le
            _ = Real.exp ((N : ℝ) * (Real.binEntropy x +
                  (β ^ 2 * ((1 - 2 * x) ^ p / (1 + (1 - 2 * x) ^ p)) -
                    2 * Real.log 2 + η₀ / 2))) := by
                rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp ((N : ℝ) * (-Real.log 2 - η₀ / 2)) :=
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hexp_sum hNpos.le)
        · rw [mul_zero]; exact (Real.exp_pos _).le
      calc (∑ k ∈ Finset.range (N + 1),
              ∑ _σ₂ ∈ Finset.univ.filter (fun σ₂ : Fin N → Bool ↦ hammingDist σ₁ σ₂ = k),
                if (k : ℝ) / (N : ℝ) < s then
                  Real.exp ((N : ℝ) * (β ^ 2 * ((1 - 2 * ((k : ℝ) / (N : ℝ))) ^ p /
                    (1 + (1 - 2 * ((k : ℝ) / (N : ℝ))) ^ p)) - 2 * Real.log 2 + η₀ / 2))
                else 0)
          ≤ ∑ _k ∈ Finset.range (N + 1), Real.exp ((N : ℝ) * (-Real.log 2 - η₀ / 2)) :=
            Finset.sum_le_sum hslice_le
        _ = ((N + 1 : ℕ) : ℝ) * Real.exp ((N : ℝ) * (-Real.log 2 - η₀ / 2)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
            ∫ G : DisorderSpace N p, termFn σ₁ σ₂ G ∂stdGaussian (DisorderSpace N p))
        ≤ ∑ _σ₁ : Fin N → Bool,
            ((N + 1 : ℕ) : ℝ) * Real.exp ((N : ℝ) * (-Real.log 2 - η₀ / 2)) :=
          Finset.sum_le_sum fun σ₁ _ ↦ hrow_le σ₁
      _ = (2 : ℝ) ^ N * (((N + 1 : ℕ) : ℝ) * Real.exp ((N : ℝ) * (-Real.log 2 - η₀ / 2))) := by
          simp [Finset.sum_const]
      _ = ((N + 1 : ℕ) : ℝ) * Real.exp (-(η₀ / 2) * (N : ℝ)) := by
          have h2eq : (2 : ℝ) ^ N = Real.exp ((N : ℝ) * Real.log 2) := by
            rw [mul_comm, Real.exp_mul, Real.exp_log zero_lt_two, Real.rpow_natCast]
          rw [h2eq]
          calc Real.exp ((N : ℝ) * Real.log 2) *
                (((N + 1 : ℕ) : ℝ) * Real.exp ((N : ℝ) * (-Real.log 2 - η₀ / 2)))
              = ((N + 1 : ℕ) : ℝ) *
                  (Real.exp ((N : ℝ) * Real.log 2) *
                    Real.exp ((N : ℝ) * (-Real.log 2 - η₀ / 2))) := by ring
            _ = ((N + 1 : ℕ) : ℝ) * Real.exp (-(η₀ / 2) * (N : ℝ)) := by
                rw [← Real.exp_add]; congr 2; ring
  have hcompl_int : Integrable (fun G : DisorderSpace N p ↦ (gibbsMeasure γ β G).real (Snear G)ᶜ)
      (stdGaussian (DisorderSpace N p)) :=
    integrable_gibbsMeasure_real_pred γ β (fun G ↦ (Snear G)ᶜ) fun σ ↦ (hSnear_meas σ).compl
  have hint_rhs : Integrable (fun G : DisorderSpace N p ↦
      mainTerm G + Aᶜ.indicator (fun _ ↦ (1 : ℝ)) G +
        2 * (gibbsMeasure γ β G).real (Snear G)ᶜ)
      (stdGaussian (DisorderSpace N p)) :=
    (hmain_int.add ((integrable_const (1 : ℝ)).indicator hA_meas.compl)).add
      (hcompl_int.const_mul 2)
  have hmono := integral_mono (integrable_gibbsProd_real γ β _) hint_rhs hpt_split
  have hadd1 :
      ∫ G : DisorderSpace N p,
        (mainTerm G + Aᶜ.indicator (fun _ ↦ (1 : ℝ)) G +
          2 * (gibbsMeasure γ β G).real (Snear G)ᶜ)
        ∂stdGaussian (DisorderSpace N p) =
        (∫ G : DisorderSpace N p, (mainTerm G + Aᶜ.indicator (fun _ ↦ (1 : ℝ)) G)
            ∂stdGaussian (DisorderSpace N p)) +
          ∫ G : DisorderSpace N p, 2 * (gibbsMeasure γ β G).real (Snear G)ᶜ
            ∂stdGaussian (DisorderSpace N p) :=
    integral_add (hmain_int.add ((integrable_const (1 : ℝ)).indicator hA_meas.compl))
      (hcompl_int.const_mul 2)
  have hadd2 :
      ∫ G : DisorderSpace N p, (mainTerm G + Aᶜ.indicator (fun _ ↦ (1 : ℝ)) G)
          ∂stdGaussian (DisorderSpace N p) =
        (∫ G : DisorderSpace N p, mainTerm G ∂stdGaussian (DisorderSpace N p)) +
          ∫ G : DisorderSpace N p, Aᶜ.indicator (fun _ ↦ (1 : ℝ)) G
            ∂stdGaussian (DisorderSpace N p) :=
    integral_add hmain_int ((integrable_const (1 : ℝ)).indicator hA_meas.compl)
  have hadd_rhs :
      ∫ G : DisorderSpace N p,
        (mainTerm G + Aᶜ.indicator (fun _ ↦ (1 : ℝ)) G +
          2 * (gibbsMeasure γ β G).real (Snear G)ᶜ)
        ∂stdGaussian (DisorderSpace N p) =
        (∫ G : DisorderSpace N p, mainTerm G ∂stdGaussian (DisorderSpace N p)) +
          (stdGaussian (DisorderSpace N p)).real Aᶜ +
          2 * ∫ G : DisorderSpace N p, (gibbsMeasure γ β G).real (Snear G)ᶜ
            ∂stdGaussian (DisorderSpace N p) := by
    rw [hadd1, hadd2, integral_indicator hA_meas.compl, setIntegral_const, smul_eq_mul, mul_one,
      integral_const_mul]
  have hmono' :
      ∫ G : DisorderSpace N p,
          ((gibbsMeasure γ β G).prod (gibbsMeasure γ β G)).real
            {q : (Fin N → Bool) × (Fin N → Bool) | normHammingDist q.1 q.2 < s}
          ∂stdGaussian (DisorderSpace N p) ≤
        ((N + 1 : ℕ) : ℝ) * Real.exp (-(η₀ / 2) * (N : ℝ)) +
          Real.exp (-c_fe * (N : ℝ)) + 2 * Real.exp (-c_typ * (N : ℝ)) := by
    linarith only [hmono, hadd_rhs, hmain_exp_le, hAc_prob, hcompl_exp]
  have he1 : Real.exp (-(η₀ / 2) * (N : ℝ)) ≤ Real.exp (-c_base * (N : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hNpos.le)
  have he2 : Real.exp (-c_fe * (N : ℝ)) ≤ Real.exp (-c_base * (N : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))) hNpos.le)
  have he3 : Real.exp (-c_typ * (N : ℝ)) ≤ Real.exp (-c_base * (N : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg ((min_le_right _ _).trans (min_le_right _ _))) hNpos.le)
  have hsum_base :
      ((N + 1 : ℕ) : ℝ) * Real.exp (-(η₀ / 2) * (N : ℝ)) +
          Real.exp (-c_fe * (N : ℝ)) + 2 * Real.exp (-c_typ * (N : ℝ)) ≤
        (1 + 1 * (N : ℝ)) * Real.exp (-c_base * (N : ℝ)) + 3 * Real.exp (-c_base * (N : ℝ)) := by
    have hcast : ((N + 1 : ℕ) : ℝ) = 1 + 1 * (N : ℝ) := by push_cast; ring
    have hm1 : ((N + 1 : ℕ) : ℝ) * Real.exp (-(η₀ / 2) * (N : ℝ)) ≤
        (1 + 1 * (N : ℝ)) * Real.exp (-c_base * (N : ℝ)) :=
      (mul_le_mul_of_nonneg_left he1 (Nat.cast_nonneg (N + 1))).trans_eq (by rw [hcast])
    linarith only [hm1, he2, he3]
  exact hmono'.trans (hsum_base.trans (hN₃ N hN_N₃))

/-- Convergence $\mathbb{E}\mu_{\beta, \mathbf{G}}^{\otimes 2}(d_N(\sigma_1, \sigma_2) < s) \to 0$
as $N \to \infty$ for the Ising pure $p$-spin model ($p \ge 4$) throughout
$0 \le \beta < (1 - 2^{-p})\sqrt{2\log 2}$ and $0 \le s < 1/2$. -/
theorem tendsto_expected_gibbsMeasure_prod_normHammingDist_lt {p : ℕ} (hp : 4 ≤ p)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ_hi : β < (1 - (2 : ℝ)⁻¹ ^ p) * Real.sqrt (2 * Real.log 2))
    {s : ℝ} (hs0 : 0 ≤ s) (hs_hi : s < 1 / 2) :
    Tendsto (fun N : ℕ ↦
      ∫ G : DisorderSpace N p,
        ((gibbsMeasure (purePSpinWeights p) β G).prod
          (gibbsMeasure (purePSpinWeights p) β G)).real
          {q : (Fin N → Bool) × (Fin N → Bool) | normHammingDist q.1 q.2 < s}
        ∂stdGaussian (DisorderSpace N p)) atTop (𝓝 0) := by
  obtain ⟨c, hc, N₀, -, hbound⟩ :=
    expected_gibbsMeasure_prod_normHammingDist_lt_le hp hβ0 hβ_hi hs0 hs_hi
  have h0 : Tendsto (fun N : ℕ ↦ Real.exp (-c * (N : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
  refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun _ _ ↦ integral_nonneg fun _ ↦
    measureReal_nonneg⟩) (eventually_atTop.mpr ⟨N₀, fun N hN ↦ hbound N hN⟩) h0

end Papers.arxiv_2412_03511
