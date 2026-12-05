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

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2412_03511.ShatteringClusters

import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalities
import Papers.arxiv_2412_03511.PurePSpinAnalytic

/-!
# Free-Energy Convexity and High-Temperature Replica Overlap Vanishing

Replica overlap identities, convexity of the finite-$N$ expected free energy, and vanishing of the
two-replica overlap throughout the annealed high-temperature regime $\beta < \beta_c$ (under
standard Lean axioms), supporting Remark 4.1 (`rmk:separation`) of Ahmed El Alaoui,
*Near-optimal shattering in the Ising pure $p$-spin and rarity of solutions returned by stable
algorithms* (`arXiv:2412.03511`).

## Main declarations

- `Papers.arxiv_2412_03511.gibbsMeasure_prod_real_eq_sum`,
  `Papers.arxiv_2412_03511.integral_gibbsMeasure_prod_eq_sum`,
  `Papers.arxiv_2412_03511.integrable_gibbsMeasure_real_pred`,
  `Papers.arxiv_2412_03511.integrable_gibbsProd_real`:
  discrete product Gibbs sums and disorder-space integrability.
- `Papers.arxiv_2412_03511.expected_gibbsMeasure_prod_normHammingDist_lt_zero_beta`:
  exponential decay at $\beta = 0$ for $0 \le s < 1/2$.
- `Papers.arxiv_2412_03511.convexOn_freeEnergy`:
  convexity of $\beta \mapsto \frac{1}{N}\mathbb{E}\log Z_N(\beta)$ on $\mathbb{R}$.
- `Papers.arxiv_2412_03511.expected_gibbsMeasure_prod_covSeries_overlap`:
  exact Gaussian integration-by-parts replica overlap identity
  $\mathbb{E}\mu_{\beta,\mathbf{G}}^{\otimes 2}[\xi(\langle\sigma_1,\sigma_2\rangle/N)] =
  \xi(1) - \beta^{-1} \frac{\mathrm{d}}{\mathrm{d}\beta}\bigl(\frac{1}{N}\mathbb{E}\log
  Z_N(\beta)\bigr)$.
- `Papers.arxiv_2412_03511.tendsto_expected_gibbsMeasure_prod_covSeries_overlap`:
  annealed-phase convergence $\mathbb{E}\mu_{\beta,\mathbf{G}}^{\otimes 2}[\xi(R_{1,2})] \to 0$
  for every finite-degree mixture and $0 < \beta < \beta_c$.
- `Papers.arxiv_2412_03511.tendsto_expected_gibbsMeasure_prod_normHammingDist_lt_of_even`:
  vanishing $\mathbb{E}\mu_{\beta,\mathbf{G}}^{\otimes 2}(d_N(\sigma_1, \sigma_2) < s) \to 0$
  for every even finite-degree mixture, $0 \le \beta < \beta_c$, and $0 \le s < 1/2$.

## Source correspondence

- `main.tex` (`arXiv:2412.03511`):
  - Section 4, Remark 4.1 (`rmk:separation`), lines 475–478.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_03511

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Product Gibbs measure sums and disorder integrability -/

private lemma continuous_gibbsSingleton_rep {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ) (σ : Fin N → Bool) :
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

/-- Explicit finite-sum expansion of `(μ ⊗ μ).real S` for the Gibbs measure `gibbsMeasure γ β G`.
-/
theorem gibbsMeasure_prod_real_eq_sum {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ)
    (G : DisorderSpace N P) (S : Set ((Fin N → Bool) × (Fin N → Bool))) :
    ((gibbsMeasure γ β G).prod (gibbsMeasure γ β G)).real S =
      ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
        S.indicator (fun q ↦ (gibbsMeasure γ β G).real {q.1} * (gibbsMeasure γ β G).real {q.2})
          (σ₁, σ₂) := by
  have hreal : ((gibbsMeasure γ β G).prod (gibbsMeasure γ β G)).real S =
      ∫ q : (Fin N → Bool) × (Fin N → Bool), S.indicator (fun _ ↦ (1 : ℝ)) q
        ∂((gibbsMeasure γ β G).prod (gibbsMeasure γ β G)) := by
    rw [integral_indicator (MeasurableSet.of_discrete), setIntegral_const, smul_eq_mul, mul_one]
  rw [hreal, integral_prod _ (Integrable.of_finite)]
  have hinner (σ₁ : Fin N → Bool) :
      (∫ σ₂ : Fin N → Bool, S.indicator (fun _ ↦ (1 : ℝ)) (σ₁, σ₂) ∂(gibbsMeasure γ β G)) =
        ∑ σ₂ : Fin N → Bool,
          (gibbsMeasure γ β G).real {σ₂} * S.indicator (fun _ ↦ (1 : ℝ)) (σ₁, σ₂) := by
    rw [integral_fintype (Integrable.of_finite)]
    rfl
  simp_rw [hinner]
  rw [integral_fintype (Integrable.of_finite)]
  refine Fintype.sum_congr _ _ fun σ₁ ↦ ?_
  rw [smul_eq_mul, Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun σ₂ ↦ ?_
  by_cases hmem : (σ₁, σ₂) ∈ S
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, mul_one, mul_comm]
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, mul_zero, mul_zero]

/-- Explicit finite-sum expansion of `∫ q, f q ∂(μ ⊗ μ)` for `gibbsMeasure γ β G`. -/
theorem integral_gibbsMeasure_prod_eq_sum {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ)
    (G : DisorderSpace N P) (f : (Fin N → Bool) × (Fin N → Bool) → ℝ) :
    ∫ q : (Fin N → Bool) × (Fin N → Bool), f q
        ∂((gibbsMeasure γ β G).prod (gibbsMeasure γ β G)) =
      ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
        (gibbsMeasure γ β G).real {σ₁} * (gibbsMeasure γ β G).real {σ₂} * f (σ₁, σ₂) := by
  rw [integral_prod _ (Integrable.of_finite)]
  have hinner (σ₁ : Fin N → Bool) :
      (∫ σ₂ : Fin N → Bool, f (σ₁, σ₂) ∂(gibbsMeasure γ β G)) =
        ∑ σ₂ : Fin N → Bool, (gibbsMeasure γ β G).real {σ₂} * f (σ₁, σ₂) := by
    rw [integral_fintype (Integrable.of_finite)]
    rfl
  simp_rw [hinner]
  rw [integral_fintype (Integrable.of_finite)]
  refine Fintype.sum_congr _ _ fun σ₁ ↦ ?_
  rw [smul_eq_mul, Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun σ₂ ↦ ?_
  ring

/-- Disorder-space integrability of `(gibbsMeasure γ β G).real (S G)` for spin-wise measurable
families `S`. -/
theorem integrable_gibbsMeasure_real_pred {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ)
    (S : DisorderSpace N P → Set (Fin N → Bool))
    (hS : ∀ σ : Fin N → Bool, MeasurableSet {G : DisorderSpace N P | σ ∈ S G}) :
    Integrable (fun G : DisorderSpace N P ↦ (gibbsMeasure γ β G).real (S G))
      (stdGaussian (DisorderSpace N P)) := by
  classical
  have hsum : (fun G : DisorderSpace N P ↦ (gibbsMeasure γ β G).real (S G)) =
      fun G ↦ ∑ σ : Fin N → Bool, if σ ∈ S G then (gibbsMeasure γ β G).real {σ} else 0 := by
    ext G; rw [gibbsMeasure_real_apply, Finset.sum_div]
    refine Fintype.sum_congr _ _ fun σ ↦ ?_
    by_cases hmem : σ ∈ S G
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h), Set.indicator_of_mem hmem,
        ← gibbsMeasure_real_singleton]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem), Set.indicator_of_notMem hmem, zero_div]
  have hmeas : Measurable (fun G : DisorderSpace N P ↦ (gibbsMeasure γ β G).real (S G)) := by
    rw [hsum]
    refine Finset.measurable_sum _ fun σ _ ↦ Measurable.ite (hS σ) ?_ measurable_const
    exact (continuous_gibbsSingleton_rep γ β σ).measurable
  refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

/-- Disorder-space integrability of `((gibbsMeasure γ β G).prod (gibbsMeasure γ β G)).real S`. -/
theorem integrable_gibbsProd_real {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ)
    (S : Set ((Fin N → Bool) × (Fin N → Bool))) :
    Integrable (fun G : DisorderSpace N P ↦
        ((gibbsMeasure γ β G).prod (gibbsMeasure γ β G)).real S)
      (stdGaussian (DisorderSpace N P)) := by
  classical
  have heq : (fun G : DisorderSpace N P ↦
        ((gibbsMeasure γ β G).prod (gibbsMeasure γ β G)).real S) =
      fun G ↦ ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
        if (σ₁, σ₂) ∈ S then
          (gibbsMeasure γ β G).real {σ₁} * (gibbsMeasure γ β G).real {σ₂}
        else 0 := by
    funext G
    rw [gibbsMeasure_prod_real_eq_sum]
    refine Finset.sum_congr rfl fun σ₁ _ ↦ Finset.sum_congr rfl fun σ₂ _ ↦ ?_
    rw [Set.indicator_apply]
  rw [heq]
  have hcont : Continuous (fun G : DisorderSpace N P ↦
      ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
        if (σ₁, σ₂) ∈ S then
          (gibbsMeasure γ β G).real {σ₁} * (gibbsMeasure γ β G).real {σ₂}
        else 0) := by
    refine continuous_finsetSum _ fun σ₁ _ ↦ continuous_finsetSum _ fun σ₂ _ ↦ ?_
    by_cases hmem : (σ₁, σ₂) ∈ S
    · simp only [hmem, ↓reduceIte]
      exact (continuous_gibbsSingleton_rep γ β σ₁).mul (continuous_gibbsSingleton_rep γ β σ₂)
    · simp only [hmem, ↓reduceIte]
      exact continuous_const
  refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
  rw [← congr_fun heq G, Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

/-! ### Exponential decay at $\beta = 0$ -/

private lemma eventually_lin_exp_le_rep {a₀ a₁ b c r : ℝ} (hb : r < b) :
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

private lemma log_two_sub_binEntropy_pos_of_lt_half {s : ℝ} (hs0 : 0 ≤ s) (hs_hi : s < 1 / 2) :
    0 < Real.log 2 - Real.binEntropy s := by
  have hbound := purePSpin_trunc_exponent_le (p := 4) le_rfl ⟨hs0, hs_hi.le⟩
  have hpos1 : (0 : ℝ) < (1 - (2 : ℝ)⁻¹ ^ 4) ^ 2 * (2 * Real.log 2) := by
    have hlog2 := Real.log_pos one_lt_two
    have hp4 : (2 : ℝ)⁻¹ ^ 4 < 1 := by norm_num
    positivity
  have hpos2 : 0 < (1 - 2 * s) ^ 4 / (1 + (1 - 2 * s) ^ 4) := by
    have h12s : 0 < 1 - 2 * s := by linarith
    positivity
  exact lt_of_lt_of_le (mul_pos hpos1 hpos2) hbound

/-- Exponential decay of
$\mathbb{E}\mu_{0, \mathbf{G}}^{\otimes 2}(d_N(\sigma_1, \sigma_2) < s)$ at infinite temperature
$\beta = 0$ for all $0 \le s < 1/2$. -/
theorem expected_gibbsMeasure_prod_normHammingDist_lt_zero_beta {P : ℕ} (γ : ℕ → ℝ)
    {s : ℝ} (hs0 : 0 ≤ s) (hs_hi : s < 1 / 2) :
    ∃ c > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∫ G : DisorderSpace N P,
        ((gibbsMeasure γ 0 G).prod (gibbsMeasure γ 0 G)).real
          {q : (Fin N → Bool) × (Fin N → Bool) | normHammingDist q.1 q.2 < s}
        ∂stdGaussian (DisorderSpace N P) ≤ Real.exp (-c * (N : ℝ)) := by
  classical
  set η : ℝ := Real.log 2 - Real.binEntropy s
  have hη_pos : 0 < η := log_two_sub_binEntropy_pos_of_lt_half hs0 hs_hi
  set c : ℝ := η / 2
  have hc_pos : 0 < c := half_pos hη_pos
  have hc_lt : c < η := half_lt_self hη_pos
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (eventually_lin_exp_le_rep (a₀ := 1) (a₁ := 1) (c := 0) hc_lt)
  refine ⟨c, hc_pos, max N₁ 1, le_max_right _ _, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hpt (G : DisorderSpace N P) :
      ((gibbsMeasure γ 0 G).prod (gibbsMeasure γ 0 G)).real
          {q : (Fin N → Bool) × (Fin N → Bool) | normHammingDist q.1 q.2 < s} ≤
        ((N + 1 : ℕ) : ℝ) * Real.exp (-η * (N : ℝ)) := by
    rw [gibbsMeasure_prod_real_eq_sum]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    have hsing (σ : Fin N → Bool) : (gibbsMeasure γ 0 G).real {σ} = (2 : ℝ)⁻¹ ^ N := by
      rw [gibbsMeasure_real_singleton, zero_mul, Real.exp_zero, partitionFn_zero_beta,
        one_div, inv_pow]
    simp_rw [hsing]
    have hbound_row (σ₁ : Fin N → Bool) :
        (∑ σ₂ : Fin N → Bool,
          if normHammingDist σ₁ σ₂ < s then (2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹ ^ N else 0) ≤
          (2 : ℝ)⁻¹ ^ (2 * N) *
            (((N + 1 : ℕ) : ℝ) * Real.exp ((N : ℝ) * Real.binEntropy s)) := by
      have hsub : (∑ σ₂ : Fin N → Bool,
          if normHammingDist σ₁ σ₂ < s then (2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹ ^ N else 0) ≤
          ∑ σ₂ : Fin N → Bool,
            if normHammingDist σ₁ σ₂ ≤ s then (2 : ℝ)⁻¹ ^ (2 * N) else 0 := by
        refine Finset.sum_le_sum fun σ₂ _ ↦ ?_
        split_ifs with h1 h2 h2
        · rw [two_mul, pow_add]
        · exact absurd h1.le h2
        · positivity
        · exact le_rfl
      have hcard := card_normHammingBall_le hN1 σ₁ hs0 hs_hi.le
      calc (∑ σ₂ : Fin N → Bool,
              if normHammingDist σ₁ σ₂ < s then (2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹ ^ N else 0)
          ≤ ((Finset.univ.filter fun σ₂ : Fin N → Bool ↦ normHammingDist σ₁ σ₂ ≤ s).card : ℝ) *
              (2 : ℝ)⁻¹ ^ (2 * N) := by
            refine hsub.trans_eq ?_
            simp [Finset.sum_ite]
        _ ≤ (((N + 1 : ℕ) : ℝ) * Real.exp ((N : ℝ) * Real.binEntropy s)) *
              (2 : ℝ)⁻¹ ^ (2 * N) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = _ := by ring
    calc (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
            if normHammingDist σ₁ σ₂ < s then (2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹ ^ N else 0)
        ≤ ∑ _σ₁ : Fin N → Bool, (2 : ℝ)⁻¹ ^ (2 * N) *
            (((N + 1 : ℕ) : ℝ) * Real.exp ((N : ℝ) * Real.binEntropy s)) :=
          Finset.sum_le_sum fun σ₁ _ ↦ hbound_row σ₁
      _ = (2 : ℝ) ^ N * ((2 : ℝ)⁻¹ ^ (2 * N) *
            (((N + 1 : ℕ) : ℝ) * Real.exp ((N : ℝ) * Real.binEntropy s))) := by
          simp [Finset.sum_const]
      _ = ((N + 1 : ℕ) : ℝ) * Real.exp (-η * (N : ℝ)) := by
          have h2inv : (2 : ℝ) ^ N * (2 : ℝ)⁻¹ ^ (2 * N) = (2 : ℝ)⁻¹ ^ N := by
            rw [two_mul, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero,
              one_pow, one_mul]
          have hlog2 : (2 : ℝ)⁻¹ ^ N = Real.exp (-(N : ℝ) * Real.log 2) := by
            rw [inv_pow, ← Real.exp_log (pow_pos zero_lt_two N), Real.log_pow, ← Real.exp_neg]
            congr 1; ring
          rw [← mul_assoc ((2 : ℝ) ^ N), h2inv, hlog2]
          calc Real.exp (-(N : ℝ) * Real.log 2) *
                (((N + 1 : ℕ) : ℝ) * Real.exp ((N : ℝ) * Real.binEntropy s))
              = ((N + 1 : ℕ) : ℝ) *
                  (Real.exp (-(N : ℝ) * Real.log 2) * Real.exp ((N : ℝ) * Real.binEntropy s)) := by
                ring
            _ = ((N + 1 : ℕ) : ℝ) * Real.exp (-η * (N : ℝ)) := by
                rw [← Real.exp_add]; congr 2; dsimp [η]; ring
  calc ∫ G : DisorderSpace N P,
        ((gibbsMeasure γ 0 G).prod (gibbsMeasure γ 0 G)).real
          {q : (Fin N → Bool) × (Fin N → Bool) | normHammingDist q.1 q.2 < s}
        ∂stdGaussian (DisorderSpace N P)
      ≤ ∫ _G : DisorderSpace N P, (((N + 1 : ℕ) : ℝ) * Real.exp (-η * (N : ℝ)))
          ∂stdGaussian (DisorderSpace N P) :=
        integral_mono (integrable_gibbsProd_real γ 0 _) (integrable_const _) hpt
    _ = ((N + 1 : ℕ) : ℝ) * Real.exp (-η * (N : ℝ)) := by simp
    _ ≤ Real.exp (-c * (N : ℝ)) := by
        simpa [Nat.cast_add, Nat.cast_one, add_comm, one_mul] using
          hN₁ N ((le_max_left _ _).trans hN)

/-! ### Free-energy convexity and annealed-phase overlap vanishing -/

/-- Convexity of $\beta \mapsto \frac{1}{N}\mathbb{E}\log Z_N(\beta)$ on $\mathbb{R}$ for every
$N \in \mathbb{N}$ and finite-degree mixture $\gamma$. -/
theorem convexOn_freeEnergy (N P : ℕ) {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ) :
    ConvexOn ℝ univ (freeEnergy N P γ) := by
  refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
  have hpt (G : DisorderSpace N P) :
      Real.log (partitionFn γ (a * β₁ + b * β₂) G) ≤
        a * Real.log (partitionFn γ β₁ G) + b * Real.log (partitionFn γ β₂ G) := by
    set Z₁ : ℝ := partitionFn γ β₁ G
    set Z₂ : ℝ := partitionFn γ β₂ G
    have hZ₁ : 0 < Z₁ := partitionFn_pos γ β₁ G
    have hZ₂ : 0 < Z₂ := partitionFn_pos γ β₂ G
    have hZ_sum : partitionFn γ (a * β₁ + b * β₂) G / (Z₁ ^ a * Z₂ ^ b) ≤ 1 := by
      have hdiv_eq : partitionFn γ (a * β₁ + b * β₂) G / (Z₁ ^ a * Z₂ ^ b) =
          ∑ σ : Fin N → Bool,
            (Real.exp (β₁ * hamiltonian γ G σ) / Z₁) ^ a *
              (Real.exp (β₂ * hamiltonian γ G σ) / Z₂) ^ b := by
        rw [partitionFn_def, Finset.sum_div]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Real.div_rpow (Real.exp_pos _).le hZ₁.le,
          Real.div_rpow (Real.exp_pos _).le hZ₂.le,
          div_mul_div_comm, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
        congr 2; ring
      rw [hdiv_eq]
      have hs1 : (∑ σ : Fin N → Bool, Real.exp (β₁ * hamiltonian γ G σ) / Z₁) = 1 := by
        rw [← Finset.sum_div, ← partitionFn_def, div_self hZ₁.ne']
      have hs2 : (∑ σ : Fin N → Bool, Real.exp (β₂ * hamiltonian γ G σ) / Z₂) = 1 := by
        rw [← Finset.sum_div, ← partitionFn_def, div_self hZ₂.ne']
      calc (∑ σ : Fin N → Bool,
              (Real.exp (β₁ * hamiltonian γ G σ) / Z₁) ^ a *
                (Real.exp (β₂ * hamiltonian γ G σ) / Z₂) ^ b)
          ≤ ∑ σ : Fin N → Bool,
              (a * (Real.exp (β₁ * hamiltonian γ G σ) / Z₁) +
                b * (Real.exp (β₂ * hamiltonian γ G σ) / Z₂)) := by
            refine Finset.sum_le_sum fun σ _ ↦
              Real.geom_mean_le_arith_mean2_weighted ha hb
                (div_nonneg (Real.exp_pos _).le hZ₁.le)
                (div_nonneg (Real.exp_pos _).le hZ₂.le) hab
        _ = a * (∑ σ : Fin N → Bool, Real.exp (β₁ * hamiltonian γ G σ) / Z₁) +
              b * (∑ σ : Fin N → Bool, Real.exp (β₂ * hamiltonian γ G σ) / Z₂) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ = 1 := by rw [hs1, hs2]; linarith
    have hZ_le : partitionFn γ (a * β₁ + b * β₂) G ≤ Z₁ ^ a * Z₂ ^ b :=
      (div_le_one (mul_pos (Real.rpow_pos_of_pos hZ₁ a) (Real.rpow_pos_of_pos hZ₂ b))).mp hZ_sum
    have hlog := Real.log_le_log (partitionFn_pos γ _ G) hZ_le
    rwa [Real.log_mul (Real.rpow_pos_of_pos hZ₁ a).ne' (Real.rpow_pos_of_pos hZ₂ b).ne',
      Real.log_rpow hZ₁, Real.log_rpow hZ₂] at hlog
  have hint_lhs := integrable_log_partitionFn N P hγ (a * β₁ + b * β₂)
  have hint_rhs : Integrable (fun G : DisorderSpace N P ↦
      a * Real.log (partitionFn γ β₁ G) + b * Real.log (partitionFn γ β₂ G))
      (stdGaussian (DisorderSpace N P)) :=
    ((integrable_log_partitionFn N P hγ β₁).const_mul a).add
      ((integrable_log_partitionFn N P hγ β₂).const_mul b)
  have hint_le := integral_mono hint_lhs hint_rhs hpt
  rw [integral_add ((integrable_log_partitionFn N P hγ β₁).const_mul a)
      ((integrable_log_partitionFn N P hγ β₂).const_mul b),
    integral_const_mul, integral_const_mul] at hint_le
  simp only [freeEnergy_def, smul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left hint_le (one_div_nonneg.mpr (Nat.cast_nonneg N))
  linarith

private lemma norm_gibbsMeanFeature_sq_eq {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) (β : ℝ) (G : DisorderSpace N P) :
    ‖∑ σ : Fin N → Bool, (gibbsMeasure γ β G).real {σ} • spinFeature (P := P) γ σ‖ ^ 2 =
      (N : ℝ) * ∫ q : (Fin N → Bool) × (Fin N → Bool),
        pSpinCovSeries γ (pSpinOverlap q.1 q.2)
        ∂((gibbsMeasure γ β G).prod (gibbsMeasure γ β G)) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, inner_spinFeature_eq hN hγ]
  rw [integral_gibbsMeasure_prod_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ₂ _ ↦ ?_
  ring

/-- Nonnegativity $\mathbb{E}\mu_{\beta, \mathbf{G}}^{\otimes 2}[\xi(\langle\sigma_1,
\sigma_2\rangle/N)] \ge 0$ for every $N \ge 1$ and finite-degree mixture $\gamma$ (from
positive semidefiniteness of the overlap covariance Gram kernel). -/
theorem expected_gibbsMeasure_prod_covSeries_overlap_nonneg {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) (β : ℝ) :
    0 ≤ ∫ G : DisorderSpace N P,
      (∫ q : (Fin N → Bool) × (Fin N → Bool),
        pSpinCovSeries γ (pSpinOverlap q.1 q.2)
        ∂((gibbsMeasure γ β G).prod (gibbsMeasure γ β G)))
      ∂stdGaussian (DisorderSpace N P) := by
  refine integral_nonneg fun G ↦ ?_
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmul : 0 ≤ (N : ℝ) * ∫ q : (Fin N → Bool) × (Fin N → Bool),
      pSpinCovSeries γ (pSpinOverlap q.1 q.2)
      ∂((gibbsMeasure γ β G).prod (gibbsMeasure γ β G)) := by
    rw [← norm_gibbsMeanFeature_sq_eq hN hγ β G]
    exact sq_nonneg _
  exact nonneg_of_mul_nonneg_right hmul hNpos

/-- Exact replica overlap identity
$\mathbb{E}\mu_{\beta, \mathbf{G}}^{\otimes 2}[\xi(\langle\sigma_1,\sigma_2\rangle/N)] =
\xi(1) - \beta^{-1} \frac{\mathrm{d}}{\mathrm{d}\beta}\bigl(\frac{1}{N}\mathbb{E}\log
Z_N(\beta)\bigr)$ for $N \ge 1$ and $\beta \ne 0$. -/
theorem expected_gibbsMeasure_prod_covSeries_overlap {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) {β : ℝ} (hβ : β ≠ 0) :
    ∫ G : DisorderSpace N P,
        (∫ q : (Fin N → Bool) × (Fin N → Bool),
          pSpinCovSeries γ (pSpinOverlap q.1 q.2)
          ∂((gibbsMeasure γ β G).prod (gibbsMeasure γ β G)))
        ∂stdGaussian (DisorderSpace N P) =
      pSpinCovSeries γ 1 - deriv (freeEnergy N P γ) β / β := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hderiv := deriv_freeEnergy_eq hN hγ β
  simp_rw [norm_gibbsMeanFeature_sq_eq hN hγ β] at hderiv
  rw [integral_const_mul] at hderiv
  have hrew : (β / (N : ℝ)) * ((N : ℝ) * ∫ G : DisorderSpace N P,
      (∫ q : (Fin N → Bool) × (Fin N → Bool),
        pSpinCovSeries γ (pSpinOverlap q.1 q.2)
        ∂((gibbsMeasure γ β G).prod (gibbsMeasure γ β G)))
      ∂stdGaussian (DisorderSpace N P)) =
      β * ∫ G : DisorderSpace N P,
        (∫ q : (Fin N → Bool) × (Fin N → Bool),
          pSpinCovSeries γ (pSpinOverlap q.1 q.2)
          ∂((gibbsMeasure γ β G).prod (gibbsMeasure γ β G)))
        ∂stdGaussian (DisorderSpace N P) := by
    field_simp [hNpos.ne']
  rw [hrew] at hderiv
  field_simp [hβ]
  linarith

/-- Convergence $\mathbb{E}\mu_{\beta, \mathbf{G}}^{\otimes 2}[\xi(\langle\sigma_1,
\sigma_2\rangle/N)] \to 0$ as $N \to \infty$ for every finite-degree mixture $\gamma$ and every
$0 < \beta < \beta_c$. -/
theorem tendsto_expected_gibbsMeasure_prod_covSeries_overlap {P : ℕ} {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) {β : ℝ} (hβ0 : 0 < β) (hβc : β < criticalInvTemp P γ) :
    Tendsto (fun N : ℕ ↦
      ∫ G : DisorderSpace N P,
        (∫ q : (Fin N → Bool) × (Fin N → Bool),
          pSpinCovSeries γ (pSpinOverlap q.1 q.2)
          ∂((gibbsMeasure γ β G).prod (gibbsMeasure γ β G)))
        ∂stdGaussian (DisorderSpace N P)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ξ₁ : ℝ := pSpinCovSeries γ 1
  have hξ_pos : 0 < ξ₁ := hγ.covSeries_one_pos
  set h : ℝ := min (β / 2) (ε * β / (2 * ξ₁))
  have hh_pos : 0 < h := lt_min (half_pos hβ0) (by positivity)
  have hh_lt_β : h < β := (min_le_left _ _).trans_lt (half_lt_self hβ0)
  have hh_le_eps : h ≤ ε * β / (2 * ξ₁) := min_le_right _ _
  have hβh_pos : 0 < β - h := sub_pos.mpr hh_lt_β
  have hβh_lt_c : β - h < criticalInvTemp P γ := (sub_lt_self β hh_pos).trans hβc
  have hfe1 := hasAnnealedFreeEnergyLimit_of_lt_criticalInvTemp hγ hβ0.le hβc
  have hfe2 := hasAnnealedFreeEnergyLimit_of_lt_criticalInvTemp hγ hβh_pos.le hβh_lt_c
  rw [hasAnnealedFreeEnergyLimit_iff] at hfe1 hfe2
  have hslope_lim : Tendsto (fun N : ℕ ↦ (freeEnergy N P γ β - freeEnergy N P γ (β - h)) / h)
      atTop (𝓝 ((β - h / 2) * ξ₁)) := by
    have hlim : Tendsto (fun N : ℕ ↦ (freeEnergy N P γ β - freeEnergy N P γ (β - h)) / h)
        atTop (𝓝 (((β ^ 2 * ξ₁ / 2 + Real.log 2) -
          ((β - h) ^ 2 * ξ₁ / 2 + Real.log 2)) / h)) :=
      (hfe1.sub hfe2).div_const h
    have halg : ((β ^ 2 * ξ₁ / 2 + Real.log 2) - ((β - h) ^ 2 * ξ₁ / 2 + Real.log 2)) / h =
        (β - h / 2) * ξ₁ := by
      field_simp [hh_pos.ne']
      ring
    exact halg ▸ hlim
  have htarget_lt : (ξ₁ - ε) * β < (β - h / 2) * ξ₁ := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 2 * ξ₁)).mp hh_le_eps
    have h1 : h * ξ₁ ≤ ε * β / 2 := by linarith
    nlinarith [mul_pos hε hβ0]
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hslope_lim.eventually (lt_mem_nhds htarget_lt))
  refine ⟨max N₁ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hslope_gt := hN₁ N ((le_max_left _ _).trans hN)
  have hconv := (convexOn_freeEnergy N P hγ).slope_le_deriv (mem_univ (β - h)) (mem_univ β)
    (sub_lt_self β hh_pos) (hasDerivAt_freeEnergy hN1 hγ β).differentiableAt
  rw [slope_def_field, show β - (β - h) = h by ring] at hconv
  have hderiv_gt : (ξ₁ - ε) * β < deriv (freeEnergy N P γ) β := hslope_gt.trans_le hconv
  have hdiv_gt : ξ₁ - ε < deriv (freeEnergy N P γ) β / β := (lt_div_iff₀ hβ0).mpr hderiv_gt
  have hid := expected_gibbsMeasure_prod_covSeries_overlap hN1 hγ hβ0.ne'
  have hnn := expected_gibbsMeasure_prod_covSeries_overlap_nonneg hN1 hγ β
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  change _ < ε
  rw [hid]
  dsimp [ξ₁] at hdiv_gt
  linarith

private lemma IsFiniteMixture.covSeries_pos_of_pos {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ)
    {x : ℝ} (hx : 0 < x) : 0 < pSpinCovSeries γ x := by
  by_contra hle
  push Not at hle
  rw [hγ.covSeries_eq_sum_range x] at hle
  have hterm_nn : ∀ k ∈ Finset.range (P - 1), 0 ≤ (γ (k + 2)) ^ 2 * x ^ (k + 2) :=
    fun k _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hx.le _)
  have hall_zero : ∀ k ∈ Finset.range (P - 1), (γ (k + 2)) ^ 2 * x ^ (k + 2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp (le_antisymm hle (Finset.sum_nonneg hterm_nn))
  have hγ_zero : ∀ k ∈ Finset.range (P - 1), (γ (k + 2)) ^ 2 * (1 : ℝ) ^ (k + 2) = 0 := by
    intro k hk
    have hk0 := hall_zero k hk
    have hx_ne : x ^ (k + 2) ≠ 0 := (pow_pos hx (k + 2)).ne'
    rcases mul_eq_zero.mp hk0 with h | h
    · simp [h]
    · exact absurd h hx_ne
  have h1 := hγ.covSeries_one_pos
  rw [hγ.covSeries_eq_sum_range 1] at h1
  linarith [Finset.sum_eq_zero hγ_zero]

private lemma IsFiniteMixture.covSeries_nonneg_of_even {P : ℕ} {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) (heven : ∀ k : ℕ, Odd k → γ k = 0) (x : ℝ) :
    0 ≤ pSpinCovSeries γ x := by
  rw [hγ.covSeries_eq_sum_range x]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rcases Nat.even_or_odd (k + 2) with ⟨m, hm⟩ | hodd
  · have hx_nn : 0 ≤ x ^ (k + 2) := by
      rw [hm, ← two_mul, mul_comm 2 m, pow_mul]
      exact sq_nonneg (x ^ m)
    exact mul_nonneg (sq_nonneg _) hx_nn
  · simp [heven (k + 2) hodd]

/-- Vanishing $\mathbb{E}\mu_{\beta, \mathbf{G}}^{\otimes 2}(d_N(\sigma_1, \sigma_2) < s) \to 0$
throughout $0 \le \beta < \beta_c$ and $0 \le s < 1/2$ for every even finite-degree mixture
$\gamma$ (Remark 4.1 / Chen-type replica overlap concentration). -/
theorem tendsto_expected_gibbsMeasure_prod_normHammingDist_lt_of_even {P : ℕ} {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) (heven : ∀ k : ℕ, Odd k → γ k = 0) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβc : β < criticalInvTemp P γ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1 / 2) :
    Tendsto (fun N : ℕ ↦
      ∫ G : DisorderSpace N P,
        ((gibbsMeasure γ β G).prod (gibbsMeasure γ β G)).real
          {q : (Fin N → Bool) × (Fin N → Bool) | normHammingDist q.1 q.2 < s}
        ∂stdGaussian (DisorderSpace N P)) atTop (𝓝 0) := by
  classical
  rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
  · obtain ⟨c, hc, N₀, -, hbound⟩ :=
      expected_gibbsMeasure_prod_normHammingDist_lt_zero_beta (P := P) γ hs0 hs1
    have h0 : Tendsto (fun N : ℕ ↦ Real.exp (-c * (N : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
    refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun _ _ ↦ integral_nonneg fun _ ↦
      measureReal_nonneg⟩) (eventually_atTop.mpr ⟨N₀, fun N hN ↦ hbound N hN⟩) h0
  · set u₀ : ℝ := 1 - 2 * s
    have hu₀_pos : 0 < u₀ := by dsimp [u₀]; linarith
    set c : ℝ := pSpinCovSeries γ u₀
    have hc_pos : 0 < c := hγ.covSeries_pos_of_pos hu₀_pos
    have hcov_lim := tendsto_expected_gibbsMeasure_prod_covSeries_overlap hγ hβ_pos hβc
    have hupper : Tendsto (fun N : ℕ ↦
        c⁻¹ * ∫ G : DisorderSpace N P,
          (∫ q : (Fin N → Bool) × (Fin N → Bool),
            pSpinCovSeries γ (pSpinOverlap q.1 q.2)
            ∂((gibbsMeasure γ β G).prod (gibbsMeasure γ β G)))
          ∂stdGaussian (DisorderSpace N P)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := c⁻¹)).mul hcov_lim
    refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun _ _ ↦ integral_nonneg fun _ ↦
      measureReal_nonneg⟩) ?_ hupper
    filter_upwards [eventually_ge_atTop 1] with N hN1
    have hpt (G : DisorderSpace N P) :
        ((gibbsMeasure γ β G).prod (gibbsMeasure γ β G)).real
            {q : (Fin N → Bool) × (Fin N → Bool) | normHammingDist q.1 q.2 < s} ≤
          c⁻¹ * ∫ q : (Fin N → Bool) × (Fin N → Bool),
            pSpinCovSeries γ (pSpinOverlap q.1 q.2)
            ∂((gibbsMeasure γ β G).prod (gibbsMeasure γ β G)) := by
      rw [mul_comm c⁻¹, le_mul_inv_iff₀ hc_pos, mul_comm _ c,
        gibbsMeasure_prod_real_eq_sum, integral_gibbsMeasure_prod_eq_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun σ₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun σ₂ _ ↦ ?_
      by_cases hmem : (σ₁, σ₂) ∈
          {q : (Fin N → Bool) × (Fin N → Bool) | normHammingDist q.1 q.2 < s}
      · rw [Set.indicator_of_mem hmem]
        have hov : u₀ ≤ pSpinOverlap σ₁ σ₂ := by
          rw [pSpinOverlap_eq_one_sub_two_normHammingDist hN1]
          rw [Set.mem_ofPred_eq] at hmem
          dsimp [u₀]
          linarith
        have hmono : c ≤ pSpinCovSeries γ (pSpinOverlap σ₁ σ₂) :=
          hγ.monotoneOn_covSeries hu₀_pos.le (hu₀_pos.le.trans hov) hov
        have hnn : 0 ≤ (gibbsMeasure γ β G).real {σ₁} * (gibbsMeasure γ β G).real {σ₂} :=
          mul_nonneg measureReal_nonneg measureReal_nonneg
        calc c * ((gibbsMeasure γ β G).real {σ₁} * (gibbsMeasure γ β G).real {σ₂})
            = (gibbsMeasure γ β G).real {σ₁} * (gibbsMeasure γ β G).real {σ₂} * c := by ring
          _ ≤ (gibbsMeasure γ β G).real {σ₁} * (gibbsMeasure γ β G).real {σ₂} *
                pSpinCovSeries γ (pSpinOverlap σ₁ σ₂) :=
              mul_le_mul_of_nonneg_left hmono hnn
      · rw [Set.indicator_of_notMem hmem, mul_zero]
        have hnn : 0 ≤ (gibbsMeasure γ β G).real {σ₁} * (gibbsMeasure γ β G).real {σ₂} :=
          mul_nonneg measureReal_nonneg measureReal_nonneg
        exact mul_nonneg hnn (hγ.covSeries_nonneg_of_even heven _)
    have hint_rhs : Integrable (fun G : DisorderSpace N P ↦
        c⁻¹ * ∫ q : (Fin N → Bool) × (Fin N → Bool),
          pSpinCovSeries γ (pSpinOverlap q.1 q.2)
          ∂((gibbsMeasure γ β G).prod (gibbsMeasure γ β G)))
        (stdGaussian (DisorderSpace N P)) := by
      have hcont : Continuous (fun G : DisorderSpace N P ↦
          c⁻¹ * ∫ q : (Fin N → Bool) × (Fin N → Bool),
            pSpinCovSeries γ (pSpinOverlap q.1 q.2)
            ∂((gibbsMeasure γ β G).prod (gibbsMeasure γ β G))) := by
        simp_rw [integral_gibbsMeasure_prod_eq_sum]
        refine continuous_const.mul (continuous_finsetSum _ fun σ₁ _ ↦
          continuous_finsetSum _ fun σ₂ _ ↦ ?_)
        exact ((continuous_gibbsSingleton_rep γ β σ₁).mul
          (continuous_gibbsSingleton_rep γ β σ₂)).mul continuous_const
      refine (integrable_const (c⁻¹ * pSpinCovSeries γ 1)).mono'
        hcont.aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
      have hnn_int : 0 ≤ ∫ q : (Fin N → Bool) × (Fin N → Bool),
          pSpinCovSeries γ (pSpinOverlap q.1 q.2)
          ∂((gibbsMeasure γ β G).prod (gibbsMeasure γ β G)) := by
        have hmul : 0 ≤ (N : ℝ) * ∫ q : (Fin N → Bool) × (Fin N → Bool),
            pSpinCovSeries γ (pSpinOverlap q.1 q.2)
            ∂((gibbsMeasure γ β G).prod (gibbsMeasure γ β G)) := by
          rw [← norm_gibbsMeanFeature_sq_eq hN1 hγ β G]
          exact sq_nonneg _
        exact nonneg_of_mul_nonneg_right hmul (Nat.cast_pos.mpr hN1)
      have hle_int : ∫ q : (Fin N → Bool) × (Fin N → Bool),
          pSpinCovSeries γ (pSpinOverlap q.1 q.2)
          ∂((gibbsMeasure γ β G).prod (gibbsMeasure γ β G)) ≤ pSpinCovSeries γ 1 := by
        rw [integral_gibbsMeasure_prod_eq_sum]
        calc (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
                (gibbsMeasure γ β G).real {σ₁} * (gibbsMeasure γ β G).real {σ₂} *
                  pSpinCovSeries γ (pSpinOverlap σ₁ σ₂))
            ≤ ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
                (gibbsMeasure γ β G).real {σ₁} * (gibbsMeasure γ β G).real {σ₂} *
                  pSpinCovSeries γ 1 := by
              refine Finset.sum_le_sum fun σ₁ _ ↦ Finset.sum_le_sum fun σ₂ _ ↦ ?_
              have hnn : 0 ≤ (gibbsMeasure γ β G).real {σ₁} * (gibbsMeasure γ β G).real {σ₂} :=
                mul_nonneg measureReal_nonneg measureReal_nonneg
              have habs : |pSpinCovSeries γ (pSpinOverlap σ₁ σ₂)| ≤
                  pSpinCovSeries γ 1 * (pSpinOverlap σ₁ σ₂) ^ 2 :=
                hγ.abs_covSeries_le_covSeries_one_mul_sq (abs_pSpinOverlap_le_one σ₁ σ₂)
              have hsq : (pSpinOverlap σ₁ σ₂) ^ 2 ≤ 1 := by
                nlinarith [abs_le.mp (abs_pSpinOverlap_le_one σ₁ σ₂)]
              have hle1 : pSpinCovSeries γ (pSpinOverlap σ₁ σ₂) ≤ pSpinCovSeries γ 1 :=
                (le_abs_self _).trans (habs.trans (mul_le_of_le_one_right
                  hγ.covSeries_one_pos.le hsq))
              exact mul_le_mul_of_nonneg_left hle1 hnn
          _ = pSpinCovSeries γ 1 := by
              have hsum1 : ∑ σ : Fin N → Bool, (gibbsMeasure γ β G).real {σ} = 1 := by
                simp_rw [gibbsMeasure_real_singleton, ← Finset.sum_div, ← partitionFn_def,
                  div_self (partitionFn_ne_zero γ β G)]
              calc (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
                      (gibbsMeasure γ β G).real {σ₁} * (gibbsMeasure γ β G).real {σ₂} *
                        pSpinCovSeries γ 1)
                  = ∑ σ₁ : Fin N → Bool, (gibbsMeasure γ β G).real {σ₁} *
                      ((∑ σ₂ : Fin N → Bool, (gibbsMeasure γ β G).real {σ₂}) *
                        pSpinCovSeries γ 1) := by
                    refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
                    rw [Finset.sum_mul, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun σ₂ _ ↦ ?_
                    ring
                _ = pSpinCovSeries γ 1 := by
                    rw [hsum1, one_mul, ← Finset.sum_mul, hsum1, one_mul]
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hc_pos.le) hnn_int)]
      exact mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr hc_pos.le)
    calc ∫ G : DisorderSpace N P,
          ((gibbsMeasure γ β G).prod (gibbsMeasure γ β G)).real
            {q : (Fin N → Bool) × (Fin N → Bool) | normHammingDist q.1 q.2 < s}
          ∂stdGaussian (DisorderSpace N P)
        ≤ ∫ G : DisorderSpace N P,
            c⁻¹ * ∫ q : (Fin N → Bool) × (Fin N → Bool),
              pSpinCovSeries γ (pSpinOverlap q.1 q.2)
              ∂((gibbsMeasure γ β G).prod (gibbsMeasure γ β G))
            ∂stdGaussian (DisorderSpace N P) :=
          integral_mono (integrable_gibbsProd_real γ β _) hint_rhs hpt
      _ = _ := integral_const_mul _ _

end Papers.arxiv_2412_03511
