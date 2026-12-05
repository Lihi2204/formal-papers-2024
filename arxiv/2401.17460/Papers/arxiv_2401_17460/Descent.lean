module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elissa Mhanna, Mohamad Assaad, "Rendering
   Wireless Environments Useful for Gradient Estimators: A Zero-Order Stochastic Federated
   Learning Method", arXiv:2401.17460 (v3), https://arxiv.org/abs/2401.17460. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17460.MartingaleNoise
public import Papers.arxiv_2401_17460.BiasBound
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# One-Step Descent, Telescoping Energy Bound, and Subgaussian Growth Bounds

This module formalizes Appendix C.2 eqs. `(13)–(15)` and the subgaussian Borel–Cantelli growth
bounds (`1PZOFL.tex:534–572`) of
`arXiv:2401.17460v3`, establishing:

1. **One-step descent inequality (`one_step_objective_descent`)**: combining $L$-smoothness
   ($L = N \beta_3$) with Lemma 1 (`condExp_gradientEstimate_eq`) and Lemma 4
   (`estimatorBias_norm_le_ae`) yields eq. `(13)`.
2. **Telescoping gradient-energy bound (`telescoping_grad_norm_sq_le`)**: summing eq. `(13)` from
   $k = 0$ to $K$ and using $\delta_{K+1} \ge 0$ gives the repaired eq. `(14)`
   with $\frac{L}{c_1}\sum_{k=0}^K \alpha_k^2 \|g_k\|^2$ (and `appendix_c2_eq14_counterexample`
   refutes the printed spurious $c_2$ multiplier when $c_2 < 1$).
3. **Uniform boundedness and conditional supermartingale descent
   (`suboptimalityGap_and_grad_norm_sq_integrable`, `condExp_suboptimalityGap_le`)**: using the
   uniform bounds $|F(\theta)| \le N C$ and $\|\nabla F(\theta)\|^2 \le 4 N (N \beta_3) C$, taking
   conditional expectation given $\mathcal{F}_k$ eliminates the martingale difference term
   $\langle \nabla F(\theta_k), e_k \rangle$ and yields the conditional supermartingale drift
   inequality without extra moment assumptions on $\theta_0$.
4. **Almost-sure summability and Lemma 5 instantiation (`summable_weighted_grad_norm_sq_ae`,
   `zofl_martingale_limsup_prob_eq_zero`)**: taking expectations in `condExp_suboptimalityGap_le`
   and applying Tonelli's theorem (`lintegral_tsum`) proves
   $\sum_{k=0}^\infty \alpha_k \gamma_k \|\nabla F(\theta_k)\|^2 < \infty$ almost surely
   (eq. `(15)` `\label{nablaF_1}`), and instantiating Lemma 5 on the
   1P-ZOFL stochastic error sequence $e_k = g_k - \mathbb{E}[g_k \mid \mathcal{F}_k]$.
5. **Subgaussian Borel–Cantelli growth bounds (`subgaussian_sup_prob_le`,
   `borelCantelli_subgaussian_sup_ae`, `borelCantelli_subgaussian_abs_ae`,
   `gradientEstimate_norm_le_sqrt_log_ae`, `real_log_le_rpow_div`,
   `summable_alpha_sq_mul_log_of_powerLaw`)**: formalizing the v3 Appendix C.2
   (`1PZOFL.tex:534–572`) finite-horizon subgaussian supremum tail bound, Borel–Cantelli
   almost-sure $O(\sqrt{\log(k+1)})$ growth of subgaussian sequences and $\|g_k\|$, and
   summability of $\alpha_k^2 \log(k+1)$ for power-law step sizes.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Real InnerProductSpace

namespace Papers.arxiv_2401_17460

section DescentAndSupermartingale

variable {N d : ℕ} {S Ω : Type*} [MeasurableSpace S] {mΩ : MeasurableSpace Ω}

private lemma neg_real_inner_le_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E) :
    -⟪u, v⟫_ℝ ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
  have h := norm_add_sq_real u v
  have hnn : 0 ≤ ‖u + v‖ ^ 2 := sq_nonneg _
  linarith

/-- **One-step descent inequality (Appendix C.2 eq. `(13)`)**:
Under Assumptions 1–4, for each round $k \ge 0$ with $\gamma_k > 0$,
$\delta_{k+1} \le \delta_k - \alpha_k \langle \nabla F(\theta_k), e_k \rangle -
\frac{c_1 \alpha_k \gamma_k}{2} \|\nabla F(\theta_k)\|^2 +
\frac{c_1 (c_3^{\sharp})^2 \alpha_k \gamma_k^3}{2} + \frac{L \alpha_k^2}{2} \|g_k\|^2$
almost surely, where $L = N \beta_3$. -/
theorem one_step_objective_descent {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ} {D : Fin N → Measure S}
    {Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {θStar : EuclideanSpace ℝ (Fin d)}
    {C σ_h K_hh σ_n β₁ β₂ β₃ : ℝ}
    {α γ : ℕ → ℝ} {h n : Fin N → ℕ → Ω → ℝ} {sData : Fin N → ℕ → Ω → S}
    {Φ θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {θInit : Ω → EuclideanSpace ℝ (Fin d)}
    (hnoise : NoiseAssumption P n σ_n)
    (hpert : PerturbationAssumption P Φ β₁ β₂)
    (hloss : LocalLossAssumption f D Fᵢ C)
    (hsmooth : ObjectiveSmoothnessAssumption Fᵢ F θStar β₃)
    (hchan : ChannelModelAssumption P h σ_h K_hh)
    (hind : RoundIndependenceAssumption P ℱ D h n sData Φ θInit)
    (hiter : IsZoflIterate f σ_h α γ h n sData Φ θInit θ) (k : ℕ)
    (hα_pos : 0 < α k) (hγ_pos : 0 < γ k) :
    ∀ᵐ ω ∂P,
      let c₁ := estimatorScale β₁ K_hh σ_h
      let c₃ := sharpBiasNormConst N β₁ β₂ β₃ K_hh σ_h σ_n
      let L := (N : ℝ) * β₃
      let g_k := gradientEstimate f σ_h γ h n sData Φ θ k ω
      let e_k := stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω
      suboptimalityGap F θ θStar (k + 1) ω ≤
        suboptimalityGap F θ θStar k ω -
          α k * ⟪gradient F (θ k ω), e_k⟫_ℝ -
          (c₁ * α k * γ k / 2) * ‖gradient F (θ k ω)‖ ^ 2 +
          (c₁ * c₃ ^ 2 * α k * γ k ^ 3 / 2) +
          (L * α k ^ 2 / 2) * ‖g_k‖ ^ 2 := by
  have hce := condExp_gradientEstimate_eq hnoise hpert hloss hsmooth hchan hind hiter k hγ_pos.ne'
  have hbias := estimatorBias_norm_le_ae hnoise hpert hloss hsmooth hchan hind hiter k hγ_pos.ne'
  have hc₁_pos : 0 < estimatorScale β₁ K_hh σ_h := by
    rw [estimatorScale_def]
    have hσ := hchan.1; have hK := hchan.2.1; have hβ₁ := hpert.1
    positivity
  filter_upwards [hce, hbias] with ω hce_ω hbias_ω
  dsimp only
  set c₁ := estimatorScale β₁ K_hh σ_h
  set c₃ := sharpBiasNormConst N β₁ β₂ β₃ K_hh σ_h σ_n
  set L := (N : ℝ) * β₃
  set g_k := gradientEstimate f σ_h γ h n sData Φ θ k ω
  set b_k := estimatorBias P ℱ Fᵢ β₁ K_hh σ_h γ h n Φ θ k ω
  set e_k := stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω
  have hdesc := globalObjective_descent_bound hsmooth (θ k ω) g_k (α k)
  have hg_split : g_k = e_k + (c₁ * γ k) • (gradient F (θ k ω) + b_k) := by
    rw [← hce_ω]
    simp [g_k, e_k, stochasticError_apply]
  have hF_step : F (θ (k + 1) ω) ≤
      F (θ k ω) - α k * ⟪gradient F (θ k ω), g_k⟫_ℝ + (L * α k ^ 2 / 2) * ‖g_k‖ ^ 2 := by
    rw [hiter.2 k ω]
    linarith [show α k ^ 2 * L / 2 * ‖g_k‖ ^ 2 = L * α k ^ 2 / 2 * ‖g_k‖ ^ 2 by ring]
  have hinner_g :
      α k * ⟪gradient F (θ k ω), g_k⟫_ℝ =
        α k * ⟪gradient F (θ k ω), e_k⟫_ℝ +
          c₁ * α k * γ k * ‖gradient F (θ k ω)‖ ^ 2 +
          c₁ * α k * γ k * ⟪gradient F (θ k ω), b_k⟫_ℝ := by
    rw [hg_split, inner_add_right, inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq]
    ring
  have hbias_γ : ‖b_k‖ ≤ c₃ * γ k := by rwa [abs_of_pos hγ_pos] at hbias_ω
  have hcross_b :
      -(c₁ * α k * γ k * ⟪gradient F (θ k ω), b_k⟫_ℝ) ≤
        (c₁ * α k * γ k / 2) * ‖gradient F (θ k ω)‖ ^ 2 +
          (c₁ * c₃ ^ 2 * α k * γ k ^ 3 / 2) := by
    have h1 := neg_real_inner_le_half_norm_sq (gradient F (θ k ω)) b_k
    have h2 : ‖b_k‖ ^ 2 ≤ (c₃ * γ k) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbias_γ 2
    have hcoeff : 0 ≤ c₁ * α k * γ k := by positivity
    have h3 : c₁ * α k * γ k * (-⟪gradient F (θ k ω), b_k⟫_ℝ) ≤
        c₁ * α k * γ k * ((1 / 2 : ℝ) * ‖gradient F (θ k ω)‖ ^ 2 +
          (1 / 2 : ℝ) * (c₃ * γ k) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hcoeff
    linarith [show c₁ * α k * γ k * ((1 / 2 : ℝ) * ‖gradient F (θ k ω)‖ ^ 2 +
        (1 / 2 : ℝ) * (c₃ * γ k) ^ 2) =
      (c₁ * α k * γ k / 2) * ‖gradient F (θ k ω)‖ ^ 2 +
        (c₁ * c₃ ^ 2 * α k * γ k ^ 3 / 2) by ring]
  simp only [suboptimalityGap_apply]
  linarith

/-- **Telescoping gradient-energy bound (Appendix C.2 eq. `(14)`)**:
Summing the one-step descent inequality from $k = 0$ to $K$ and using $\delta_{K+1} \ge 0$ gives
$\sum_{k=0}^K \alpha_k \gamma_k \|\nabla F(\theta_k)\|^2 \le
\frac{2 \delta_0}{c_1} -
\frac{2}{c_1} \sum_{k=0}^K \alpha_k \langle \nabla F(\theta_k), e_k \rangle +
(c_3^{\sharp})^2 \sum_{k=0}^K \alpha_k \gamma_k^3 + \frac{L}{c_1} \sum_{k=0}^K \alpha_k^2 \|g_k\|^2$
almost surely (repairing the spurious $c_2$ multiplier in printed eq. `(14)`). -/
theorem telescoping_grad_norm_sq_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ} {D : Fin N → Measure S}
    {Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {θStar : EuclideanSpace ℝ (Fin d)}
    {C σ_h K_hh σ_n β₁ β₂ β₃ : ℝ}
    {α γ : ℕ → ℝ} {h n : Fin N → ℕ → Ω → ℝ} {sData : Fin N → ℕ → Ω → S}
    {Φ θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {θInit : Ω → EuclideanSpace ℝ (Fin d)}
    (hnoise : NoiseAssumption P n σ_n)
    (hpert : PerturbationAssumption P Φ β₁ β₂)
    (hloss : LocalLossAssumption f D Fᵢ C)
    (hsmooth : ObjectiveSmoothnessAssumption Fᵢ F θStar β₃)
    (hchan : ChannelModelAssumption P h σ_h K_hh)
    (hind : RoundIndependenceAssumption P ℱ D h n sData Φ θInit)
    (hiter : IsZoflIterate f σ_h α γ h n sData Φ θInit θ)
    (hα_pos : ∀ k, 0 < α k) (hγ_pos : ∀ k, 0 < γ k) (K : ℕ) :
    ∀ᵐ ω ∂P,
      let c₁ := estimatorScale β₁ K_hh σ_h
      let c₃ := sharpBiasNormConst N β₁ β₂ β₃ K_hh σ_h σ_n
      let L := (N : ℝ) * β₃
      ∑ k ∈ Finset.range (K + 1), α k * γ k * ‖gradient F (θ k ω)‖ ^ 2 ≤
        (2 / c₁) * suboptimalityGap F θ θStar 0 ω -
          (2 / c₁) * ∑ k ∈ Finset.range (K + 1),
            α k * ⟪gradient F (θ k ω),
              stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω⟫_ℝ +
          c₃ ^ 2 * ∑ k ∈ Finset.range (K + 1), α k * γ k ^ 3 +
          (L / c₁) * ∑ k ∈ Finset.range (K + 1),
            α k ^ 2 * ‖gradientEstimate f σ_h γ h n sData Φ θ k ω‖ ^ 2 := by
  have hc₁_pos : 0 < estimatorScale β₁ K_hh σ_h := by
    rw [estimatorScale_def]
    have hσ := hchan.1; have hK := hchan.2.1; have hβ₁ := hpert.1
    positivity
  have hall : ∀ᵐ ω ∂P, ∀ k : ℕ,
      suboptimalityGap F θ θStar (k + 1) ω ≤
        suboptimalityGap F θ θStar k ω -
          α k * ⟪gradient F (θ k ω),
            stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω⟫_ℝ -
          (estimatorScale β₁ K_hh σ_h * α k * γ k / 2) * ‖gradient F (θ k ω)‖ ^ 2 +
          (estimatorScale β₁ K_hh σ_h *
            sharpBiasNormConst N β₁ β₂ β₃ K_hh σ_h σ_n ^ 2 * α k * γ k ^ 3 / 2) +
          ((N : ℝ) * β₃ * α k ^ 2 / 2) *
            ‖gradientEstimate f σ_h γ h n sData Φ θ k ω‖ ^ 2 := by
    rw [ae_all_iff]
    exact fun k ↦ one_step_objective_descent hnoise hpert hloss hsmooth hchan hind hiter
      k (hα_pos k) (hγ_pos k)
  filter_upwards [hall] with ω hω
  dsimp only
  set c₁ := estimatorScale β₁ K_hh σ_h
  set c₃ := sharpBiasNormConst N β₁ β₂ β₃ K_hh σ_h σ_n
  set L := (N : ℝ) * β₃
  have htel :
      suboptimalityGap F θ θStar (K + 1) ω - suboptimalityGap F θ θStar 0 ω ≤
        ∑ k ∈ Finset.range (K + 1),
          (-α k * ⟪gradient F (θ k ω),
              stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω⟫_ℝ -
            (c₁ * α k * γ k / 2) * ‖gradient F (θ k ω)‖ ^ 2 +
            (c₁ * c₃ ^ 2 * α k * γ k ^ 3 / 2) +
            (L * α k ^ 2 / 2) * ‖gradientEstimate f σ_h γ h n sData Φ θ k ω‖ ^ 2) := by
    rw [← Finset.sum_range_sub (fun k ↦ suboptimalityGap F θ θStar k ω) (K + 1)]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    linarith [hω k]
  have hδ_nonneg : 0 ≤ suboptimalityGap F θ θStar (K + 1) ω := by
    simp only [suboptimalityGap_apply, sub_nonneg]
    exact hsmooth.2.2.2.2 (Set.mem_univ (θ (K + 1) ω))
  have hsum_split :
      ∑ k ∈ Finset.range (K + 1),
          (-α k * ⟪gradient F (θ k ω),
              stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω⟫_ℝ -
            (c₁ * α k * γ k / 2) * ‖gradient F (θ k ω)‖ ^ 2 +
            (c₁ * c₃ ^ 2 * α k * γ k ^ 3 / 2) +
            (L * α k ^ 2 / 2) * ‖gradientEstimate f σ_h γ h n sData Φ θ k ω‖ ^ 2) =
        -(∑ k ∈ Finset.range (K + 1),
            α k * ⟪gradient F (θ k ω),
              stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω⟫_ℝ) -
          (c₁ / 2) * ∑ k ∈ Finset.range (K + 1), α k * γ k * ‖gradient F (θ k ω)‖ ^ 2 +
          (c₁ * c₃ ^ 2 / 2) * ∑ k ∈ Finset.range (K + 1), α k * γ k ^ 3 +
          (L / 2) * ∑ k ∈ Finset.range (K + 1),
            α k ^ 2 * ‖gradientEstimate f σ_h γ h n sData Φ θ k ω‖ ^ 2 := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · congr 1
      · congr 1
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        · refine Finset.sum_congr rfl fun k _ ↦ by ring
      · refine Finset.sum_congr rfl fun k _ ↦ by ring
    · refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hmul := mul_le_mul_of_nonneg_left
    (show (c₁ / 2) * ∑ k ∈ Finset.range (K + 1), α k * γ k * ‖gradient F (θ k ω)‖ ^ 2 ≤
      suboptimalityGap F θ θStar 0 ω -
        (∑ k ∈ Finset.range (K + 1),
          α k * ⟪gradient F (θ k ω),
            stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω⟫_ℝ) +
        (c₁ * c₃ ^ 2 / 2) * ∑ k ∈ Finset.range (K + 1), α k * γ k ^ 3 +
        (L / 2) * ∑ k ∈ Finset.range (K + 1),
          α k ^ 2 * ‖gradientEstimate f σ_h γ h n sData Φ θ k ω‖ ^ 2 by linarith)
    (show (0 : ℝ) ≤ 2 / c₁ by positivity)
  have hleft : (2 / c₁) * ((c₁ / 2) *
      ∑ k ∈ Finset.range (K + 1), α k * γ k * ‖gradient F (θ k ω)‖ ^ 2) =
      ∑ k ∈ Finset.range (K + 1), α k * γ k * ‖gradient F (θ k ω)‖ ^ 2 := by
    field_simp [hc₁_pos.ne']
  have hright : (2 / c₁) * (suboptimalityGap F θ θStar 0 ω -
        (∑ k ∈ Finset.range (K + 1),
          α k * ⟪gradient F (θ k ω),
            stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω⟫_ℝ) +
        (c₁ * c₃ ^ 2 / 2) * ∑ k ∈ Finset.range (K + 1), α k * γ k ^ 3 +
        (L / 2) * ∑ k ∈ Finset.range (K + 1),
          α k ^ 2 * ‖gradientEstimate f σ_h γ h n sData Φ θ k ω‖ ^ 2) =
      (2 / c₁) * suboptimalityGap F θ θStar 0 ω -
        (2 / c₁) * ∑ k ∈ Finset.range (K + 1),
          α k * ⟪gradient F (θ k ω),
            stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω⟫_ℝ +
        c₃ ^ 2 * ∑ k ∈ Finset.range (K + 1), α k * γ k ^ 3 +
        (L / c₁) * ∑ k ∈ Finset.range (K + 1),
          α k ^ 2 * ‖gradientEstimate f σ_h γ h n sData Φ θ k ω‖ ^ 2 := by
    field_simp [hc₁_pos.ne']
  linarith

private lemma continuous_gradient_of_smooth
    {Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {θStar : EuclideanSpace ℝ (Fin d)}
    {β₃ : ℝ} (hsmooth : ObjectiveSmoothnessAssumption Fᵢ F θStar β₃) :
    Continuous (gradient F) := by
  have hβ₃_pos : 0 < β₃ := hsmooth.1
  rw [Metric.continuous_iff]
  intro x ε hε
  let L := (N : ℝ) * β₃
  have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
  refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy ↦ ?_⟩
  calc
    ‖gradient F y - gradient F x‖ ≤ L * ‖y - x‖ :=
      globalObjective_gradient_lipschitz hsmooth y x
    _ ≤ (L + 1) * ‖y - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (L + 1) * (ε / (L + 1)) :=
        mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hy) (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- $L^1(P)$-integrability of the suboptimality gap $\delta_k = F(\theta_k) - F(\theta^*)$
and $L^2(P)$-integrability of $\nabla F(\theta_k)$ under Assumptions 3–4, proved directly from
the uniform bounds $|F(\theta)| \le N C$ and $\|\nabla F(\theta)\|^2 \le 4 N (N \beta_3) C$. -/
lemma suboptimalityGap_and_grad_norm_sq_integrable {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ} {D : Fin N → Measure S}
    {Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {θStar : EuclideanSpace ℝ (Fin d)}
    {C σ_h β₃ : ℝ}
    {α γ : ℕ → ℝ} {h n : Fin N → ℕ → Ω → ℝ} {sData : Fin N → ℕ → Ω → S}
    {Φ θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {θInit : Ω → EuclideanSpace ℝ (Fin d)}
    (hloss : LocalLossAssumption f D Fᵢ C)
    (hsmooth : ObjectiveSmoothnessAssumption Fᵢ F θStar β₃)
    (hind : RoundIndependenceAssumption P ℱ D h n sData Φ θInit)
    (hiter : IsZoflIterate f σ_h α γ h n sData Φ θInit θ) (k : ℕ) :
    Integrable (suboptimalityGap F θ θStar k) P ∧
      MemLp (fun ω ↦ gradient F (θ k ω)) 2 P ∧
      Integrable (fun ω ↦ ‖gradient F (θ k ω)‖ ^ 2) P := by
  have hadapt := zoflIterate_stronglyAdapted hloss hind hiter
  have hF_diff : Differentiable ℝ F := by
    have heq : F = globalObjective Fᵢ := funext hsmooth.2.1
    rw [heq]
    exact Differentiable.fun_sum fun i _ ↦ (hsmooth.2.2.1 i).differentiable (by norm_num)
  have hF_cont : Continuous F := hF_diff.continuous
  have hgrad_cont : Continuous (gradient F) := continuous_gradient_of_smooth hsmooth
  have hδ_int : Integrable (suboptimalityGap F θ θStar k) P := by
    refine (integrable_const (2 * (N : ℝ) * C)).mono' ?_ (ae_of_all P fun ω ↦ ?_)
    · exact ((hF_cont.comp_stronglyMeasurable ((hadapt.1 k).mono (ℱ.le k))).sub
        stronglyMeasurable_const).aestronglyMeasurable
    · simp only [suboptimalityGap_apply, Real.norm_eq_abs]
      have h1 := abs_globalObjective_le hloss hsmooth (θ k ω)
      have h2 := abs_globalObjective_le hloss hsmooth θStar
      have h3 := abs_sub (F (θ k ω)) (F θStar)
      linarith
  have hgrad_L2 : MemLp (fun ω ↦ gradient F (θ k ω)) 2 P := by
    let B : ℝ := Real.sqrt (4 * (N : ℝ) * ((N : ℝ) * β₃) * C)
    refine MemLp.of_bound
      (hgrad_cont.comp_stronglyMeasurable ((hadapt.1 k).mono (ℱ.le k))).aestronglyMeasurable B
      (ae_of_all P fun ω ↦ ?_)
    have hsq := norm_gradient_globalObjective_sq_le hloss hsmooth (θ k ω)
    rw [← Real.sqrt_sq (norm_nonneg (gradient F (θ k ω)))]
    exact Real.sqrt_le_sqrt hsq
  exact ⟨hδ_int, hgrad_L2, hgrad_L2.norm.integrable_sq⟩

/-- Conditional expectation of the inner product $\langle \nabla F(\theta_k), e_k \rangle$
given $\mathcal{F}_k$ vanishes almost surely. -/
lemma condExp_inner_grad_stochasticError_eq_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ} {D : Fin N → Measure S}
    {Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {θStar : EuclideanSpace ℝ (Fin d)}
    {C σ_h K_hh σ_n β₁ β₂ β₃ : ℝ}
    {α γ : ℕ → ℝ} {h n : Fin N → ℕ → Ω → ℝ} {sData : Fin N → ℕ → Ω → S}
    {Φ θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {θInit : Ω → EuclideanSpace ℝ (Fin d)}
    (hnoise : NoiseAssumption P n σ_n)
    (hpert : PerturbationAssumption P Φ β₁ β₂)
    (hloss : LocalLossAssumption f D Fᵢ C)
    (hsmooth : ObjectiveSmoothnessAssumption Fᵢ F θStar β₃)
    (hchan : ChannelModelAssumption P h σ_h K_hh)
    (hind : RoundIndependenceAssumption P ℱ D h n sData Φ θInit)
    (hiter : IsZoflIterate f σ_h α γ h n sData Φ θInit θ) (k : ℕ) :
    P[fun ω ↦ ⟪gradient F (θ k ω),
        stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω⟫_ℝ | ℱ k] =ᵐ[P] 0 := by
  have hadapt := zoflIterate_stronglyAdapted hloss hind hiter
  have hg_L2_all := gradientEstimate_memLp_two hnoise hpert hloss hchan hind hiter
  have hgrad_L2 :=
    (suboptimalityGap_and_grad_norm_sq_integrable hloss hsmooth hind hiter k).2.1
  have he_md := stochasticError_isMartingaleDifference hadapt.2
    fun j ↦ (hg_L2_all j).integrable one_le_two
  have he_L2 := stochasticError_memLp_two (ℱ := ℱ) hg_L2_all k
  have hgrad_cont : Continuous (gradient F) := continuous_gradient_of_smooth hsmooth
  have hgrad_meas : StronglyMeasurable[ℱ k] (fun ω ↦ gradient F (θ k ω)) :=
    hgrad_cont.comp_stronglyMeasurable (hadapt.1 k)
  have hint_inner : Integrable (fun ω ↦ ⟪gradient F (θ k ω),
      stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω⟫_ℝ) P :=
    (hgrad_L2.norm.integrable_mul he_L2.norm).mono'
      (hgrad_L2.aestronglyMeasurable.inner he_L2.aestronglyMeasurable)
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact abs_real_inner_le_norm _ _)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k) hint_inner
    (fun s _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_)
    stronglyMeasurable_const.aestronglyMeasurable).symm
  rw [integral_zero]
  let Y : Ω → EuclideanSpace ℝ (Fin d) := s.indicator (fun ω ↦ gradient F (θ k ω))
  have hY_meas : StronglyMeasurable[ℱ k] Y := hgrad_meas.indicator hs
  have hY_L2 : MemLp Y 2 P := hgrad_L2.indicator (ℱ.le k s hs).nullMeasurableSet
  have hset : ∫ ω in s, ⟪gradient F (θ k ω),
      stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω⟫_ℝ ∂P =
      ∫ ω, ⟪Y ω, stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω⟫_ℝ ∂P := by
    rw [← integral_indicator (ℱ.le k s hs)]
    congr 1 with ω
    by_cases hω : ω ∈ s <;> simp [Y, hω]
  rw [hset]
  exact (he_md.integral_inner_left_eq_zero hY_meas hY_L2 he_L2).symm

/-- **Conditional supermartingale descent inequality (Appendix C.2/C.3)**:
Taking conditional expectation given $\mathcal{F}_k$ in `one_step_objective_descent` gives
$\mathbb{E}[\delta_{k+1} \mid \mathcal{F}_k] \le \delta_k -
\frac{c_1 \alpha_k \gamma_k}{2} \|\nabla F(\theta_k)\|^2 +
\frac{c_1 (c_3^{\sharp})^2 \alpha_k \gamma_k^3}{2} + \frac{L c_2 \alpha_k^2}{2}$
almost surely. -/
theorem condExp_suboptimalityGap_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ} {D : Fin N → Measure S}
    {Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {θStar : EuclideanSpace ℝ (Fin d)}
    {C σ_h K_hh σ_n β₁ β₂ β₃ : ℝ}
    {α γ : ℕ → ℝ} {h n : Fin N → ℕ → Ω → ℝ} {sData : Fin N → ℕ → Ω → S}
    {Φ θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {θInit : Ω → EuclideanSpace ℝ (Fin d)}
    (hnoise : NoiseAssumption P n σ_n)
    (hpert : PerturbationAssumption P Φ β₁ β₂)
    (hloss : LocalLossAssumption f D Fᵢ C)
    (hsmooth : ObjectiveSmoothnessAssumption Fᵢ F θStar β₃)
    (hchan : ChannelModelAssumption P h σ_h K_hh)
    (hind : RoundIndependenceAssumption P ℱ D h n sData Φ θInit)
    (hiter : IsZoflIterate f σ_h α γ h n sData Φ θInit θ) (k : ℕ)
    (hα_pos : 0 < α k) (hγ_pos : 0 < γ k) :
    ∀ᵐ ω ∂P,
      let c₁ := estimatorScale β₁ K_hh σ_h
      let c₂ := gradNormSqBound N β₂ C σ_h σ_n
      let c₃ := sharpBiasNormConst N β₁ β₂ β₃ K_hh σ_h σ_n
      let L := (N : ℝ) * β₃
      (P[suboptimalityGap F θ θStar (k + 1) | ℱ k]) ω ≤
        suboptimalityGap F θ θStar k ω -
          (c₁ * α k * γ k / 2) * ‖gradient F (θ k ω)‖ ^ 2 +
          (c₁ * c₃ ^ 2 * α k * γ k ^ 3 / 2) +
          (L * c₂ * α k ^ 2 / 2) := by
  have hadapt := zoflIterate_stronglyAdapted hloss hind hiter
  have hL2_k :=
    suboptimalityGap_and_grad_norm_sq_integrable hloss hsmooth hind hiter k
  have hL2_succ :=
    suboptimalityGap_and_grad_norm_sq_integrable hloss hsmooth hind hiter (k + 1)
  have hg_L2_all := gradientEstimate_memLp_two hnoise hpert hloss hchan hind hiter
  have hg_L2 := hg_L2_all k
  have he_L2 := stochasticError_memLp_two (ℱ := ℱ) hg_L2_all k
  have hgrad_cont : Continuous (gradient F) := continuous_gradient_of_smooth hsmooth
  have hF_cont : Continuous F := by
    have heq : F = globalObjective Fᵢ := funext hsmooth.2.1
    rw [heq]
    exact (Differentiable.fun_sum fun i _ ↦
      (hsmooth.2.2.1 i).differentiable (by norm_num)).continuous
  let c₁ := estimatorScale β₁ K_hh σ_h
  let c₂ := gradNormSqBound N β₂ C σ_h σ_n
  let c₃ := sharpBiasNormConst N β₁ β₂ β₃ K_hh σ_h σ_n
  let L := (N : ℝ) * β₃
  let d_k : Ω → ℝ := fun ω ↦ (c₁ * α k * γ k / 2) * ‖gradient F (θ k ω)‖ ^ 2
  let ξ_k : ℝ := c₁ * c₃ ^ 2 * α k * γ k ^ 3 / 2
  let t1 : Ω → ℝ := fun ω ↦
    suboptimalityGap F θ θStar k ω -
      α k * ⟪gradient F (θ k ω),
        stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω⟫_ℝ - d_k ω
  let t2 : Ω → ℝ := fun ω ↦ ξ_k + (L * α k ^ 2 / 2) *
    ‖gradientEstimate f σ_h γ h n sData Φ θ k ω‖ ^ 2
  have hint_inner : Integrable (fun ω ↦ α k * ⟪gradient F (θ k ω),
      stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω⟫_ℝ) P :=
    ((hL2_k.2.1.norm.integrable_mul he_L2.norm).mono'
      (hL2_k.2.1.aestronglyMeasurable.inner he_L2.aestronglyMeasurable)
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact abs_real_inner_le_norm _ _)).const_mul (α k)
  have hint_dk : Integrable d_k P := hL2_k.2.2.const_mul _
  have hint_g2 : Integrable (fun ω ↦ (L * α k ^ 2 / 2) *
      ‖gradientEstimate f σ_h γ h n sData Φ θ k ω‖ ^ 2) P :=
    hg_L2.norm.integrable_sq.const_mul _
  have hint_rhs : Integrable (t1 + t2) P :=
    ((hL2_k.1.sub hint_inner).sub hint_dk).add ((integrable_const ξ_k).add hint_g2)
  have hdesc_le : suboptimalityGap F θ θStar (k + 1) ≤ᵐ[P] t1 + t2 := by
    filter_upwards [one_step_objective_descent hnoise hpert hloss hsmooth hchan hind hiter k
      hα_pos hγ_pos] with ω hω
    dsimp only [Pi.add_apply, t1, t2, d_k, ξ_k, c₁, c₃, L] at hω ⊢
    linarith
  have hmono := condExp_mono (μ := P) (m := ℱ k) hL2_succ.1 hint_rhs hdesc_le
  have hce_add : P[t1 + t2 | ℱ k] =ᵐ[P] P[t1 | ℱ k] + P[t2 | ℱ k] :=
    condExp_add ((hL2_k.1.sub hint_inner).sub hint_dk) ((integrable_const ξ_k).add hint_g2) _
  have hce_t1a : P[t1 | ℱ k] =ᵐ[P]
      P[fun ω ↦ suboptimalityGap F θ θStar k ω -
          α k * ⟪gradient F (θ k ω),
            stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω⟫_ℝ | ℱ k] -
        P[d_k | ℱ k] :=
    condExp_sub (hL2_k.1.sub hint_inner) hint_dk _
  have hce_t1b :
      P[fun ω ↦ suboptimalityGap F θ θStar k ω -
          α k * ⟪gradient F (θ k ω),
            stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω⟫_ℝ | ℱ k] =ᵐ[P]
        P[suboptimalityGap F θ θStar k | ℱ k] -
          P[fun ω ↦ α k * ⟪gradient F (θ k ω),
            stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω⟫_ℝ | ℱ k] :=
    condExp_sub hL2_k.1 hint_inner _
  have hce_δ : P[suboptimalityGap F θ θStar k | ℱ k] =ᵐ[P] suboptimalityGap F θ θStar k :=
    Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le k)
      ((hF_cont.comp_stronglyMeasurable (hadapt.1 k)).sub stronglyMeasurable_const) hL2_k.1)
  have hce_dk : P[d_k | ℱ k] =ᵐ[P] d_k :=
    Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le k)
      (((hgrad_cont.comp_stronglyMeasurable (hadapt.1 k)).norm.pow 2).const_mul _) hint_dk)
  have hce_inn :
      P[fun ω ↦ α k * ⟪gradient F (θ k ω),
        stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω⟫_ℝ | ℱ k] =ᵐ[P] 0 := by
    have hsmul :
        P[fun ω ↦ α k * ⟪gradient F (θ k ω),
          stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω⟫_ℝ | ℱ k] =ᵐ[P]
          α k • P[fun ω ↦ ⟪gradient F (θ k ω),
            stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω⟫_ℝ | ℱ k] :=
      condExp_smul (α k) _ _
    filter_upwards [hsmul, condExp_inner_grad_stochasticError_eq_zero hnoise hpert hloss hsmooth
      hchan hind hiter k] with ω h1 h2
    rw [h1, Pi.smul_apply, h2, Pi.zero_apply, smul_zero]
  have hce_t2 : P[t2 | ℱ k] =ᵐ[P]
      P[fun _ : Ω ↦ ξ_k | ℱ k] +
        P[fun ω ↦ (L * α k ^ 2 / 2) *
          ‖gradientEstimate f σ_h γ h n sData Φ θ k ω‖ ^ 2 | ℱ k] :=
    condExp_add (integrable_const ξ_k) hint_g2 _
  have hce_ξ : P[fun _ : Ω ↦ ξ_k | ℱ k] =ᵐ[P] fun _ ↦ ξ_k :=
    Filter.EventuallyEq.of_eq (condExp_const (ℱ.le k) ξ_k)
  have hce_g2 :
      P[fun ω ↦ (L * α k ^ 2 / 2) *
          ‖gradientEstimate f σ_h γ h n sData Φ θ k ω‖ ^ 2 | ℱ k] =ᵐ[P]
        (L * α k ^ 2 / 2) •
          P[fun ω ↦ ‖gradientEstimate f σ_h γ h n sData Φ θ k ω‖ ^ 2 | ℱ k] :=
    condExp_smul (L * α k ^ 2 / 2) _ _
  have hg2_bound := condExp_gradientEstimate_norm_sq_le hnoise hpert hloss hchan hind hiter k
  filter_upwards [hmono, hce_add, hce_t1a, hce_t1b, hce_δ, hce_dk, hce_inn,
    hce_t2, hce_ξ, hce_g2, hg2_bound] with ω
    hm ha ht1a ht1b hδ hdk hinn ht2 hξ hg2 hgb
  dsimp only [t1, t2, d_k, ξ_k, c₁, c₂, c₃, L] at hm ha ht1a ht1b hδ hdk hinn ht2 hξ hg2 hgb ⊢
  have hβ₃_pos : 0 < β₃ := hsmooth.1
  have hL_nn : 0 ≤ (N : ℝ) * β₃ * α k ^ 2 / 2 := by positivity
  have h1 : (P[suboptimalityGap F θ θStar (k + 1) | ℱ k]) ω ≤
      suboptimalityGap F θ θStar k ω -
        (estimatorScale β₁ K_hh σ_h * α k * γ k / 2) * ‖gradient F (θ k ω)‖ ^ 2 +
        (estimatorScale β₁ K_hh σ_h *
          sharpBiasNormConst N β₁ β₂ β₃ K_hh σ_h σ_n ^ 2 * α k * γ k ^ 3 / 2) +
        ((N : ℝ) * β₃ * α k ^ 2 / 2) * gradNormSqBound N β₂ C σ_h σ_n := by
    have hstep1 := hm.trans_eq ha
    rw [Pi.add_apply, ht1a, Pi.sub_apply, ht1b, Pi.sub_apply, hδ, hinn, Pi.zero_apply, sub_zero,
      hdk, ht2, Pi.add_apply, hξ, hg2, Pi.smul_apply, smul_eq_mul] at hstep1
    have hmul_g := mul_le_mul_of_nonneg_left hgb hL_nn
    linarith
  linarith [show ((N : ℝ) * β₃ * α k ^ 2 / 2) * gradNormSqBound N β₂ C σ_h σ_n =
    (N : ℝ) * β₃ * gradNormSqBound N β₂ C σ_h σ_n * α k ^ 2 / 2 by ring]

/-- **Almost-sure summability of weighted squared gradient norms (Appendix C.2 eq. `(15)`)**:
Taking expectations in `condExp_suboptimalityGap_le`, telescoping the partial sums, and applying
Tonelli's theorem (`lintegral_tsum`) yields
$\sum_{k=0}^\infty \alpha_k \gamma_k \|\nabla F(\theta_k)\|^2 < \infty$ almost surely. -/
theorem summable_weighted_grad_norm_sq_ae {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ} {D : Fin N → Measure S}
    {Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {θStar : EuclideanSpace ℝ (Fin d)}
    {C σ_h K_hh σ_n β₁ β₂ β₃ : ℝ}
    {α γ : ℕ → ℝ} {h n : Fin N → ℕ → Ω → ℝ} {sData : Fin N → ℕ → Ω → S}
    {Φ θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {θInit : Ω → EuclideanSpace ℝ (Fin d)}
    (hnoise : NoiseAssumption P n σ_n)
    (hpert : PerturbationAssumption P Φ β₁ β₂)
    (hloss : LocalLossAssumption f D Fᵢ C)
    (hsmooth : ObjectiveSmoothnessAssumption Fᵢ F θStar β₃)
    (hchan : ChannelModelAssumption P h σ_h K_hh)
    (hind : RoundIndependenceAssumption P ℱ D h n sData Φ θInit)
    (hiter : IsZoflIterate f σ_h α γ h n sData Φ θInit θ)
    (hstep : StepSizeAssumption α γ) :
    ∀ᵐ ω ∂P, Summable (fun k : ℕ ↦ α k * γ k * ‖gradient F (θ k ω)‖ ^ 2) := by
  have hadapt := zoflIterate_stronglyAdapted hloss hind hiter
  have hgrad_cont : Continuous (gradient F) := continuous_gradient_of_smooth hsmooth
  have hσ := hchan.1
  have hK := hchan.2.1
  have hβ₁ := hpert.1
  have hβ₂ := hpert.2.1
  have hC := hloss.1
  have hσn := hnoise.1
  have hβ₃ := hsmooth.1
  have hc₁_pos : 0 < estimatorScale β₁ K_hh σ_h := by
    rw [estimatorScale_def]; positivity
  let c₁ := estimatorScale β₁ K_hh σ_h
  let c₂ := gradNormSqBound N β₂ C σ_h σ_n
  let c₃ := sharpBiasNormConst N β₁ β₂ β₃ K_hh σ_h σ_n
  let L := (N : ℝ) * β₃
  have hstep_int : ∀ k : ℕ,
      (c₁ * α k * γ k / 2) * ∫ ω, ‖gradient F (θ k ω)‖ ^ 2 ∂P ≤
        ∫ ω, suboptimalityGap F θ θStar k ω ∂P -
          ∫ ω, suboptimalityGap F θ θStar (k + 1) ω ∂P +
          c₁ * c₃ ^ 2 * α k * γ k ^ 3 / 2 + L * c₂ * α k ^ 2 / 2 := by
    intro k
    have hL2_k := suboptimalityGap_and_grad_norm_sq_integrable hloss hsmooth hind hiter k
    let ξ : ℝ := c₁ * c₃ ^ 2 * α k * γ k ^ 3 / 2 + L * c₂ * α k ^ 2 / 2
    let rhs : Ω → ℝ := fun ω ↦
      suboptimalityGap F θ θStar k ω - (c₁ * α k * γ k / 2) * ‖gradient F (θ k ω)‖ ^ 2 + ξ
    have hint_rhs : Integrable rhs P :=
      (hL2_k.1.sub (hL2_k.2.2.const_mul _)).add (integrable_const _)
    have hce : P[suboptimalityGap F θ θStar (k + 1) | ℱ k] ≤ᵐ[P] rhs := by
      refine (condExp_suboptimalityGap_le hnoise hpert hloss hsmooth hchan hind hiter k
        (hstep.1 k) (hstep.2.1 k)).mono fun ω hω ↦ ?_
      dsimp only [rhs, ξ, c₁, c₂, c₃, L] at hω ⊢
      linarith
    have hmono :
        ∫ ω, (P[suboptimalityGap F θ θStar (k + 1) | ℱ k]) ω ∂P ≤ ∫ ω, rhs ω ∂P :=
      integral_mono_ae integrable_condExp hint_rhs hce
    rw [integral_condExp (ℱ.le k)] at hmono
    have hrhs_eq : ∫ ω, rhs ω ∂P =
        ∫ ω, suboptimalityGap F θ θStar k ω ∂P -
          (c₁ * α k * γ k / 2) * ∫ ω, ‖gradient F (θ k ω)‖ ^ 2 ∂P + ξ := by
      dsimp only [rhs]
      rw [integral_add (f := fun ω ↦ suboptimalityGap F θ θStar k ω -
            (c₁ * α k * γ k / 2) * ‖gradient F (θ k ω)‖ ^ 2) (g := fun _ ↦ ξ)
          (hL2_k.1.sub (hL2_k.2.2.const_mul _)) (integrable_const _),
        integral_sub (f := suboptimalityGap F θ θStar k)
          (g := fun ω ↦ (c₁ * α k * γ k / 2) * ‖gradient F (θ k ω)‖ ^ 2)
          hL2_k.1 (hL2_k.2.2.const_mul _),
        integral_const_mul, integral_const, probReal_univ, one_smul]
    rw [hrhs_eq] at hmono
    dsimp only [ξ] at hmono
    linarith
  have hc₂_nn : 0 ≤ c₂ := by dsimp only [c₂]; rw [gradNormSqBound_def]; positivity
  have hc₃_nn : 0 ≤ c₃ := by
    dsimp only [c₃]
    exact sharpBiasNormConst_nonneg hσ hK hβ₁ hβ₂ hβ₃
  let M : ℝ := (2 / c₁) * (∫ ω, suboptimalityGap F θ θStar 0 ω ∂P +
    (c₁ * c₃ ^ 2 / 2) * ∑' k : ℕ, α k * γ k ^ 3 +
    (L * c₂ / 2) * ∑' k : ℕ, α k ^ 2)
  have hpartial_le : ∀ K : ℕ,
      ∑ k ∈ Finset.range K, ∫ ω, α k * γ k * ‖gradient F (θ k ω)‖ ^ 2 ∂P ≤ M := by
    intro K
    have hsum_step :
        ∑ k ∈ Finset.range K, (c₁ * α k * γ k / 2) * ∫ ω, ‖gradient F (θ k ω)‖ ^ 2 ∂P ≤
          ∑ k ∈ Finset.range K, (∫ ω, suboptimalityGap F θ θStar k ω ∂P -
            ∫ ω, suboptimalityGap F θ θStar (k + 1) ω ∂P +
            (c₁ * c₃ ^ 2 * α k * γ k ^ 3 / 2 + L * c₂ * α k ^ 2 / 2)) :=
      Finset.sum_le_sum fun k _ ↦ by linarith [hstep_int k]
    have htel :
        ∑ k ∈ Finset.range K, (∫ ω, suboptimalityGap F θ θStar k ω ∂P -
            ∫ ω, suboptimalityGap F θ θStar (k + 1) ω ∂P) =
          ∫ ω, suboptimalityGap F θ θStar 0 ω ∂P -
            ∫ ω, suboptimalityGap F θ θStar K ω ∂P :=
      Finset.sum_range_sub' (fun k ↦ ∫ ω, suboptimalityGap F θ θStar k ω ∂P) K
    have hδK_nn : 0 ≤ ∫ ω, suboptimalityGap F θ θStar K ω ∂P :=
      integral_nonneg fun ω ↦
        show 0 ≤ suboptimalityGap F θ θStar K ω from
          sub_nonneg.mpr (hsmooth.2.2.2.2 (Set.mem_univ (θ K ω)))
    have hsum_xi1 :
        ∑ k ∈ Finset.range K, α k * γ k ^ 3 ≤ ∑' k : ℕ, α k * γ k ^ 3 :=
      hstep.2.2.2.2.2.1.sum_le_tsum (Finset.range K) fun k _ ↦ by
        have hα := hstep.1 k; have hγ := hstep.2.1 k; positivity
    have hsum_xi2 : ∑ k ∈ Finset.range K, α k ^ 2 ≤ ∑' k : ℕ, α k ^ 2 :=
      hstep.2.2.2.2.2.2.sum_le_tsum (Finset.range K) fun k _ ↦ sq_nonneg _
    have h_lhs_eq :
        ∑ k ∈ Finset.range K, (c₁ * α k * γ k / 2) * ∫ ω, ‖gradient F (θ k ω)‖ ^ 2 ∂P =
          (c₁ / 2) * ∑ k ∈ Finset.range K,
            ∫ ω, α k * γ k * ‖gradient F (θ k ω)‖ ^ 2 ∂P := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show (fun ω ↦ α k * γ k * ‖gradient F (θ k ω)‖ ^ 2) =
        fun ω ↦ (α k * γ k) * ‖gradient F (θ k ω)‖ ^ 2 from rfl, integral_const_mul]
      ring
    have h_rhs_le :
        ∑ k ∈ Finset.range K, (∫ ω, suboptimalityGap F θ θStar k ω ∂P -
            ∫ ω, suboptimalityGap F θ θStar (k + 1) ω ∂P +
            (c₁ * c₃ ^ 2 * α k * γ k ^ 3 / 2 + L * c₂ * α k ^ 2 / 2)) ≤
          ∫ ω, suboptimalityGap F θ θStar 0 ω ∂P +
            (c₁ * c₃ ^ 2 / 2) * ∑' k : ℕ, α k * γ k ^ 3 +
            (L * c₂ / 2) * ∑' k : ℕ, α k ^ 2 := by
      rw [Finset.sum_add_distrib, htel, Finset.sum_add_distrib]
      have h1 : ∑ k ∈ Finset.range K, c₁ * c₃ ^ 2 * α k * γ k ^ 3 / 2 =
          (c₁ * c₃ ^ 2 / 2) * ∑ k ∈ Finset.range K, α k * γ k ^ 3 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      have h2 : ∑ k ∈ Finset.range K, L * c₂ * α k ^ 2 / 2 =
          (L * c₂ / 2) * ∑ k ∈ Finset.range K, α k ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [h1, h2]
      have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
      have hm1 := mul_le_mul_of_nonneg_left hsum_xi1 (by positivity : 0 ≤ c₁ * c₃ ^ 2 / 2)
      have hm2 := mul_le_mul_of_nonneg_left hsum_xi2 (by positivity : 0 ≤ L * c₂ / 2)
      linarith
    have hcomb : (c₁ / 2) * ∑ k ∈ Finset.range K,
        ∫ ω, α k * γ k * ‖gradient F (θ k ω)‖ ^ 2 ∂P ≤
        ∫ ω, suboptimalityGap F θ θStar 0 ω ∂P +
          (c₁ * c₃ ^ 2 / 2) * ∑' k : ℕ, α k * γ k ^ 3 +
          (L * c₂ / 2) * ∑' k : ℕ, α k ^ 2 :=
      h_lhs_eq ▸ hsum_step.trans h_rhs_le
    have hmul := mul_le_mul_of_nonneg_left hcomb (show (0 : ℝ) ≤ 2 / c₁ by positivity)
    have hleft : (2 / c₁) * ((c₁ / 2) * ∑ k ∈ Finset.range K,
        ∫ ω, α k * γ k * ‖gradient F (θ k ω)‖ ^ 2 ∂P) =
        ∑ k ∈ Finset.range K, ∫ ω, α k * γ k * ‖gradient F (θ k ω)‖ ^ 2 ∂P := by
      rw [← mul_assoc,
        show (2 / c₁) * (c₁ / 2) = 1 from by rw [div_mul_div_comm, mul_comm 2 c₁,
          div_self (by positivity)],
        one_mul]
    dsimp only [M]
    linarith
  have hsum_int :
      Summable (fun k : ℕ ↦ ∫ ω, α k * γ k * ‖gradient F (θ k ω)‖ ^ 2 ∂P) :=
    summable_of_sum_range_le
      (fun k ↦ integral_nonneg fun ω ↦ by
        have hα := hstep.1 k; have hγ := hstep.2.1 k; positivity)
      hpartial_le
  let gENN : ℕ → Ω → ℝ≥0∞ :=
    fun k ω ↦ ENNReal.ofReal (α k * γ k * ‖gradient F (θ k ω)‖ ^ 2)
  have hgENN_meas : ∀ k : ℕ, Measurable (gENN k) := fun k ↦
    ENNReal.measurable_ofReal.comp
      ((continuous_const.mul (hgrad_cont.norm.pow 2)).measurable.comp
        ((hadapt.1 k).mono (ℱ.le k)).measurable)
  have hlint_eq : ∀ k : ℕ,
      ∫⁻ ω, gENN k ω ∂P = ENNReal.ofReal (∫ ω, α k * γ k * ‖gradient F (θ k ω)‖ ^ 2 ∂P) := by
    intro k
    have hint_k : Integrable (fun ω ↦ α k * γ k * ‖gradient F (θ k ω)‖ ^ 2) P :=
      (suboptimalityGap_and_grad_norm_sq_integrable hloss hsmooth hind hiter k).2.2.const_mul _
    exact (ofReal_integral_eq_lintegral_ofReal hint_k (ae_of_all P fun ω ↦ by
      have hα := hstep.1 k; have hγ := hstep.2.1 k; positivity)).symm
  have htsum_ne_top : ∫⁻ ω, (∑' k : ℕ, gENN k ω) ∂P ≠ ∞ := by
    rw [lintegral_tsum fun k ↦ (hgENN_meas k).aemeasurable]
    simp_rw [hlint_eq]
    exact hsum_int.tsum_ofReal_ne_top
  have hsum_meas : Measurable (fun ω ↦ ∑' k : ℕ, gENN k ω) := by
    have heq : (fun ω ↦ ∑' k : ℕ, gENN k ω) =
        fun ω ↦ ⨆ n : ℕ, ∑ k ∈ Finset.range n, gENN k ω :=
      funext fun _ ↦ ENNReal.tsum_eq_iSup_nat
    rw [heq]
    exact Measurable.iSup fun n ↦ Finset.measurable_sum _ fun k _ ↦ hgENN_meas k
  filter_upwards [ae_lt_top hsum_meas htsum_ne_top] with ω hω
  have hnn : Summable (fun k : ℕ ↦ (gENN k ω).toNNReal) :=
    ENNReal.summable_toNNReal_of_tsum_ne_top hω.ne
  refine (NNReal.summable_coe.mpr hnn).congr fun k ↦ ?_
  dsimp only [gENN]
  rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_ofReal]
  have hα := hstep.1 k; have hγ := hstep.2.1 k; positivity

/-- **Lemma 5 instantiated on the 1P-ZOFL stochastic error sequence**:
Under Assumptions 1–3 and 5, the centered gradient estimator noise
$e_k = g_k - \mathbb{E}[g_k \mid \mathcal{F}_k]$ satisfies
$\mathbb{P}\big(\limsup_{K \to \infty} \sup_{K' \ge K}
\|\sum_{k=K}^{K'} \alpha_k e_k\| \ge \nu\big) = 0$ for every $\nu > 0$. -/
theorem zofl_martingale_limsup_prob_eq_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ} {D : Fin N → Measure S}
    {Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {C σ_h K_hh σ_n β₁ β₂ ν : ℝ}
    {α γ : ℕ → ℝ} {h n : Fin N → ℕ → Ω → ℝ} {sData : Fin N → ℕ → Ω → S}
    {Φ θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {θInit : Ω → EuclideanSpace ℝ (Fin d)}
    (hnoise : NoiseAssumption P n σ_n)
    (hpert : PerturbationAssumption P Φ β₁ β₂)
    (hloss : LocalLossAssumption f D Fᵢ C)
    (hchan : ChannelModelAssumption P h σ_h K_hh)
    (hind : RoundIndependenceAssumption P ℱ D h n sData Φ θInit)
    (hiter : IsZoflIterate f σ_h α γ h n sData Φ θInit θ)
    (hstep : StepSizeAssumption α γ) (hν : 0 < ν) :
    P {ω | ENNReal.ofReal ν ≤ Filter.limsup
      (fun K : ℕ ↦ ⨆ (K' : ℕ) (_ : K ≤ K'),
        ENNReal.ofReal ‖∑ k ∈ Finset.Icc K K',
          α k • stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω‖)
      atTop} = 0 := by
  have hadapt := zoflIterate_stronglyAdapted hloss hind hiter
  have hg_L2 := gradientEstimate_memLp_two hnoise hpert hloss hchan hind hiter
  have hg_sq := integral_gradientEstimate_norm_sq_le hnoise hpert hloss hchan hind hiter
  have hc₂_nn : 0 ≤ gradNormSqBound N β₂ C σ_h σ_n := by
    rw [gradNormSqBound_def]
    have hβ₂ := hpert.2.1; have hC := hloss.1; have hσ := hchan.1; have hσn := hnoise.1
    positivity
  exact martingale_limsup_prob_eq_zero hc₂_nn hν
    (stochasticError_isMartingaleDifference hadapt.2 fun j ↦ (hg_L2 j).integrable one_le_two)
    (stochasticError_memLp_two (ℱ := ℱ) hg_L2)
    (stochasticError_integral_norm_sq_le hadapt.2 hg_L2 hg_sq)
    hstep.2.2.2.2.2.2

/-- **Counterexample to Appendix C.2 eq. `(14)`**:
Constructs a genuine 1P-ZOFL system satisfying every standing assumption (`N = 1, d = 1`,
`σ_h = 1`, `K_hh = 1`, `σ_n = 0`, `β₁ = 1/16`, `β₂ = 1/4`, `β₃ = 1/2`, `C = 1`,
$f_1(\theta, s) = (1 + \cos \theta)/2$, $\theta_0 = \pi/2$, $\theta^* = \pi$,
$\alpha_0 = 10$, $\gamma_0 = 1/10$, where $c_2 = 1/16 < 1$ and $c_3 = c_3^{\sharp}$) for
which the printed bound of eq. `(14)` with spurious $c_2$ multiplying $\frac{L}{c_1}
\sum_{k=0}^K \alpha_k^2 \|g_k\|^2$ fails on a positive-probability event at $K = 0$. -/
theorem appendix_c2_eq14_counterexample :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ)
      (f : Fin 1 → EuclideanSpace ℝ (Fin 1) → Unit → ℝ) (D : Fin 1 → Measure Unit)
      (Fᵢ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (F : EuclideanSpace ℝ (Fin 1) → ℝ) (θStar : EuclideanSpace ℝ (Fin 1))
      (α γ : ℕ → ℝ) (h n : Fin 1 → ℕ → Ω → ℝ) (sData : Fin 1 → ℕ → Ω → Unit)
      (Φ θ : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
      (θInit : Ω → EuclideanSpace ℝ (Fin 1)),
      NoiseAssumption P n 0 ∧
      PerturbationAssumption P Φ (1 / 16) (1 / 4) ∧
      LocalLossAssumption f D Fᵢ 1 ∧
      ObjectiveSmoothnessAssumption Fᵢ F θStar (1 / 2) ∧
      StepSizeAssumption α γ ∧
      ChannelModelAssumption P h 1 1 ∧
      RoundIndependenceAssumption P ℱ D h n sData Φ θInit ∧
      IsZoflIterate f 1 α γ h n sData Φ θInit θ ∧
      MemLp θInit 2 P ∧
      let c₁ := estimatorScale (1 / 16) 1 1
      let c₂ := gradNormSqBound 1 (1 / 4) 1 1 0
      let c₃ := sharpBiasNormConst 1 (1 / 16) (1 / 4) (1 / 2) 1 1 0
      let L := (1 : ℝ) * (1 / 2)
      0 < P.real {ω : Ω |
        (2 / c₁) * suboptimalityGap F θ θStar 0 ω -
          (2 / c₁) * ∑ k ∈ Finset.range 1,
            α k * ⟪gradient F (θ k ω),
              stochasticError P ℱ (gradientEstimate f 1 γ h n sData Φ θ) k ω⟫_ℝ +
          c₃ ^ 2 * ∑ k ∈ Finset.range 1, α k * γ k ^ 3 +
          (c₂ * L / c₁) * ∑ k ∈ Finset.range 1,
            α k ^ 2 * ‖gradientEstimate f 1 γ h n sData Φ θ k ω‖ ^ 2 <
        ∑ k ∈ Finset.range 1, α k * γ k * ‖gradient F (θ k ω)‖ ^ 2} := by
  let φ : ℝ → ℝ := fun x ↦ (1 + Real.cos x) / 2
  have hφ_bdd : ∀ x, |φ x| ≤ 1 := fun x ↦ by
    dsimp only [φ]
    have h1 := Real.neg_one_le_cos x
    have h2 := Real.cos_le_one x
    rw [abs_le]; constructor <;> linarith
  have hφ_lip : LipschitzWith 1 φ := LipschitzWith.of_dist_le_mul fun x y ↦ by
    have h1 := Real.lipschitzWith_cos.dist_le_mul x y
    simp only [φ, Real.dist_eq, NNReal.coe_one, one_mul] at h1 ⊢
    rw [show (1 + Real.cos x) / 2 - (1 + Real.cos y) / 2 =
      (Real.cos x - Real.cos y) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg (x - y)]
  have hφ_c2 : ContDiff ℝ 2 φ := (contDiff_const.add Real.contDiff_cos).div_const 2
  have hderiv_φ : deriv φ = fun x ↦ -(Real.sin x) / 2 := by
    ext z
    exact ((((Real.hasDerivAt_cos z).const_add 1).div_const 2).congr_deriv (by ring)).deriv
  have hφ_d2 : ∀ x, |deriv (deriv φ) x| ≤ 1 / 2 := fun x ↦ by
    have hd2 : deriv (deriv φ) x = -(Real.cos x) / 2 := by
      rw [hderiv_φ]
      exact ((((Real.hasDerivAt_sin x).neg).div_const 2).congr_deriv (by ring)).deriv
    rw [hd2, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.abs_cos_le_one x]
  have hφ_min : ∀ x, φ Real.pi ≤ φ x := fun x ↦ by
    simp only [φ, Real.cos_pi]
    linarith [Real.neg_one_le_cos x]
  obtain ⟨Ω, mΩ, P, _, ℱ, f, D, Fᵢ, F, θStar, α, γ, h, n, sData, Φ, θ, θInit,
    hnoise, hpert, hloss, hsmooth, hstep, hchan, hind, hiter,
    hF0_bot, ⟨hα0, hγ0⟩, hFi_eq, _, hθ0_val, hδ0_eq, hgrad0_eq, hh0_eq, hint_G, hP_ev⟩ :=
    exists_oneDevice_zofl_system φ Real.pi (Real.pi / 2) 1 (1 / 2) 1 (1 / 4) 10 (1 / 10) 1
      zero_lt_one (by norm_num) zero_lt_one (by norm_num) (by norm_num) (by norm_num)
      hφ_bdd hφ_lip hφ_c2 hφ_d2 hφ_min
  have hθ₀_const : θInit = fun _ ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ Real.pi / 2 := by
    ext ω j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    have h0 := congrFun hiter.1 ω
    simpa [h0] using hθ0_val ω
  have hθ₀ : MemLp θInit 2 P := by
    rw [hθ₀_const]
    exact memLp_const _
  have hpert1 : PerturbationAssumption P Φ (1 / 16) (1 / 4) := by
    convert hpert using 1; norm_num
  have hchan1 : ChannelModelAssumption P h 1 1 := by
    convert hchan using 1; norm_num
  refine ⟨Ω, mΩ, P, inferInstance, ℱ, f, D, Fᵢ, F, θStar, α, γ, h, n, sData, Φ, θ, θInit,
    hnoise, hpert1, hloss, hsmooth, hstep, hchan1, hind, hiter, hθ₀, ?_⟩
  dsimp only
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hs0 : e0 0 = 1 := by simp [e0, EuclideanSpace.single]
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he0_inner : ⟪e0, e0⟫_ℝ = 1 := by simp [e0]
  have hΦ_vec : ∀ ω', Φ 0 ω' = (Φ 0 ω' 0) • e0 := fun ω' ↦ by
    ext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj; simp [hs0]
  have hf_eq : ∀ θ_val (s : Unit), f 0 θ_val s = φ (θ_val 0) := fun θ_val s ↦ by
    have : IsProbabilityMeasure (D 0) := hloss.2.1 0
    have hconst : (fun t : Unit ↦ f 0 θ_val t) = fun _ ↦ f 0 θ_val s :=
      funext fun t ↦ congrArg (f 0 θ_val) (Subsingleton.elim t s)
    have hFi : Fᵢ 0 θ_val = expectedLocalLoss f D 0 θ_val := hloss.2.2.2.2.2 0 θ_val
    rw [expectedLocalLoss_def, hconst, integral_const, probReal_univ, one_smul] at hFi
    exact hFi.symm.trans (hFi_eq 0 θ_val)
  let g₀ : Ω → EuclideanSpace ℝ (Fin 1) := gradientEstimate f 1 γ h n sData Φ θ 0
  let Gs : ℝ → ℝ → ℝ := fun a b ↦ a * φ (Real.pi / 2 + (1 / 10) * a * b) * b
  have hg₀_form : ∀ ω', g₀ ω' = Gs (h 0 0 ω') (Φ 0 ω' 0) • e0 := by
    intro ω'
    have hn0 : n 0 0 ω' = 0 := (hh0_eq ω').2.1
    have hn1 : n 0 1 ω' = 0 := (hh0_eq ω').2.2
    have hh1 : h 0 1 ω' = h 0 0 ω' := (hh0_eq ω').1
    have hpert0 : (perturbedModel 1 γ h n Φ θ 0 ω') 0 =
        Real.pi / 2 + (1 / 10) * h 0 0 ω' * Φ 0 ω' 0 := by
      rw [perturbedModel_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hθ0_val ω',
        uplinkOneSignal_apply, Fin.sum_univ_one, hn0, hγ0]
      ring
    simp only [g₀, Gs, gradientEstimate_apply, uplinkTwoSignal_apply, Fin.sum_univ_one,
      normalizedLoss_apply, hf_eq, hpert0, hh1, hn1]
    rw [hΦ_vec ω', smul_smul]
    simp only [PiLp.smul_apply, smul_eq_mul, hs0, mul_one]
    congr 1
    ring
  have hcos_add : ∀ t : ℝ, Real.cos (Real.pi / 2 + t) = -Real.sin t := fun t ↦ by
    rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have hcos_sub : ∀ t : ℝ, Real.cos (Real.pi / 2 - t) = Real.sin t := Real.cos_pi_div_two_sub
  let v1 : ℝ≥0 := ⟨(1 : ℝ) ^ 2, sq_nonneg _⟩
  let ν : Measure ℝ := gaussianReal 0 v1
  have : IsProbabilityMeasure ν := by dsimp only [ν]; infer_instance
  have hL2_id : MemLp (fun x : ℝ ↦ x) 2 ν :=
    memLp_id_gaussianReal (μ := 0) (v := v1) 2
  have hGs_pos : ∀ x : ℝ, Gs x (1 / 4) = x * (1 - Real.sin (x / 40)) / 8 := fun x ↦ by
    dsimp only [Gs, φ]
    rw [show Real.pi / 2 + 1 / 10 * x * (1 / 4) = Real.pi / 2 + x / 40 by ring, hcos_add]
    ring
  have hGs_neg : ∀ x : ℝ, Gs x (-(1 / 4)) = -(x * (1 + Real.sin (x / 40)) / 8) := fun x ↦ by
    dsimp only [Gs, φ]
    rw [show Real.pi / 2 + 1 / 10 * x * -(1 / 4) = Real.pi / 2 - x / 40 by ring, hcos_sub]
    ring
  have hGm1 : Measurable (fun x : ℝ ↦ Gs x (1 / 4)) := by
    rw [show (fun x : ℝ ↦ Gs x (1 / 4)) = fun x ↦ x * (1 - Real.sin (x / 40)) / 8 from
      funext hGs_pos]
    exact ((continuous_id.mul (continuous_const.sub
      (Real.continuous_sin.comp (continuous_id.div_const 40)))).div_const 8).measurable
  have hGm2 : Measurable (fun x : ℝ ↦ Gs x (-(1 / 4))) := by
    rw [show (fun x : ℝ ↦ Gs x (-(1 / 4))) = fun x ↦ -(x * (1 + Real.sin (x / 40)) / 8) from
      funext hGs_neg]
    exact ((continuous_id.mul (continuous_const.add
      (Real.continuous_sin.comp (continuous_id.div_const 40)))).div_const 8).neg.measurable
  have hGi1 : Integrable (fun x : ℝ ↦ Gs x (1 / 4)) ν := by
    refine ((hL2_id.norm.integrable one_le_two).const_mul (1 / 4)).mono'
      hGm1.aestronglyMeasurable (ae_of_all ν fun x ↦ ?_)
    rw [hGs_pos x, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
      Real.norm_eq_abs]
    have h1 : |1 - Real.sin (x / 40)| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [Real.neg_one_le_sin (x / 40), Real.sin_le_one (x / 40)]
    nlinarith [abs_nonneg x]
  have hGi2 : Integrable (fun x : ℝ ↦ Gs x (-(1 / 4))) ν := by
    refine ((hL2_id.norm.integrable one_le_two).const_mul (1 / 4)).mono'
      hGm2.aestronglyMeasurable (ae_of_all ν fun x ↦ ?_)
    rw [hGs_neg x, Real.norm_eq_abs, abs_neg, abs_div, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 8), Real.norm_eq_abs]
    have h1 : |1 + Real.sin (x / 40)| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [Real.neg_one_le_sin (x / 40), Real.sin_le_one (x / 40)]
    nlinarith [abs_nonneg x]
  let μ : ℝ := ∫ ω', Gs (h 0 0 ω') (Φ 0 ω' 0) ∂P
  have hμ_abs : |μ| ≤ 1 / 320 := by
    have hμ_eq : μ = ∫ x : ℝ, (-(x * Real.sin (x / 40) / 8)) ∂ν := by
      dsimp only [μ]
      rw [hint_G Gs hGm1 hGm2 hGi1 hGi2, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hGi1.const_mul _) (hGi2.const_mul _)]
      refine integral_congr_ae (ae_of_all ν fun x ↦ ?_)
      dsimp only
      rw [hGs_pos x, hGs_neg x]
      ring
    rw [hμ_eq]
    have hint_sin : Integrable (fun x : ℝ ↦ -(x * Real.sin (x / 40) / 8)) ν := by
      have heq : (fun x : ℝ ↦ -(x * Real.sin (x / 40) / 8)) =
          fun x ↦ (1 / 2 : ℝ) * Gs x (1 / 4) + (1 / 2 : ℝ) * Gs x (-(1 / 4)) := by
        ext x; rw [hGs_pos x, hGs_neg x]; ring
      rw [heq]
      exact (hGi1.const_mul _).add (hGi2.const_mul _)
    have hint_dom : Integrable (fun x : ℝ ↦ x ^ 2 / 320) ν :=
      hL2_id.integrable_sq.div_const 320
    calc
      |∫ x : ℝ, -(x * Real.sin (x / 40) / 8) ∂ν|
        ≤ ∫ x : ℝ, |-(x * Real.sin (x / 40) / 8)| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ x : ℝ, x ^ 2 / 320 ∂ν := by
          refine integral_mono hint_sin.abs hint_dom fun x ↦ ?_
          rw [abs_neg, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
          have hsin_le : |Real.sin (x / 40)| ≤ |x| / 40 := by
            have h1 := Real.abs_sin_le_abs (x := x / 40)
            rwa [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 40)] at h1
          have hmul : |x| * |Real.sin (x / 40)| ≤ |x| * (|x| / 40) :=
            mul_le_mul_of_nonneg_left hsin_le (abs_nonneg x)
          have hsq : |x| * |x| = x ^ 2 := by rw [← sq, sq_abs]
          linarith [show |x| * (|x| / 40) = x ^ 2 / 40 by rw [← mul_div_assoc, hsq]]
      _ = 1 / 320 := by
          rw [integral_div, integral_sq_gaussianReal_zero 1]
          norm_num
  have hint_g₀ : ∫ ω', g₀ ω' ∂P = μ • e0 := by
    have hform : g₀ = fun ω' ↦ Gs (h 0 0 ω') (Φ 0 ω' 0) • e0 := funext hg₀_form
    rw [hform, integral_smul_const]
  have hbot : P[g₀ | ℱ 0] = fun _ ↦ μ • e0 := by
    rw [hF0_bot, condExp_bot, hint_g₀]
  have hgrad_vec : ∀ ω, gradient F (θ 0 ω) = (-1 / 2 : ℝ) • e0 := fun ω ↦ by
    have hθ_eq : θ 0 ω = (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ Real.pi / 2 := by
      ext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj; simp [hθ0_val ω]
    rw [hθ_eq, hgrad0_eq, hderiv_φ]
    dsimp only
    rw [Real.sin_pi_div_two]
    ext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj; simp [hs0]
  have hδ0_val : ∀ ω, suboptimalityGap F θ θStar 0 ω = 1 / 2 := fun ω ↦ by
    have h1 := congrFun hδ0_eq ω
    rw [h1]
    simp only [φ, Real.cos_pi_div_two, Real.cos_pi]
    ring
  have hc₁_eq : estimatorScale (1 / 16) 1 1 = 1 / 16 := by
    rw [estimatorScale_def]; ring
  have hc₂_eq : gradNormSqBound 1 (1 / 4) 1 1 0 = 1 / 16 := by
    rw [gradNormSqBound_def]; ring
  have hc₃_lt : sharpBiasNormConst 1 (1 / 16) (1 / 4) (1 / 2) 1 1 0 < 1 / 2 := by
    rw [sharpBiasNormConst_def]
    have hpi_gt : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    have hsqrt_lt : Real.sqrt (2 / Real.pi) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one (by linarith)]
      exact hpi_gt
    have h0 : (1 : ℝ) ^ 4 - 1 ^ 2 = 0 := by norm_num
    rw [h0, Real.sqrt_zero]
    have heq : (2 * ((1 : ℕ) : ℝ) ^ 2 * (1 / 2) * (1 / 4) ^ 3 / (1 / 16 * 1)) *
        Real.sqrt (2 / Real.pi) *
        ((2 * 1 + 0) / 1 + (((1 : ℕ) : ℝ) - 1) * 1 + ((1 : ℕ) : ℝ) * 1 ^ 3 * 0 ^ 2) =
        (1 / 2) * Real.sqrt (2 / Real.pi) := by
      push_cast; ring
    rw [heq]
    linarith
  have hc₃_nn : 0 ≤ sharpBiasNormConst 1 (1 / 16) (1 / 4) (1 / 2) 1 1 0 := by
    rw [sharpBiasNormConst_def]
    positivity
  have hsub : {ω : Ω | h 0 0 ω ∈ Set.Icc (3 / 2 : ℝ) 2 ∧ Φ 0 ω 0 = -(1 / 4)} ⊆
      {ω : Ω |
        (2 / estimatorScale (1 / 16) 1 1) * suboptimalityGap F θ θStar 0 ω -
          (2 / estimatorScale (1 / 16) 1 1) * ∑ k ∈ Finset.range 1,
            α k * ⟪gradient F (θ k ω),
              stochasticError P ℱ (gradientEstimate f 1 γ h n sData Φ θ) k ω⟫_ℝ +
          sharpBiasNormConst 1 (1 / 16) (1 / 4) (1 / 2) 1 1 0 ^ 2 *
            ∑ k ∈ Finset.range 1, α k * γ k ^ 3 +
          (gradNormSqBound 1 (1 / 4) 1 1 0 * ((1 : ℝ) * (1 / 2)) /
            estimatorScale (1 / 16) 1 1) * ∑ k ∈ Finset.range 1,
              α k ^ 2 * ‖gradientEstimate f 1 γ h n sData Φ θ k ω‖ ^ 2 <
        ∑ k ∈ Finset.range 1, α k * γ k * ‖gradient F (θ k ω)‖ ^ 2} := by
    intro ω ⟨⟨hh_lo, hh_hi⟩, hΦ_val⟩
    simp only [Set.mem_ofPred_eq, Finset.range_one, Finset.sum_singleton]
    set s : ℝ := Gs (h 0 0 ω) (Φ 0 ω 0)
    have hs_eq : s = -(h 0 0 ω * (1 + Real.sin (h 0 0 ω / 40)) / 8) := by
      dsimp only [s]
      rw [hΦ_val, hGs_neg]
    have hsin_nn : 0 ≤ Real.sin (h 0 0 ω / 40) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
    have hsin_le : Real.sin (h 0 0 ω / 40) ≤ 1 := Real.sin_le_one _
    have hs_hi : s ≤ -(3 / 16 : ℝ) := by rw [hs_eq]; nlinarith
    have hs_lo : -(1 / 2 : ℝ) ≤ s := by rw [hs_eq]; nlinarith
    have he₀_ω : stochasticError P ℱ (gradientEstimate f 1 γ h n sData Φ θ) 0 ω =
        (s - μ) • e0 := by
      rw [stochasticError_apply]
      change g₀ ω - (P[g₀ | ℱ 0]) ω = _
      rw [hg₀_form ω, hbot, ← sub_smul]
    have hinner : ⟪gradient F (θ 0 ω),
        stochasticError P ℱ (gradientEstimate f 1 γ h n sData Φ θ) 0 ω⟫_ℝ =
        -(1 / 2 : ℝ) * (s - μ) := by
      rw [hgrad_vec ω, he₀_ω, inner_smul_left, inner_smul_right, he0_inner]
      simp only [starRingEnd_apply, star_trivial]
      ring
    have hg_sq : ‖g₀ ω‖ ^ 2 ≤ 1 / 4 := by
      rw [hg₀_form ω, norm_smul, he0_norm, mul_one, Real.norm_eq_abs, sq_abs]
      nlinarith
    have hgrad_sq : ‖gradient F (θ 0 ω)‖ ^ 2 = 1 / 4 := by
      rw [hgrad_vec ω, norm_smul, he0_norm, mul_one, Real.norm_eq_abs, sq_abs]
      norm_num
    have hc₃_sq : sharpBiasNormConst 1 (1 / 16) (1 / 4) (1 / 2) 1 1 0 ^ 2 ≤ 1 / 4 := by
      nlinarith
    have hμ_bounds : -(1 / 320 : ℝ) ≤ μ ∧ μ ≤ 1 / 320 := abs_le.mp hμ_abs
    have hnorm_g_eq : ‖gradientEstimate f 1 γ h n sData Φ θ 0 ω‖ ^ 2 = ‖g₀ ω‖ ^ 2 := rfl
    rw [hδ0_val ω, hc₁_eq, hc₂_eq, hα0, hγ0, hinner, hgrad_sq, hnorm_g_eq]
    nlinarith
  have hmono : P.real {ω | h 0 0 ω ∈ Set.Icc (3 / 2 : ℝ) 2 ∧ Φ 0 ω 0 = -(1 / 4)} ≤
      P.real {ω : Ω |
        (2 / estimatorScale (1 / 16) 1 1) * suboptimalityGap F θ θStar 0 ω -
          (2 / estimatorScale (1 / 16) 1 1) * ∑ k ∈ Finset.range 1,
            α k * ⟪gradient F (θ k ω),
              stochasticError P ℱ (gradientEstimate f 1 γ h n sData Φ θ) k ω⟫_ℝ +
          sharpBiasNormConst 1 (1 / 16) (1 / 4) (1 / 2) 1 1 0 ^ 2 *
            ∑ k ∈ Finset.range 1, α k * γ k ^ 3 +
          (gradNormSqBound 1 (1 / 4) 1 1 0 * ((1 : ℝ) * (1 / 2)) /
            estimatorScale (1 / 16) 1 1) * ∑ k ∈ Finset.range 1,
              α k ^ 2 * ‖gradientEstimate f 1 γ h n sData Φ θ k ω‖ ^ 2 <
        ∑ k ∈ Finset.range 1, α k * γ k * ‖gradient F (θ k ω)‖ ^ 2} :=
    measureReal_mono hsub
  exact lt_of_lt_of_le (hP_ev (3 / 2) 2 (by norm_num)) hmono

end DescentAndSupermartingale

section SubgaussianGrowth

/-- **Finite-horizon subgaussian supremum tail bound (Appendix C.2, `1PZOFL.tex:536–542`)**:
For any $K \ge 1$, $\sigma > 0$, $t \ge 0$, and $\sigma^2$-subgaussian random variables
$X_1, \dots, X_K$,
$\mathbb{P}\big[\sup_{1 \le k \le K} X_k \ge \sqrt{2\sigma^2(\log K + t)}\big] \le e^{-t}$. -/
theorem subgaussian_sup_prob_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {K : ℕ} {σ t : ℝ} (hK : 1 ≤ K) (hσ : 0 < σ) (ht : 0 ≤ t)
    (hsubG : ∀ k ∈ Finset.Icc 1 K, HasSubgaussianMGF (X k) ⟨σ ^ 2, sq_nonneg σ⟩ P) :
    P.real {ω | Real.sqrt (2 * σ ^ 2 * (Real.log K + t)) ≤
        (Finset.Icc 1 K).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩ (fun k ↦ X k ω)} ≤
      Real.exp (-t) := by
  let s : Finset ℕ := Finset.Icc 1 K
  have hs : s.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩
  have h1_mem : (1 : ℕ) ∈ s := Finset.mem_Icc.mpr ⟨le_rfl, hK⟩
  have h_int := (hsubG 1 h1_mem).integrable_exp_mul 0
  simp only [zero_mul, Real.exp_zero] at h_int
  have : IsFiniteMeasure P :=
    (integrable_const_iff_isFiniteMeasure (c := (1 : ℝ)) one_ne_zero).mp h_int
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log K := Real.log_nonneg (Nat.one_le_cast.mpr hK)
  let u : ℝ := Real.sqrt (2 * σ ^ 2 * (Real.log K + t))
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hu_sq : u ^ 2 = 2 * σ ^ 2 * (Real.log K + t) := Real.sq_sqrt (by positivity)
  have hsub : {ω | u ≤ s.sup' hs (fun k ↦ X k ω)} ⊆ ⋃ k ∈ s, {ω | u ≤ X k ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop] at hω ⊢
    exact (Finset.le_sup'_iff hs).mp hω
  have hunion : P.real {ω | u ≤ s.sup' hs (fun k ↦ X k ω)} ≤
      ∑ k ∈ s, P.real {ω | u ≤ X k ω} :=
    (measureReal_mono hsub (measure_ne_top P _)).trans
      (measureReal_biUnion_finset_le s fun k ↦ {ω | u ≤ X k ω})
  have hterm : ∀ k ∈ s, P.real {ω | u ≤ X k ω} ≤ (K : ℝ)⁻¹ * Real.exp (-t) := by
    intro k hk
    have hmg := (hsubG k hk).measure_ge_le hu_nn
    have hexp_eq : Real.exp (-u ^ 2 / (2 * (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0))) =
        (K : ℝ)⁻¹ * Real.exp (-t) := by
      have harg : -u ^ 2 / (2 * ((⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) : ℝ)) = -(Real.log K + t) := by
        change -u ^ 2 / (2 * σ ^ 2) = -(Real.log K + t)
        rw [hu_sq]
        field_simp [hσ.ne']
      rw [harg, show -(Real.log K + t) = -Real.log K + -t by ring, Real.exp_add, Real.exp_neg,
        Real.exp_log hK_pos]
    exact hmg.trans_eq hexp_eq
  calc
    P.real {ω | u ≤ s.sup' hs (fun k ↦ X k ω)}
      ≤ ∑ k ∈ s, P.real {ω | u ≤ X k ω} := hunion
    _ ≤ ∑ _k ∈ s, (K : ℝ)⁻¹ * Real.exp (-t) := Finset.sum_le_sum hterm
    _ = (s.card : ℝ) * ((K : ℝ)⁻¹ * Real.exp (-t)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = Real.exp (-t) := by
        have hcard : s.card = K := by simp [s, Nat.card_Icc]
        rw [hcard]
        field_simp [hK_pos.ne']

/-- **Borel–Cantelli almost-sure growth bound for suprema of subgaussian random variables
(Appendix C.2, `1PZOFL.tex:544–551`)**:
If each $X_k$ ($k \ge 1$) is $\sigma^2$-subgaussian with $\sigma > 0$ and $c > 1$, then almost
surely $\sup_{1 \le k \le K} X_k \le \sqrt{2 \sigma^2 (1 + c) \log K}$ for all sufficiently
large $K$. -/
theorem borelCantelli_subgaussian_sup_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {σ c : ℝ} (hσ : 0 < σ) (hc : 1 < c)
    (hsubG : ∀ k : ℕ, 1 ≤ k → HasSubgaussianMGF (X k) ⟨σ ^ 2, sq_nonneg σ⟩ P) :
    ∀ᵐ ω ∂P, ∀ᶠ K : ℕ in atTop, ∀ hK : 1 ≤ K,
      (Finset.Icc 1 K).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩ (fun k ↦ X k ω) ≤
        Real.sqrt (2 * σ ^ 2 * (1 + c) * Real.log K) := by
  have h_int := (hsubG 1 le_rfl).integrable_exp_mul 0
  simp only [zero_mul, Real.exp_zero] at h_int
  have : IsFiniteMeasure P :=
    (integrable_const_iff_isFiniteMeasure (c := (1 : ℝ)) one_ne_zero).mp h_int
  let E : ℕ → Set Ω := fun K ↦
    {ω | ∃ hK : 1 ≤ K, Real.sqrt (2 * σ ^ 2 * (1 + c) * Real.log K) ≤
      (Finset.Icc 1 K).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩ (fun k ↦ X k ω)}
  have hprob_le : ∀ K : ℕ, P.real (E K) ≤ (K : ℝ) ^ (-c) := by
    intro K
    by_cases hK : 1 ≤ K
    · have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
      have hlog_nn : 0 ≤ Real.log K := Real.log_nonneg (Nat.one_le_cast.mpr hK)
      have hc_nn : 0 ≤ c := by linarith
      have ht_nn : 0 ≤ c * Real.log K := mul_nonneg hc_nn hlog_nn
      have hsup := subgaussian_sup_prob_le hK hσ ht_nn (X := X) fun k hk ↦
        hsubG k (Finset.mem_Icc.mp hk).1
      have hE_eq : E K = {ω | Real.sqrt (2 * σ ^ 2 * (Real.log K + c * Real.log K)) ≤
          (Finset.Icc 1 K).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩ (fun k ↦ X k ω)} := by
        ext ω
        simp only [E, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, hle⟩
          rwa [show 2 * σ ^ 2 * (Real.log K + c * Real.log K) =
            2 * σ ^ 2 * (1 + c) * Real.log K by ring]
        · intro hle
          refine ⟨hK, ?_⟩
          rwa [show 2 * σ ^ 2 * (1 + c) * Real.log K =
            2 * σ ^ 2 * (Real.log K + c * Real.log K) by ring]
      have hexp_eq : Real.exp (-(c * Real.log K)) = (K : ℝ) ^ (-c) := by
        rw [Real.rpow_def_of_pos hK_pos]
        congr 1
        ring
      rw [hE_eq]
      exact hsup.trans_eq hexp_eq
    · have hE_empty : E K = ∅ := by
        ext ω
        simp only [E, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hK', _⟩
        exact hK hK'
      rw [hE_empty, measureReal_empty]
      exact Real.rpow_nonneg (Nat.cast_nonneg K) (-c)
  have hsumm_real : Summable (fun K : ℕ ↦ P.real (E K)) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hprob_le
      (Real.summable_nat_rpow.mpr (by linarith))
  have htsum_ne_top : (∑' K : ℕ, P (E K)) ≠ ∞ := by
    have h_eq : (fun K : ℕ ↦ P (E K)) = fun K : ℕ ↦ ENNReal.ofReal (P.real (E K)) :=
      funext fun K ↦ (ofReal_measureReal (measure_ne_top P (E K))).symm
    rw [h_eq]
    exact hsumm_real.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem htsum_ne_top] with ω hω
  refine hω.mono fun K hK_not hK ↦ ?_
  simp only [E, Set.mem_ofPred_eq, not_exists] at hK_not
  exact (not_le.mp (hK_not hK)).le

/-- **Borel–Cantelli almost-sure $O(\sqrt{\log(k+1)})$ growth of subgaussian sequences
(Appendix C.2, `1PZOFL.tex:544–551`)**:
If each $X_k$ ($k \in \mathbb{N}$) is $\sigma^2$-subgaussian with $\sigma \ge 0$ and $c > 1$, then
almost surely $|X_k| \le \sqrt{2 \sigma^2 (1 + c) \log(k + 1)}$ for all sufficiently large $k$. -/
theorem borelCantelli_subgaussian_abs_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {σ c : ℝ} (hσ : 0 ≤ σ) (hc : 1 < c)
    (hsubG : ∀ k : ℕ, HasSubgaussianMGF (X k) ⟨σ ^ 2, sq_nonneg σ⟩ P) :
    ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop,
      |X k ω| ≤ Real.sqrt (2 * σ ^ 2 * (1 + c) * Real.log ((k : ℝ) + 1)) := by
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have hzero : ∀ᵐ ω ∂P, ∀ k : ℕ, X k ω = 0 := by
      rw [ae_all_iff]
      intro k
      have h0 : (⟨(0 : ℝ) ^ 2, sq_nonneg (0 : ℝ)⟩ : ℝ≥0) = 0 := by ext; norm_num
      have hk : HasSubgaussianMGF (X k) 0 P := h0 ▸ hsubG k
      exact hk.ae_eq_zero_of_hasSubgaussianMGF_zero
    filter_upwards [hzero] with ω hω
    exact Eventually.of_forall fun k ↦ by simp [hω k]
  · let Y : ℕ → Ω → ℝ := fun m ω ↦ X (m - 1) ω
    have hY_subG : ∀ m : ℕ, 1 ≤ m → HasSubgaussianMGF (Y m) ⟨σ ^ 2, sq_nonneg σ⟩ P :=
      fun m _ ↦ hsubG (m - 1)
    have hnegY_subG : ∀ m : ℕ, 1 ≤ m → HasSubgaussianMGF (-Y m) ⟨σ ^ 2, sq_nonneg σ⟩ P :=
      fun m hm ↦ (hY_subG m hm).neg
    have hae_pos := borelCantelli_subgaussian_sup_ae hσ_pos hc hY_subG
    have hae_neg := borelCantelli_subgaussian_sup_ae hσ_pos hc hnegY_subG
    filter_upwards [hae_pos, hae_neg] with ω hω_pos hω_neg
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hω_pos
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp hω_neg
    rw [eventually_atTop]
    refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
    have h1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
    have hmem : k + 1 ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨h1, le_rfl⟩
    have hcast : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
    have hle_pos : X k ω ≤ Real.sqrt (2 * σ ^ 2 * (1 + c) * Real.log ((k : ℝ) + 1)) := by
      have hsup := Finset.le_sup' (fun m ↦ Y m ω) hmem
      have hk_eq : X k ω = Y (k + 1) ω := by simp [Y]
      rw [hk_eq]
      exact hsup.trans (by simpa [hcast] using hK₁ (k + 1) (by omega) h1)
    have hle_neg : -(X k ω) ≤ Real.sqrt (2 * σ ^ 2 * (1 + c) * Real.log ((k : ℝ) + 1)) := by
      have hsup := Finset.le_sup' (fun m ↦ (-Y m) ω) hmem
      have hk_eq : -(X k ω) = (-Y (k + 1)) ω := by simp [Y]
      rw [hk_eq]
      exact hsup.trans (by simpa [hcast] using hK₂ (k + 1) (by omega) h1)
    exact abs_le.mpr ⟨by linarith, hle_pos⟩

/-- **Almost-sure $O(\sqrt{\log(k+1)})$ growth of the 1P-ZOFL gradient estimator norm
(Appendix C.2, `1PZOFL.tex:553–563`)**:
Under Assumptions 1–3, the wireless channel model, and subgaussian additive noise
$n_{i,2k+1}$, for any $c > 1$, almost surely
$\|g_k\| \le \beta_2 N \big(\frac{C}{\sigma_h} + \sigma_n\big) \sqrt{2 (1 + c) \log(k + 1)}$
for all sufficiently large $k$. -/
theorem gradientEstimate_norm_le_sqrt_log_ae {N d : ℕ} {S Ω : Type*} [MeasurableSpace S]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ} {D : Fin N → Measure S}
    {Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {C σ_h K_hh σ_n β₁ β₂ c : ℝ}
    {γ : ℕ → ℝ} {h n : Fin N → ℕ → Ω → ℝ} {sData : Fin N → ℕ → Ω → S}
    {Φ θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hnoise : NoiseAssumption P n σ_n)
    (hpert : PerturbationAssumption P Φ β₁ β₂)
    (hloss : LocalLossAssumption f D Fᵢ C)
    (hchan : ChannelModelAssumption P h σ_h K_hh)
    (hnoise_subG : ∀ (i : Fin N) (k : ℕ),
      HasSubgaussianMGF (n i (2 * k + 1)) ⟨σ_n ^ 2, sq_nonneg σ_n⟩ P)
    (hc : 1 < c) :
    ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop,
      ‖gradientEstimate f σ_h γ h n sData Φ θ k ω‖ ≤
        β₂ * (N : ℝ) * (C / σ_h + σ_n) *
          Real.sqrt (2 * (1 + c) * Real.log ((k : ℝ) + 1)) := by
  have hσ_h : 0 < σ_h := hchan.1
  have hσ_n : 0 ≤ σ_n := hnoise.1
  have hβ₂ : 0 < β₂ := hpert.2.1
  have hC : 0 ≤ C := hloss.1.le
  have hh_ae : ∀ i : Fin N, ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop,
      |h i (2 * k + 1) ω| ≤ Real.sqrt (2 * σ_h ^ 2 * (1 + c) * Real.log ((k : ℝ) + 1)) :=
    fun i ↦ borelCantelli_subgaussian_abs_ae hσ_h.le hc
      fun k ↦ hchan.hasSubgaussianMGF i (2 * k + 1)
  have hn_ae : ∀ i : Fin N, ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop,
      |n i (2 * k + 1) ω| ≤ Real.sqrt (2 * σ_n ^ 2 * (1 + c) * Real.log ((k : ℝ) + 1)) :=
    fun i ↦ borelCantelli_subgaussian_abs_ae hσ_n hc (hnoise_subG i)
  have hh_all : ∀ᵐ ω ∂P, ∀ i : Fin N, ∀ᶠ k : ℕ in atTop,
      |h i (2 * k + 1) ω| ≤ Real.sqrt (2 * σ_h ^ 2 * (1 + c) * Real.log ((k : ℝ) + 1)) :=
    ae_all_iff.mpr hh_ae
  have hn_all : ∀ᵐ ω ∂P, ∀ i : Fin N, ∀ᶠ k : ℕ in atTop,
      |n i (2 * k + 1) ω| ≤ Real.sqrt (2 * σ_n ^ 2 * (1 + c) * Real.log ((k : ℝ) + 1)) :=
    ae_all_iff.mpr hn_ae
  filter_upwards [hh_all, hn_all] with ω hω_h hω_n
  have hev_h : ∀ᶠ k : ℕ in atTop, ∀ i : Fin N,
      |h i (2 * k + 1) ω| ≤ Real.sqrt (2 * σ_h ^ 2 * (1 + c) * Real.log ((k : ℝ) + 1)) :=
    eventually_all.mpr hω_h
  have hev_n : ∀ᶠ k : ℕ in atTop, ∀ i : Fin N,
      |n i (2 * k + 1) ω| ≤ Real.sqrt (2 * σ_n ^ 2 * (1 + c) * Real.log ((k : ℝ) + 1)) :=
    eventually_all.mpr hω_n
  filter_upwards [hev_h, hev_n] with k hk_h hk_n
  have hsqrt_h : Real.sqrt (2 * σ_h ^ 2 * (1 + c) * Real.log ((k : ℝ) + 1)) =
      σ_h * Real.sqrt (2 * (1 + c) * Real.log ((k : ℝ) + 1)) := by
    rw [show 2 * σ_h ^ 2 * (1 + c) * Real.log ((k : ℝ) + 1) =
      σ_h ^ 2 * (2 * (1 + c) * Real.log ((k : ℝ) + 1)) by ring,
      Real.sqrt_mul (sq_nonneg σ_h), Real.sqrt_sq hσ_h.le]
  have hsqrt_n : Real.sqrt (2 * σ_n ^ 2 * (1 + c) * Real.log ((k : ℝ) + 1)) =
      σ_n * Real.sqrt (2 * (1 + c) * Real.log ((k : ℝ) + 1)) := by
    rw [show 2 * σ_n ^ 2 * (1 + c) * Real.log ((k : ℝ) + 1) =
      σ_n ^ 2 * (2 * (1 + c) * Real.log ((k : ℝ) + 1)) by ring,
      Real.sqrt_mul (sq_nonneg σ_n), Real.sqrt_sq hσ_n]
  have hup_le : |uplinkTwoSignal f σ_h γ h n sData Φ θ k ω| ≤
      (N : ℝ) * (C / σ_h + σ_n) * Real.sqrt (2 * (1 + c) * Real.log ((k : ℝ) + 1)) := by
    rw [uplinkTwoSignal_apply]
    calc
      |∑ i : Fin N, (h i (2 * k + 1) ω *
            normalizedLoss f σ_h i (perturbedModel σ_h γ h n Φ θ k ω)
              (sData i (2 * k + 1) ω) +
          n i (2 * k + 1) ω)|
        ≤ ∑ i : Fin N, |h i (2 * k + 1) ω *
            normalizedLoss f σ_h i (perturbedModel σ_h γ h n Φ θ k ω)
              (sData i (2 * k + 1) ω) +
            n i (2 * k + 1) ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, (C / σ_h + σ_n) * Real.sqrt (2 * (1 + c) * Real.log ((k : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hf_le : |normalizedLoss f σ_h i (perturbedModel σ_h γ h n Φ θ k ω)
              (sData i (2 * k + 1) ω)| ≤ C / σ_h ^ 2 := by
            rw [normalizedLoss_apply, abs_div, abs_of_pos (sq_pos_of_pos hσ_h)]
            exact div_le_div_of_nonneg_right (hloss.2.2.2.1 i _ _) (sq_nonneg σ_h)
          have hhi := (hk_h i).trans_eq hsqrt_h
          have hni := (hk_n i).trans_eq hsqrt_n
          have hprod : |h i (2 * k + 1) ω *
              normalizedLoss f σ_h i (perturbedModel σ_h γ h n Φ θ k ω)
                (sData i (2 * k + 1) ω)| ≤
              (σ_h * Real.sqrt (2 * (1 + c) * Real.log ((k : ℝ) + 1))) * (C / σ_h ^ 2) := by
            rw [abs_mul]
            exact mul_le_mul hhi hf_le (abs_nonneg _) (by positivity)
          have hterm_eq :
              (σ_h * Real.sqrt (2 * (1 + c) * Real.log ((k : ℝ) + 1))) * (C / σ_h ^ 2) +
                σ_n * Real.sqrt (2 * (1 + c) * Real.log ((k : ℝ) + 1)) =
              (C / σ_h + σ_n) * Real.sqrt (2 * (1 + c) * Real.log ((k : ℝ) + 1)) := by
            field_simp [hσ_h.ne']
          exact (abs_add_le _ _).trans ((add_le_add hprod hni).trans_eq hterm_eq)
      _ = (N : ℝ) * (C / σ_h + σ_n) * Real.sqrt (2 * (1 + c) * Real.log ((k : ℝ) + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  rw [gradientEstimate_apply, norm_smul, Real.norm_eq_abs]
  calc
    |uplinkTwoSignal f σ_h γ h n sData Φ θ k ω| * ‖Φ k ω‖
      ≤ ((N : ℝ) * (C / σ_h + σ_n) *
          Real.sqrt (2 * (1 + c) * Real.log ((k : ℝ) + 1))) * β₂ :=
        mul_le_mul hup_le (hpert.2.2.2.1 k ω) (norm_nonneg _) (by positivity)
    _ = β₂ * (N : ℝ) * (C / σ_h + σ_n) *
          Real.sqrt (2 * (1 + c) * Real.log ((k : ℝ) + 1)) := by
        ring

/-- **Logarithmic growth bound (Appendix C.2, `1PZOFL.tex:567`)**:
For every $\varepsilon > 0$ and $x \ge 1$, $\log x \le x^\varepsilon / \varepsilon$. -/
theorem real_log_le_rpow_div {ε x : ℝ} (hε : 0 < ε) (hx : 1 ≤ x) :
    Real.log x ≤ x ^ ε / ε :=
  Real.log_le_rpow_div (by linarith) hε

/-- **Summability of $\alpha_k^2 \log(k+1)$ for power-law step sizes
(Appendix C.2, `1PZOFL.tex:568–572`)**:
If $\alpha_k = \alpha_0 (1 + k)^{-(1/2 + \varepsilon'/2)}$ with $\varepsilon' > 0$, then
$\sum_{k=0}^\infty \alpha_k^2 \log(1 + k) < \infty$. -/
theorem summable_alpha_sq_mul_log_of_powerLaw (α₀ : ℝ) {ε' : ℝ} (hε' : 0 < ε') :
    Summable (fun k : ℕ ↦
      (α₀ * (1 + (k : ℝ)) ^ (-(1 / 2 + ε' / 2))) ^ 2 * Real.log (1 + (k : ℝ))) := by
  have hε : 0 < ε' / 2 := half_pos hε'
  have hbase : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(1 + ε' / 2))) :=
    Real.summable_nat_rpow.mpr (by linarith)
  rw [← summable_nat_add_iff 1] at hbase
  have hshift : Summable (fun k : ℕ ↦ (1 + (k : ℝ)) ^ (-(1 + ε' / 2))) :=
    hbase.congr fun k ↦ by push_cast; ring_nf
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
    (hshift.mul_left (α₀ ^ 2 / (ε' / 2)))
  · have hlog : 0 ≤ Real.log (1 + (k : ℝ)) :=
      Real.log_nonneg (by linarith [show (0 : ℝ) ≤ k by positivity])
    positivity
  · have hx_ge : (1 : ℝ) ≤ 1 + (k : ℝ) := by linarith [show (0 : ℝ) ≤ k by positivity]
    have hx_pos : (0 : ℝ) < 1 + (k : ℝ) := by positivity
    have hlog_le : Real.log (1 + (k : ℝ)) ≤ (1 + (k : ℝ)) ^ (ε' / 2) / (ε' / 2) :=
      real_log_le_rpow_div hε hx_ge
    have hsq : (α₀ * (1 + (k : ℝ)) ^ (-(1 / 2 + ε' / 2))) ^ 2 =
        α₀ ^ 2 * (1 + (k : ℝ)) ^ (-(1 + ε')) := by
      rw [mul_pow, ← Real.rpow_natCast ((1 + (k : ℝ)) ^ _), ← Real.rpow_mul hx_pos.le]
      congr 2
      norm_num; ring
    have hrpow : (1 + (k : ℝ)) ^ (-(1 + ε')) * (1 + (k : ℝ)) ^ (ε' / 2) =
        (1 + (k : ℝ)) ^ (-(1 + ε' / 2)) := by
      rw [← Real.rpow_add hx_pos]
      congr 1; ring
    calc
      (α₀ * (1 + (k : ℝ)) ^ (-(1 / 2 + ε' / 2))) ^ 2 * Real.log (1 + (k : ℝ))
        ≤ (α₀ ^ 2 * (1 + (k : ℝ)) ^ (-(1 + ε'))) * ((1 + (k : ℝ)) ^ (ε' / 2) / (ε' / 2)) := by
          rw [hsq]
          exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = (α₀ ^ 2 / (ε' / 2)) * ((1 + (k : ℝ)) ^ (-(1 + ε')) * (1 + (k : ℝ)) ^ (ε' / 2)) := by
          ring
      _ = (α₀ ^ 2 / (ε' / 2)) * (1 + (k : ℝ)) ^ (-(1 + ε' / 2)) := by rw [hrpow]

end SubgaussianGrowth

end Papers.arxiv_2401_17460
