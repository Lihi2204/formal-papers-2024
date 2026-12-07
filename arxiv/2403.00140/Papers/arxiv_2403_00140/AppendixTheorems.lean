module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polina Arsenteva, Mohamed Amine Benadjaoud,
   Hervé Cardot, "Bootstrap inference for linear regression between variables that are never
   jointly observed: application in in vivo experiments", arXiv:2403.00140 (v4),
   https://arxiv.org/abs/2403.00140. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.WeakConvergence.ContinuousMapping
public import PaperLib.Statistics.Asymptotic.StochasticEquicontinuityExt
public import PaperLib.Statistics.Asymptotic.HessianMEstimator
public import PaperLib.Statistics.Resampling.BootstrapCLTExt

/-!
# Appendix A: Classical Theorems in Asymptotic Statistics

This module formalizes Appendix A (`\section{Some classical theorems in asymptotic statistics}`)
of Polina Arsenteva, Mohamed Amine Benadjaoud, and Hervé Cardot, *"Bootstrap inference for linear
regression between variables that are never jointly observed: application in in vivo
experiments"*, `arXiv:2403.00140v4`, under standard Lean axioms:

1. **Continuous Mapping Theorem**: transfer of convergence in distribution, convergence in
   probability, and almost-sure convergence under maps continuous on a probability-`1` locus `C`.
2. **Newey–McFadden Lemma 2.9**: uniform convergence in probability on a compact parameter set `Θ`
   from pointwise convergence in probability, continuity of the limit `Q₀`, and stochastic
   `α`-Hölder equicontinuity.
3. **Newey–McFadden Theorem 2.1**: consistency in probability of exact maximizers (and minimizers)
   on compact parameter sets under uniform convergence in probability and strict unique optimality
   of the continuous limit objective `Q₀`.
4. **Newey–McFadden Theorem 3.1**: root-`n` multivariate Gaussian sandwich asymptotic normality of
   twice-differentiable Euclidean extremum estimators, together with Euclidean matrix-entry and
   `ContDiffOn ℝ 2` gradient-differentiability helpers and minimizer specializations.
5. **Bootstrap Means Central Limit Theorem**: almost-sure conditional Gaussian weak convergence of
   centered scaled bootstrap sample means for i.i.d. random vectors and scalars with finite second
   moments.

## Main declarations

- `Papers.arxiv_2403_00140.continuousMapping_inDistribution`,
  `Papers.arxiv_2403_00140.continuousMapping_inProb`,
  `Papers.arxiv_2403_00140.continuousMapping_ae`,
  `Papers.arxiv_2403_00140.continuousMapping_inDistribution_real`,
  `Papers.arxiv_2403_00140.continuousMapping_inProb_real`,
  `Papers.arxiv_2403_00140.continuousMapping_ae_real`: Mann–Wald continuous mapping theorems.
- `Papers.arxiv_2403_00140.the_newey_macfadden_1`,
  `Papers.arxiv_2403_00140.the_newey_macfadden_1_exists`: Newey–McFadden Lemma 2.9 in `sSup`
  and existential uniform-convergence forms.
- `Papers.arxiv_2403_00140.the_newey_macfadden_2`,
  `Papers.arxiv_2403_00140.the_newey_macfadden_2_exists`,
  `Papers.arxiv_2403_00140.the_newey_macfadden_2_min`,
  `Papers.arxiv_2403_00140.the_newey_macfadden_2_min_exists`: Newey–McFadden Theorem 2.1 for
  maximizers and minimizers.
- `Papers.arxiv_2403_00140.abs_entry_le_norm_toEuclideanCLM`,
  `Papers.arxiv_2403_00140.differentiableOn_gradient_of_contDiffOn`,
  `Papers.arxiv_2403_00140.the_newey_macfadden_3`,
  `Papers.arxiv_2403_00140.the_newey_macfadden_3_opNorm`,
  `Papers.arxiv_2403_00140.the_newey_macfadden_3_isMinOn`,
  `Papers.arxiv_2403_00140.the_newey_macfadden_3_isMinOn_opNorm`: Newey–McFadden Theorem 3.1
  and Euclidean `C²` minimizer specializations.
- `Papers.arxiv_2403_00140.the_bmclt`, `Papers.arxiv_2403_00140.the_bmclt_real`: multivariate
  and univariate bootstrap sample-mean central limit theorems.

## Source correspondence

Source: `Vivo_LR_11-24.tex` (`arXiv:2403.00140v4`).

- Continuous mapping theorem (`Vivo_LR_11-24.tex:508-511`): `continuousMapping_inDistribution`,
  `continuousMapping_inProb`, `continuousMapping_ae`, `continuousMapping_inDistribution_real`,
  `continuousMapping_inProb_real`, `continuousMapping_ae_real`.
- `\label{the:newey_macfadden_1}` (`Vivo_LR_11-24.tex:515-525`): `the_newey_macfadden_1`,
  `the_newey_macfadden_1_exists`.
- `\label{the:newey_macfadden_2}` (`Vivo_LR_11-24.tex:527-531`): `the_newey_macfadden_2`,
  `the_newey_macfadden_2_exists`, `the_newey_macfadden_2_min`,
  `the_newey_macfadden_2_min_exists`.
- `\label{the:newey_macfadden_3}` (`Vivo_LR_11-24.tex:537-544`): `the_newey_macfadden_3`,
  `the_newey_macfadden_3_opNorm`, `the_newey_macfadden_3_isMinOn`,
  `the_newey_macfadden_3_isMinOn_opNorm`.
- `\label{the:bmclt}` (`Vivo_LR_11-24.tex:548-555`): `the_bmclt`, `the_bmclt_real`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_00140

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Matrix

section ContinuousMappingTheorem

/-- **Continuous mapping theorem (convergence in distribution)**: if `X` converges in
distribution to `Z` along `l`, `g : ℝ^d → ℝ^m` is measurable, `Z ∈ C` with probability `1`, and
`g` is continuous at every point of `C`, then `g ∘ X` converges in distribution to `g ∘ Z`. -/
theorem continuousMapping_inDistribution {d m : ℕ} {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (i : ι) → Ω i → EuclideanSpace ℝ (Fin d)} {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hXZ : TendstoInDistribution X l Z P P') (hg : Measurable g)
    (hprob : P'.real {ω | Z ω ∈ C} = 1) (hgC : ∀ x ∈ C, ContinuousAt g x) :
    TendstoInDistribution (fun i ω ↦ g (X i ω)) l (fun ω ↦ g (Z ω)) P P' :=
  hXZ.comp_of_measureReal_eq_one hg hprob hgC

/-- **Continuous mapping theorem (convergence in probability)**: if `X` converges in
`μ`-probability to `X₀` along `l`, `g : ℝ^d → ℝ^m` is measurable, `X₀ ∈ C` with probability
`1`, and `g` is continuous at every point of `C`, then `g ∘ X` converges in `μ`-probability to
`g ∘ X₀`. -/
theorem continuousMapping_inProb {d m : ℕ} {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {l : Filter ι} [l.IsCountablyGenerated]
    {X : ι → Ω → EuclideanSpace ℝ (Fin d)} {X₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} {C : Set (EuclideanSpace ℝ (Fin d))}
    (h : TendstoInMeasure μ X l X₀) (hX : ∀ i, AEMeasurable (X i) μ)
    (hX₀ : AEMeasurable X₀ μ) (hg : Measurable g) (hprob : μ.real {ω | X₀ ω ∈ C} = 1)
    (hgC : ∀ x ∈ C, ContinuousAt g x) :
    TendstoInMeasure μ (fun i ω ↦ g (X i ω)) l (fun ω ↦ g (X₀ ω)) :=
  h.comp_of_measureReal_eq_one hX hX₀ hg hprob hgC

/-- **Continuous mapping theorem (almost-sure convergence)**: if `X i ω → X₀ ω` almost surely
along `l`, `X₀ ∈ C` with probability `1`, and `g : ℝ^d → ℝ^m` is continuous at every point of
`C`, then `g (X i ω) → g (X₀ ω)` almost surely along `l`. -/
theorem continuousMapping_ae {d m : ℕ} {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {l : Filter ι}
    {X : ι → Ω → EuclideanSpace ℝ (Fin d)} {X₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hX : ∀ᵐ ω ∂μ, Tendsto (fun i ↦ X i ω) l (𝓝 (X₀ ω))) (hX₀ : AEMeasurable X₀ μ)
    (hprob : μ.real {ω | X₀ ω ∈ C} = 1) (hgC : ∀ x ∈ C, ContinuousAt g x) :
    ∀ᵐ ω ∂μ, Tendsto (fun i ↦ g (X i ω)) l (𝓝 (g (X₀ ω))) :=
  ae_tendsto_comp_of_measureReal_eq_one hX₀ hX hprob hgC

/-- Real-valued specialization of
`Papers.arxiv_2403_00140.continuousMapping_inDistribution`. -/
theorem continuousMapping_inDistribution_real {d : ℕ} {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (i : ι) → Ω i → EuclideanSpace ℝ (Fin d)} {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hXZ : TendstoInDistribution X l Z P P') (hg : Measurable g)
    (hprob : P'.real {ω | Z ω ∈ C} = 1) (hgC : ∀ x ∈ C, ContinuousAt g x) :
    TendstoInDistribution (fun i ω ↦ g (X i ω)) l (fun ω ↦ g (Z ω)) P P' :=
  hXZ.comp_of_measureReal_eq_one hg hprob hgC

/-- Real-valued specialization of `Papers.arxiv_2403_00140.continuousMapping_inProb`. -/
theorem continuousMapping_inProb_real {d : ℕ} {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {l : Filter ι} [l.IsCountablyGenerated]
    {X : ι → Ω → EuclideanSpace ℝ (Fin d)} {X₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (h : TendstoInMeasure μ X l X₀) (hX : ∀ i, AEMeasurable (X i) μ)
    (hX₀ : AEMeasurable X₀ μ) (hg : Measurable g) (hprob : μ.real {ω | X₀ ω ∈ C} = 1)
    (hgC : ∀ x ∈ C, ContinuousAt g x) :
    TendstoInMeasure μ (fun i ω ↦ g (X i ω)) l (fun ω ↦ g (X₀ ω)) :=
  h.comp_of_measureReal_eq_one hX hX₀ hg hprob hgC

/-- Real-valued specialization of `Papers.arxiv_2403_00140.continuousMapping_ae`. -/
theorem continuousMapping_ae_real {d : ℕ} {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {l : Filter ι}
    {X : ι → Ω → EuclideanSpace ℝ (Fin d)} {X₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hX : ∀ᵐ ω ∂μ, Tendsto (fun i ↦ X i ω) l (𝓝 (X₀ ω))) (hX₀ : AEMeasurable X₀ μ)
    (hprob : μ.real {ω | X₀ ω ∈ C} = 1) (hgC : ∀ x ∈ C, ContinuousAt g x) :
    ∀ᵐ ω ∂μ, Tendsto (fun i ↦ g (X i ω)) l (𝓝 (g (X₀ ω))) :=
  ae_tendsto_comp_of_measureReal_eq_one hX₀ hX hprob hgC

end ContinuousMappingTheorem

section NeweyMcFaddenUniformConvergence

/-- **Newey–McFadden Lemma 2.9 (`sSup` form)**: if `Θ` is compact, `Q₀` is continuous on `Θ`,
`Q i · θ` converges in probability to `Q₀ θ` pointwise on `Θ`, and `Q` satisfies a stochastic
`α`-Hölder condition (`0 < α`) with `O_P(1)` modulus `B`, then
`sSup ((fun θ ↦ |Q i ω θ - Q₀ θ|) '' Θ)` converges in probability to `0`. -/
theorem the_newey_macfadden_1
    {ι Θ_space : Type*} [NormedAddCommGroup Θ_space] {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)]
    {Θ : Set Θ_space} {Q : (i : ι) → Ω i → Θ_space → ℝ} {Q₀ : Θ_space → ℝ}
    {B : (i : ι) → Ω i → ℝ} {α : ℝ}
    (hΘ : IsCompact Θ) (hQ₀ : ContinuousOn Q₀ Θ)
    (hpw : ∀ θ ∈ Θ, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ |Q i ω θ - Q₀ θ|}) l (𝓝 0))
    (hα : 0 < α) (hB : IsTightInProb l P B)
    (hHolder : ∀ i ω, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ,
      |Q i ω θ₁ - Q i ω θ₂| ≤ B i ω * ‖θ₁ - θ₂‖ ^ α)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ sSup ((fun θ ↦ |Q i ω θ - Q₀ θ|) '' Θ)}) l (𝓝 0) := by
  refine tendsto_prob_sSup_of_stochastic_holder hΘ hQ₀ hpw hα hB (fun i ω θ₁ hθ₁ θ₂ hθ₂ ↦ ?_) hε
  rw [dist_eq_norm]
  exact (hHolder i ω θ₁ hθ₁ θ₂ hθ₂).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (norm_nonneg _) α))

/-- **Newey–McFadden Lemma 2.9 (existential uniform form)**: under the hypotheses of
`Papers.arxiv_2403_00140.the_newey_macfadden_1`,
`(P i).real {ω | ∃ θ ∈ Θ, ε ≤ |Q i ω θ - Q₀ θ|}` converges to `0` along `l`. -/
theorem the_newey_macfadden_1_exists
    {ι Θ_space : Type*} [NormedAddCommGroup Θ_space] {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)]
    {Θ : Set Θ_space} {Q : (i : ι) → Ω i → Θ_space → ℝ} {Q₀ : Θ_space → ℝ}
    {B : (i : ι) → Ω i → ℝ} {α : ℝ}
    (hΘ : IsCompact Θ) (hQ₀ : ContinuousOn Q₀ Θ)
    (hpw : ∀ θ ∈ Θ, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ |Q i ω θ - Q₀ θ|}) l (𝓝 0))
    (hα : 0 < α) (hB : IsTightInProb l P B)
    (hHolder : ∀ i ω, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ,
      |Q i ω θ₁ - Q i ω θ₂| ≤ B i ω * ‖θ₁ - θ₂‖ ^ α)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ∃ θ ∈ Θ, ε ≤ |Q i ω θ - Q₀ θ|}) l (𝓝 0) := by
  refine tendsto_prob_exists_of_stochastic_holder hΘ hQ₀ hpw hα hB
    (fun i ω θ₁ hθ₁ θ₂ hθ₂ ↦ ?_) hε
  rw [dist_eq_norm]
  exact (hHolder i ω θ₁ hθ₁ θ₂ hθ₂).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (norm_nonneg _) α))

end NeweyMcFaddenUniformConvergence

section NeweyMcFaddenConsistency

/-- **Newey–McFadden Theorem 2.1 (maximizer consistency, `sSup` form)**: if `Θ` is compact, `Q₀`
is continuous on `Θ` with strict unique maximizer `θ₀ ∈ Θ`, `Q i ω` is eventually continuous on
`Θ`, `sSup ((fun θ ↦ |Q i ω θ - Q₀ θ|) '' Θ) → 0` in probability, and `θHat` is an eventual
maximizer of `Q` over `Θ`, then `‖θHat i ω - θ₀‖ → 0` in probability. -/
theorem the_newey_macfadden_2
    {ι Θ_space : Type*} [NormedAddCommGroup Θ_space] {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)]
    {Θ : Set Θ_space} {Q : (i : ι) → Ω i → Θ_space → ℝ} {Q₀ : Θ_space → ℝ}
    {θ₀ : Θ_space} {θHat : (i : ι) → Ω i → Θ_space}
    (hΘ : IsCompact Θ) (hθ₀ : θ₀ ∈ Θ) (hQ₀ : ContinuousOn Q₀ Θ)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ → Q₀ θ < Q₀ θ₀)
    (hQ_cont : ∀ᶠ i in l, ∀ ω, ContinuousOn (Q i ω) Θ)
    (hunif : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ sSup ((fun θ ↦ |Q i ω θ - Q₀ θ|) '' Θ)}) l (𝓝 0))
    (hmax : ∀ᶠ i in l, ∀ ω, θHat i ω ∈ Θ ∧ ∀ θ ∈ Θ, Q i ω θ ≤ Q i ω (θHat i ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖θHat i ω - θ₀‖}) l (𝓝 0) := by
  simpa only [← dist_eq_norm] using
    tendsto_prob_dist_of_continuousOn_sSup_of_unique_max
      hΘ hθ₀ hQ₀ huniq hQ_cont hunif hmax hε

/-- **Newey–McFadden Theorem 2.1 (maximizer consistency, existential uniform form)** without
requiring continuity of sample objectives `Q i ω`. -/
theorem the_newey_macfadden_2_exists
    {ι Θ_space : Type*} [NormedAddCommGroup Θ_space] {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)]
    {Θ : Set Θ_space} {Q : (i : ι) → Ω i → Θ_space → ℝ} {Q₀ : Θ_space → ℝ}
    {θ₀ : Θ_space} {θHat : (i : ι) → Ω i → Θ_space}
    (hΘ : IsCompact Θ) (hθ₀ : θ₀ ∈ Θ) (hQ₀ : ContinuousOn Q₀ Θ)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ → Q₀ θ < Q₀ θ₀)
    (hunif : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ∃ θ ∈ Θ, ε ≤ |Q i ω θ - Q₀ θ|}) l (𝓝 0))
    (hmax : ∀ᶠ i in l, ∀ ω, θHat i ω ∈ Θ ∧ ∀ θ ∈ Θ, Q i ω θ ≤ Q i ω (θHat i ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖θHat i ω - θ₀‖}) l (𝓝 0) := by
  simpa only [← dist_eq_norm] using
    tendsto_prob_dist_of_exists_uniform_of_unique_max hΘ hθ₀ hQ₀ huniq hunif hmax hε

/-- **Newey–McFadden Theorem 2.1 (minimizer consistency, `sSup` form)**: specialization to exact
minimizers on compact `Θ` when `Q₀` has strict unique minimizer `θ₀ ∈ Θ` and `Q i ω` is
eventually continuous on `Θ`. -/
theorem the_newey_macfadden_2_min
    {ι Θ_space : Type*} [NormedAddCommGroup Θ_space] {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)]
    {Θ : Set Θ_space} {Q : (i : ι) → Ω i → Θ_space → ℝ} {Q₀ : Θ_space → ℝ}
    {θ₀ : Θ_space} {θHat : (i : ι) → Ω i → Θ_space}
    (hΘ : IsCompact Θ) (hθ₀ : θ₀ ∈ Θ) (hQ₀ : ContinuousOn Q₀ Θ)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ → Q₀ θ₀ < Q₀ θ)
    (hQ_cont : ∀ᶠ i in l, ∀ ω, ContinuousOn (Q i ω) Θ)
    (hunif : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ sSup ((fun θ ↦ |Q i ω θ - Q₀ θ|) '' Θ)}) l (𝓝 0))
    (hmin : ∀ᶠ i in l, ∀ ω, θHat i ω ∈ Θ ∧ ∀ θ ∈ Θ, Q i ω (θHat i ω) ≤ Q i ω θ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖θHat i ω - θ₀‖}) l (𝓝 0) := by
  simpa only [← dist_eq_norm] using
    tendsto_prob_dist_of_continuousOn_sSup_of_unique_min
      hΘ hθ₀ hQ₀ huniq hQ_cont hunif hmin hε

/-- **Newey–McFadden Theorem 2.1 (minimizer consistency, existential uniform form)** without
requiring continuity of sample objectives `Q i ω`. -/
theorem the_newey_macfadden_2_min_exists
    {ι Θ_space : Type*} [NormedAddCommGroup Θ_space] {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)]
    {Θ : Set Θ_space} {Q : (i : ι) → Ω i → Θ_space → ℝ} {Q₀ : Θ_space → ℝ}
    {θ₀ : Θ_space} {θHat : (i : ι) → Ω i → Θ_space}
    (hΘ : IsCompact Θ) (hθ₀ : θ₀ ∈ Θ) (hQ₀ : ContinuousOn Q₀ Θ)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ → Q₀ θ₀ < Q₀ θ)
    (hunif : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ∃ θ ∈ Θ, ε ≤ |Q i ω θ - Q₀ θ|}) l (𝓝 0))
    (hmin : ∀ᶠ i in l, ∀ ω, θHat i ω ∈ Θ ∧ ∀ θ ∈ Θ, Q i ω (θHat i ω) ≤ Q i ω θ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖θHat i ω - θ₀‖}) l (𝓝 0) := by
  simpa only [← dist_eq_norm] using
    tendsto_prob_dist_of_exists_uniform_of_unique_min hΘ hθ₀ hQ₀ huniq hunif hmin hε

end NeweyMcFaddenConsistency

section NeweyMcFaddenAsymptoticNormality

/-- Every entry of a real square matrix `A` is bounded in absolute value by the Euclidean
operator norm `‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖`. -/
theorem abs_entry_le_norm_toEuclideanCLM {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) (j m : κ) :
    |A j m| ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := by
  have heval : Matrix.toEuclideanCLM (𝕜 := ℝ) A (EuclideanSpace.single m 1) j = A j m := by
    rw [Matrix.toEuclideanCLM_apply_apply]
    simp [EuclideanSpace.single, PiLp.single_apply]
  rw [← heval, ← Real.norm_eq_abs]
  calc
    ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) A (EuclideanSpace.single m 1)) j‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A (EuclideanSpace.single m 1)‖ := PiLp.norm_apply_le _ j
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖EuclideanSpace.single m (1 : ℝ)‖ :=
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm _
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := by simp

/-- On an open set `U ⊆ EuclideanSpace ℝ κ`, `ContDiffOn ℝ 2 f U` implies differentiability of
every coordinate of `gradient f` on `U`. -/
theorem differentiableOn_gradient_of_contDiffOn {κ : Type*} [Fintype κ]
    {f : EuclideanSpace ℝ κ → ℝ} {U : Set (EuclideanSpace ℝ κ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (j : κ) :
    DifferentiableOn ℝ (fun x ↦ gradient f x j) U := by
  classical
  let L : (EuclideanSpace ℝ κ →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)
  have hfun : (fun x ↦ gradient f x j) = L ∘ fderiv ℝ f := by
    ext x
    simp [L, gradient_apply]
  rw [hfun]
  intro x hx
  have hf_at : ContDiffAt ℝ 2 f x := hf.contDiffAt (hU.mem_nhds hx)
  have hfderiv : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf_at.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  exact (L.differentiableAt.comp x hfderiv).differentiableWithinAt

private lemma entrywise_tendsto_of_opNorm_tendsto
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {N_nhd : Set (EuclideanSpace ℝ κ)}
    {Q : (n : ℕ) → Ω n → EuclideanSpace ℝ κ → ℝ}
    {H_lim : EuclideanSpace ℝ κ → Matrix κ κ ℝ}
    (hH_unif : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | ∃ θ ∈ N_nhd, ε ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (euclidHessianMatrix (Q n ω) θ - H_lim θ)‖}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real
      {ω | ∃ θ ∈ N_nhd, ∃ j m : κ,
        ε ≤ |euclidHessianMatrix (Q n ω) θ j m - H_lim θ j m|})
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_) (hH_unif ε hε)
  rintro ω ⟨θ, hθ, j, m, hge⟩
  refine ⟨θ, hθ, hge.trans ?_⟩
  simpa only [Matrix.sub_apply] using
    abs_entry_le_norm_toEuclideanCLM (euclidHessianMatrix (Q n ω) θ - H_lim θ) j m

private lemma opNorm_tendsto_of_sSup_tendsto
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {N_nhd : Set (EuclideanSpace ℝ κ)}
    {Q : (n : ℕ) → Ω n → EuclideanSpace ℝ κ → ℝ}
    {H_lim : EuclideanSpace ℝ κ → Matrix κ κ ℝ}
    (hbdd : ∀ᶠ n in atTop, ∀ ω, BddAbove ((fun θ ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
      (euclidHessianMatrix (Q n ω) θ - H_lim θ)‖) '' N_nhd))
    (hH_unif : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | ε ≤ sSup ((fun θ ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (euclidHessianMatrix (Q n ω) θ - H_lim θ)‖) '' N_nhd)}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real
      {ω | ∃ θ ∈ N_nhd, ε ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (euclidHessianMatrix (Q n ω) θ - H_lim θ)‖}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hH_unif ε hε)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (hbdd.mono fun n hn ↦ ?_)
  refine measureReal_mono ?_
  rintro ω ⟨θ, hθ, hge⟩
  exact hge.trans (le_csSup (hn ω) ⟨θ, hθ, rfl⟩)

private lemma isSymm_of_contDiffOn_opNorm_tendsto
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {N_nhd : Set (EuclideanSpace ℝ κ)} {θ₀ : EuclideanSpace ℝ κ}
    {Q : (n : ℕ) → Ω n → EuclideanSpace ℝ κ → ℝ}
    {H_lim : EuclideanSpace ℝ κ → Matrix κ κ ℝ}
    (hN_nhd : N_nhd ∈ 𝓝 θ₀)
    (hC2 : ∀ᶠ n in atTop, ∀ ω, ContDiffOn ℝ 2 (Q n ω) (interior N_nhd))
    (hH_unif : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | ∃ θ ∈ N_nhd, ε ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (euclidHessianMatrix (Q n ω) θ - H_lim θ)‖}) atTop (𝓝 0)) :
    (H_lim θ₀).IsSymm := by
  ext j m
  rw [Matrix.transpose_apply]
  suffices h : ∀ ε : ℝ, 0 < ε → |H_lim θ₀ m j - H_lim θ₀ j m| < ε by
    by_contra hne
    exact (lt_irrefl _ (h _ (abs_pos.mpr (sub_ne_zero.mpr hne)))).elim
  intro ε hε
  have hδ : 0 < ε / 2 := half_pos hε
  have hlt1 : ∀ᶠ n in atTop, (P n).real {ω | ∃ θ ∈ N_nhd, ε / 2 ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (euclidHessianMatrix (Q n ω) θ - H_lim θ)‖} < 1 :=
    (hH_unif (ε / 2) hδ).eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨n, hC2_n, hlt_n⟩ := (hC2.and hlt1).exists
  have hne_univ : {ω | ∃ θ ∈ N_nhd, ε / 2 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
      (euclidHessianMatrix (Q n ω) θ - H_lim θ)‖} ≠ Set.univ := by
    intro heq
    have huniv : (P n).real Set.univ = 1 := by simp [measureReal_def]
    rw [heq, huniv] at hlt_n
    exact lt_irrefl 1 hlt_n
  have ⟨ω, hω⟩ : ∃ ω, ∀ θ ∈ N_nhd,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (euclidHessianMatrix (Q n ω) θ - H_lim θ)‖ < ε / 2 := by
    by_contra! hall
    exact hne_univ (Set.eq_univ_of_forall hall)
  have hθ₀_int : θ₀ ∈ interior N_nhd := mem_interior_iff_mem_nhds.mpr hN_nhd
  have hsymm : (euclidHessianMatrix (Q n ω) θ₀).IsSymm :=
    isSymm_euclidHessianMatrix
      ((hC2_n ω).contDiffAt (isOpen_interior.mem_nhds hθ₀_int))
  have heq_entry : euclidHessianMatrix (Q n ω) θ₀ m j = euclidHessianMatrix (Q n ω) θ₀ j m :=
    congrFun (congrFun hsymm.eq j) m
  have hnorm_lt := hω θ₀ (interior_subset hθ₀_int)
  have h1 : |euclidHessianMatrix (Q n ω) θ₀ m j - H_lim θ₀ m j| < ε / 2 := by
    simpa only [Matrix.sub_apply] using
      (abs_entry_le_norm_toEuclideanCLM
        (euclidHessianMatrix (Q n ω) θ₀ - H_lim θ₀) m j).trans_lt hnorm_lt
  have h2 : |euclidHessianMatrix (Q n ω) θ₀ j m - H_lim θ₀ j m| < ε / 2 := by
    simpa only [Matrix.sub_apply] using
      (abs_entry_le_norm_toEuclideanCLM
        (euclidHessianMatrix (Q n ω) θ₀ - H_lim θ₀) j m).trans_lt hnorm_lt
  rw [abs_lt] at h1 h2 ⊢
  constructor <;> linarith

/-- **Newey–McFadden Theorem 3.1 (`sSup` operator-norm form)**: root-`n` multivariate Gaussian
asymptotic normality of twice-differentiable Euclidean extremum estimators under `sSup`
operator-norm uniform convergence of `euclidHessianMatrix (Q n ω)` to `H_lim` on
`N_nhd ∈ 𝓝 θ₀`. -/
theorem the_newey_macfadden_3
    {κ Ω' Ω'' : Type*} [Fintype κ] [DecidableEq κ]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {Θ N_nhd : Set (EuclideanSpace ℝ κ)} {θ₀ : EuclideanSpace ℝ κ}
    {Q : (n : ℕ) → Ω n → EuclideanSpace ℝ κ → ℝ}
    {θHat : (n : ℕ) → Ω n → EuclideanSpace ℝ κ}
    {H_lim : EuclideanSpace ℝ κ → Matrix κ κ ℝ} {Sigma_mat : Matrix κ κ ℝ}
    {Z : Ω' → EuclideanSpace ℝ κ} {W : Ω'' → EuclideanSpace ℝ κ}
    (hθ₀_int : θ₀ ∈ interior Θ) (hN_nhd : N_nhd ∈ 𝓝 θ₀)
    (hθ_meas : ∀ n, AEMeasurable (θHat n) (P n))
    (hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖θHat n ω - θ₀‖}) atTop (𝓝 0))
    (hfoc : ∀ᶠ n in atTop, ∀ ω, θHat n ω ∈ interior Θ ∩ interior N_nhd →
      gradient (Q n ω) (θHat n ω) = 0)
    (hdiff : ∀ᶠ n in atTop, ∀ ω, ∀ j : κ,
      DifferentiableOn ℝ (fun x ↦ gradient (Q n ω) x j) (interior N_nhd))
    (hCLT : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • gradient (Q n ω) θ₀) atTop Z P P')
    (hSigma : Sigma_mat.PosSemidef)
    (hZ : HasLaw Z (multivariateGaussian 0 Sigma_mat) P')
    (hH_cont : ContinuousAt H_lim θ₀) (hH_unit : IsUnit (H_lim θ₀).det)
    (hH_symm : (H_lim θ₀).IsSymm)
    (hbdd : ∀ᶠ n in atTop, ∀ ω, BddAbove ((fun θ ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
      (euclidHessianMatrix (Q n ω) θ - H_lim θ)‖) '' N_nhd))
    (hH_unif : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | ε ≤ sSup ((fun θ ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (euclidHessianMatrix (Q n ω) θ - H_lim θ)‖) '' N_nhd)}) atTop (𝓝 0))
    (hW : HasLaw W (multivariateGaussian 0
      ((H_lim θ₀)⁻¹ * Sigma_mat * (H_lim θ₀)⁻¹)) P'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θHat n ω - θ₀)) atTop W P P'' :=
  tendstoInDistribution_mEstimator_symm_multivariateGaussian
    hθ₀_int hN_nhd hθ_meas hθ_cons hfoc hdiff hCLT hSigma hZ hH_cont hH_unit hH_symm
    (fun _ hε ↦ entrywise_tendsto_of_opNorm_tendsto
      (fun _ hc ↦ opNorm_tendsto_of_sSup_tendsto hbdd hH_unif hc) hε)
    hW

/-- **Newey–McFadden Theorem 3.1 (existential operator-norm form)** without requiring a `BddAbove`
hypothesis on the Hessian discrepancy over `N_nhd`. -/
theorem the_newey_macfadden_3_opNorm
    {κ Ω' Ω'' : Type*} [Fintype κ] [DecidableEq κ]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {Θ N_nhd : Set (EuclideanSpace ℝ κ)} {θ₀ : EuclideanSpace ℝ κ}
    {Q : (n : ℕ) → Ω n → EuclideanSpace ℝ κ → ℝ}
    {θHat : (n : ℕ) → Ω n → EuclideanSpace ℝ κ}
    {H_lim : EuclideanSpace ℝ κ → Matrix κ κ ℝ} {Sigma_mat : Matrix κ κ ℝ}
    {Z : Ω' → EuclideanSpace ℝ κ} {W : Ω'' → EuclideanSpace ℝ κ}
    (hθ₀_int : θ₀ ∈ interior Θ) (hN_nhd : N_nhd ∈ 𝓝 θ₀)
    (hθ_meas : ∀ n, AEMeasurable (θHat n) (P n))
    (hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖θHat n ω - θ₀‖}) atTop (𝓝 0))
    (hfoc : ∀ᶠ n in atTop, ∀ ω, θHat n ω ∈ interior Θ ∩ interior N_nhd →
      gradient (Q n ω) (θHat n ω) = 0)
    (hdiff : ∀ᶠ n in atTop, ∀ ω, ∀ j : κ,
      DifferentiableOn ℝ (fun x ↦ gradient (Q n ω) x j) (interior N_nhd))
    (hCLT : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • gradient (Q n ω) θ₀) atTop Z P P')
    (hSigma : Sigma_mat.PosSemidef)
    (hZ : HasLaw Z (multivariateGaussian 0 Sigma_mat) P')
    (hH_cont : ContinuousAt H_lim θ₀) (hH_unit : IsUnit (H_lim θ₀).det)
    (hH_symm : (H_lim θ₀).IsSymm)
    (hH_unif : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | ∃ θ ∈ N_nhd, ε ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (euclidHessianMatrix (Q n ω) θ - H_lim θ)‖}) atTop (𝓝 0))
    (hW : HasLaw W (multivariateGaussian 0
      ((H_lim θ₀)⁻¹ * Sigma_mat * (H_lim θ₀)⁻¹)) P'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θHat n ω - θ₀)) atTop W P P'' := by
  have hinv_symm : (H_lim θ₀)⁻¹.transpose = (H_lim θ₀)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hH_symm.eq]
  exact tendstoInDistribution_mEstimator_opNorm_multivariateGaussian
    hθ₀_int hN_nhd hθ_meas hθ_cons hfoc hdiff hCLT hSigma hZ hH_cont hH_unit hH_unif
    (hinv_symm.symm ▸ hW)

/-- **Newey–McFadden Theorem 3.1 (`C²` minimizer specialization, `sSup` operator-norm form)**:
for minimizers `θHat` of eventually `ContDiffOn ℝ 2` objectives `Q n ω` on `interior N_nhd`, the
interior first-order condition, gradient differentiability, and symmetry `(H_lim θ₀).IsSymm` are
discharged automatically. -/
theorem the_newey_macfadden_3_isMinOn
    {κ Ω' Ω'' : Type*} [Fintype κ] [DecidableEq κ]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {Θ N_nhd : Set (EuclideanSpace ℝ κ)} {θ₀ : EuclideanSpace ℝ κ}
    {Q : (n : ℕ) → Ω n → EuclideanSpace ℝ κ → ℝ}
    {θHat : (n : ℕ) → Ω n → EuclideanSpace ℝ κ}
    {H_lim : EuclideanSpace ℝ κ → Matrix κ κ ℝ} {Sigma_mat : Matrix κ κ ℝ}
    {Z : Ω' → EuclideanSpace ℝ κ} {W : Ω'' → EuclideanSpace ℝ κ}
    (hθ₀_int : θ₀ ∈ interior Θ) (hN_nhd : N_nhd ∈ 𝓝 θ₀)
    (hθ_meas : ∀ n, AEMeasurable (θHat n) (P n))
    (hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖θHat n ω - θ₀‖}) atTop (𝓝 0))
    (hmin : ∀ᶠ n in atTop, ∀ ω, ∀ θ ∈ Θ, Q n ω (θHat n ω) ≤ Q n ω θ)
    (hC2 : ∀ᶠ n in atTop, ∀ ω, ContDiffOn ℝ 2 (Q n ω) (interior N_nhd))
    (hCLT : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • gradient (Q n ω) θ₀) atTop Z P P')
    (hSigma : Sigma_mat.PosSemidef)
    (hZ : HasLaw Z (multivariateGaussian 0 Sigma_mat) P')
    (hH_cont : ContinuousAt H_lim θ₀) (hH_unit : IsUnit (H_lim θ₀).det)
    (hbdd : ∀ᶠ n in atTop, ∀ ω, BddAbove ((fun θ ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
      (euclidHessianMatrix (Q n ω) θ - H_lim θ)‖) '' N_nhd))
    (hH_unif : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | ε ≤ sSup ((fun θ ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (euclidHessianMatrix (Q n ω) θ - H_lim θ)‖) '' N_nhd)}) atTop (𝓝 0))
    (hW : HasLaw W (multivariateGaussian 0
      ((H_lim θ₀)⁻¹ * Sigma_mat * (H_lim θ₀)⁻¹)) P'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θHat n ω - θ₀)) atTop W P P'' := by
  have hop : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | ∃ θ ∈ N_nhd, ε ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (euclidHessianMatrix (Q n ω) θ - H_lim θ)‖}) atTop (𝓝 0) :=
    fun _ hε ↦ opNorm_tendsto_of_sSup_tendsto hbdd hH_unif hε
  exact the_newey_macfadden_3 hθ₀_int hN_nhd hθ_meas hθ_cons
    (hmin.mono fun _ hi ω hmem ↦ gradient_eq_zero_of_isMinOn_of_mem_interior hmem.1 (hi ω))
    (hC2.mono fun _ hi ω j ↦ differentiableOn_gradient_of_contDiffOn isOpen_interior (hi ω) j)
    hCLT hSigma hZ hH_cont hH_unit (isSymm_of_contDiffOn_opNorm_tendsto hN_nhd hC2 hop)
    hbdd hH_unif hW

/-- **Newey–McFadden Theorem 3.1 (`C²` minimizer specialization, existential operator-norm form)**
without requiring a `BddAbove` hypothesis on the Hessian discrepancy over `N_nhd`. -/
theorem the_newey_macfadden_3_isMinOn_opNorm
    {κ Ω' Ω'' : Type*} [Fintype κ] [DecidableEq κ]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {Θ N_nhd : Set (EuclideanSpace ℝ κ)} {θ₀ : EuclideanSpace ℝ κ}
    {Q : (n : ℕ) → Ω n → EuclideanSpace ℝ κ → ℝ}
    {θHat : (n : ℕ) → Ω n → EuclideanSpace ℝ κ}
    {H_lim : EuclideanSpace ℝ κ → Matrix κ κ ℝ} {Sigma_mat : Matrix κ κ ℝ}
    {Z : Ω' → EuclideanSpace ℝ κ} {W : Ω'' → EuclideanSpace ℝ κ}
    (hθ₀_int : θ₀ ∈ interior Θ) (hN_nhd : N_nhd ∈ 𝓝 θ₀)
    (hθ_meas : ∀ n, AEMeasurable (θHat n) (P n))
    (hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖θHat n ω - θ₀‖}) atTop (𝓝 0))
    (hmin : ∀ᶠ n in atTop, ∀ ω, ∀ θ ∈ Θ, Q n ω (θHat n ω) ≤ Q n ω θ)
    (hC2 : ∀ᶠ n in atTop, ∀ ω, ContDiffOn ℝ 2 (Q n ω) (interior N_nhd))
    (hCLT : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • gradient (Q n ω) θ₀) atTop Z P P')
    (hSigma : Sigma_mat.PosSemidef)
    (hZ : HasLaw Z (multivariateGaussian 0 Sigma_mat) P')
    (hH_cont : ContinuousAt H_lim θ₀) (hH_unit : IsUnit (H_lim θ₀).det)
    (hH_unif : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | ∃ θ ∈ N_nhd, ε ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (euclidHessianMatrix (Q n ω) θ - H_lim θ)‖}) atTop (𝓝 0))
    (hW : HasLaw W (multivariateGaussian 0
      ((H_lim θ₀)⁻¹ * Sigma_mat * (H_lim θ₀)⁻¹)) P'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θHat n ω - θ₀)) atTop W P P'' :=
  the_newey_macfadden_3_opNorm hθ₀_int hN_nhd hθ_meas hθ_cons
    (hmin.mono fun _ hi ω hmem ↦ gradient_eq_zero_of_isMinOn_of_mem_interior hmem.1 (hi ω))
    (hC2.mono fun _ hi ω j ↦ differentiableOn_gradient_of_contDiffOn isOpen_interior (hi ω) j)
    hCLT hSigma hZ hH_cont hH_unit (isSymm_of_contDiffOn_opNorm_tendsto hN_nhd hC2 hH_unif)
    hH_unif hW

end NeweyMcFaddenAsymptoticNormality

section BootstrapMeansCLT

/-- **Central limit theorem for bootstrap means (multivariate)**: for i.i.d. random vectors
`X : ℕ → Ω → EuclideanSpace ℝ (Fin d)` with finite second moment `MemLp (X 0) 2 P`, conditionally
on `(X_i)` for `P`-almost every `ω`, `√(n + 1 : ℝ) • (TauCeti.finiteMean ℝ y -
TauCeti.finiteMean ℝ x_n)` converges in distribution to
`multivariateGaussian 0 (TauCeti.covMatrix (P.map (X 0)))`. -/
theorem the_bmclt {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hLp : MemLp (X 0) 2 P)
    (hZ : HasLaw Z (multivariateGaussian 0 (TauCeti.covMatrix (P.map (X 0)))) P') :
    ∀ᵐ ω ∂P, TendstoInDistribution
      (fun (n : ℕ) (y : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) ↦
        √(n + 1 : ℝ) • (TauCeti.finiteMean ℝ y -
          TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ X i.1 ω)))
      atTop Z
      (fun n ↦ bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ X i.1 ω)) P' :=
  ae_tendstoInDistribution_bootstrap_finiteMean_multivariateGaussian hindep hident hLp hZ

/-- **Central limit theorem for bootstrap means (univariate)**: for i.i.d. real random variables
`X : ℕ → Ω → ℝ` with finite second moment `MemLp (X 0) 2 P`, conditionally on `(X_i)` for
`P`-almost every `ω`, `√(n + 1 : ℝ) * (TauCeti.finiteMean ℝ y - TauCeti.finiteMean ℝ x_n)`
converges in distribution to `gaussianReal 0 ⟨Var[X 0; P], variance_nonneg (X 0) P⟩`. -/
theorem the_bmclt_real {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hLp : MemLp (X 0) 2 P)
    (hZ : HasLaw Z (gaussianReal 0 ⟨Var[X 0; P], variance_nonneg (X 0) P⟩) P') :
    ∀ᵐ ω ∂P, TendstoInDistribution
      (fun (n : ℕ) (y : Fin (n + 1) → ℝ) ↦
        √(n + 1 : ℝ) * (TauCeti.finiteMean ℝ y -
          TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ X i.1 ω)))
      atTop Z
      (fun n ↦ bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ X i.1 ω)) P' :=
  ae_tendstoInDistribution_bootstrap_finiteMean_gaussianReal hindep hident hLp hZ

end BootstrapMeansCLT

end Papers.arxiv_2403_00140
