module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Evans, Gun Ho Jang, "Relative
   belief inferences from decision theory", arXiv:2406.08732v1, https://arxiv.org/abs/2406.08732.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08732.Basic

import Mathlib.MeasureTheory.Measure.Real

/-!
# Relative Belief Inferences, Principle of Evidence, and Invariance

Formalization of Section 2.3 and the opening remarks of Section 5 of `arXiv:2406.08732v1`: the
relative belief ratio, Principle of Evidence, shrinking-neighborhood ratio limit, relative belief
estimates, plausible regions, inclusive and strict-inequality credible regions, evidence strength,
and exact invariance/equivariance under measurable reparameterizations, proved in Lean with
standard axioms.

## Main declarations

- `relativeBeliefRatio`, `setRelativeBeliefRatio`, `relativeBeliefRatio_posteriorDensity`,
  `relativeBeliefRatio_posteriorDensity_mul`.
- `HasEvidenceInFavor`, `HasEvidenceAgainst`, `HasNoEvidenceEitherWay`,
  `hasEvidenceInFavor_iff_setRelativeBeliefRatio_gt_one`,
  `hasEvidenceAgainst_iff_setRelativeBeliefRatio_lt_one`,
  `hasNoEvidenceEitherWay_iff_setRelativeBeliefRatio_eq_one`, `hasEvidenceInFavor_symm`.
- `tendsto_setRelativeBeliefRatio_nhds`.
- `IsRelativeBeliefEstimate`, `IsUniqueRelativeBeliefEstimate`,
  `one_le_relativeBeliefRatio_of_isRelativeBeliefEstimate`, `plausibleRegion`,
  `rbCredibleThreshold`, `rbCredibleRegion`, `le_measureReal_rbCredibleRegion`, `rbStrength`,
  `rbStrictThreshold`, `rbStrictCredibleRegion`, `plausibleRegion_subset_rbStrictCredibleRegion`,
  `plausibleRegion_ae_eq_rbStrictCredibleRegion`,
  `plausibleRegion_eq_rbStrictCredibleRegion_of_strict`,
  `rbStrength_eq_one_sub_measureReal_rbStrictCredibleRegion`.
- `reparamDensity`, `map_densityMeasure_equiv`, `relativeBeliefRatio_reparamDensity`,
  `isRelativeBeliefEstimate_reparamDensity_iff`,
  `isUniqueRelativeBeliefEstimate_reparamDensity_iff`, `plausibleRegion_reparamDensity`,
  `rbCredibleThreshold_reparamDensity`, `rbCredibleRegion_reparamDensity`,
  `rbStrength_reparamDensity`.

## Source correspondence

- Section 2.3, Eq. (3) (lines 302–444): relative belief ratio $RB_\Psi(\psi \mid x)$, Principle of
  Evidence, shrinking-neighborhood ratio limit, relative belief estimate $\psi_{RB}(x)$, plausible
  region $Pl_\Psi(x)$, relative belief $\gamma$-credible region $C_{\Psi,\gamma}(x)$, evidence
  strength $Str_\Psi(\psi_0 \mid x)$, and reparameterization invariance.
- Section 5 opening remarks (lines 956–975): strict-inequality relative belief credible regions and
  their quantile relations with $Pl_\Psi(x)$ and $Str_\Psi(\psi_0 \mid x)$.

## Formalization Notes

In the opening paragraph of Section 5 (`arXiv:2406.08732v1`, lines 962–963), the $(1 - \gamma)$-th
quantile threshold for the strict-inequality region $C_{\Psi,\gamma}(x) = \{\psi :
RB_\Psi(\psi \mid x) > c_\gamma(x)\}$ is printed as $\inf\{c : \Pi_\Psi(RB_\Psi(\psi \mid x) \le c
\mid x) \le 1 - \gamma\}$. Because the cumulative distribution function $c \mapsto \Pi_\Psi(RB_\Psi
\le c \mid x)$ vanishes as $c \to -\infty$, the printed inequality $\le 1 - \gamma$ holds for all
sufficiently negative $c$ when $\gamma < 1$, making the infimum $-\infty$; the prose on lines
963–970 explicitly identifies $c_\gamma(x)$ as the $(1 - \gamma)$-th quantile of the posterior
distribution of $RB_\Psi(\psi \mid x)$, which is $\inf\{c : \Pi_\Psi(RB_\Psi(\psi \mid x) \le c
\mid x) \ge 1 - \gamma\}$, and under which the stated identities for $Pl_\Psi(x)$ and
$Str_\Psi(\psi_0 \mid x)$ hold (`rbStrictThreshold`, `plausibleRegion_ae_eq_rbStrictCredibleRegion`,
`rbStrength_eq_one_sub_measureReal_rbStrictCredibleRegion`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_08732

/-! ### Section 2.3 and Section 5 Opening: Relative Belief Inferences and Invariance -/

section RelativeBelief

/-- Pointwise relative belief ratio
$RB_\Psi(\psi \mid x) = \pi_\Psi(\psi \mid x) / \pi_\Psi(\psi)$. -/
noncomputable def relativeBeliefRatio {E : Type*} (πΨ πPost : E → ℝ) (ψ : E) : ℝ := πPost ψ / πΨ ψ

/-- Definitional unfolding of `relativeBeliefRatio`. -/
lemma relativeBeliefRatio_def {E : Type*} (πΨ πPost : E → ℝ) :
    relativeBeliefRatio πΨ πPost = fun ψ ↦ πPost ψ / πΨ ψ := by rfl

/-- Evaluation of `relativeBeliefRatio` at $\psi$. -/
@[simp, grind =]
lemma relativeBeliefRatio_apply {E : Type*} (πΨ πPost : E → ℝ) (ψ : E) :
    relativeBeliefRatio πΨ πPost ψ = πPost ψ / πΨ ψ := by rfl

/-- Nonnegativity of `relativeBeliefRatio` for nonnegative prior and posterior densities. -/
lemma relativeBeliefRatio_nonneg {E : Type*} {πΨ πPost : E → ℝ} {ψ : E}
    (hπΨ : 0 ≤ πΨ ψ) (hπPost : 0 ≤ πPost ψ) : 0 ≤ relativeBeliefRatio πΨ πPost ψ :=
  div_nonneg hπPost hπΨ

/-- Set-based relative belief ratio $RB_\Psi(A \mid x) = \Pi_\Psi(A \mid x) / \Pi_\Psi(A)$. -/
noncomputable def setRelativeBeliefRatio {E : Type*} [MeasurableSpace E] (μΨ μPost : Measure E)
    (A : Set E) : ℝ := μPost.real A / μΨ.real A

/-- Definitional unfolding of `setRelativeBeliefRatio`. -/
lemma setRelativeBeliefRatio_def {E : Type*} [MeasurableSpace E] (μΨ μPost : Measure E) :
    setRelativeBeliefRatio μΨ μPost = fun A ↦ μPost.real A / μΨ.real A := by rfl

/-- Evaluation of `setRelativeBeliefRatio` on $A$. -/
@[simp, grind =]
lemma setRelativeBeliefRatio_apply {E : Type*} [MeasurableSpace E] (μΨ μPost : Measure E)
    (A : Set E) : setRelativeBeliefRatio μΨ μPost A = μPost.real A / μΨ.real A := by rfl

/-- Bayes' identity for the relative belief ratio: when $\pi_\Psi(\psi) > 0$, the ratio of marginal
posterior to marginal prior density equals $m(x \mid \psi) / m(x)$. -/
theorem relativeBeliefRatio_posteriorDensity {E 𝓧 : Type*} [MeasurableSpace E]
    (νΨ : Measure E) (πΨ : E → ℝ) (mCond : E → 𝓧 → ℝ) {ψ : E} (x : 𝓧) (hπΨ : 0 < πΨ ψ) :
    relativeBeliefRatio πΨ (fun ζ ↦ posteriorDensity νΨ πΨ mCond ζ x) ψ =
      mCond ψ x / priorPredictiveDensity νΨ πΨ mCond x := by
  rw [relativeBeliefRatio_apply, posteriorDensity_apply, div_right_comm,
    mul_div_cancel_left₀ _ hπΨ.ne']

/-- Multiplicative form of Bayes' identity for the relative belief ratio. -/
theorem relativeBeliefRatio_posteriorDensity_mul {E 𝓧 : Type*} [MeasurableSpace E]
    (νΨ : Measure E) (πΨ : E → ℝ) (mCond : E → 𝓧 → ℝ) {ψ : E} {x : 𝓧}
    (hπΨ : 0 < πΨ ψ) (hm : 0 < priorPredictiveDensity νΨ πΨ mCond x) :
    relativeBeliefRatio πΨ (fun ζ ↦ posteriorDensity νΨ πΨ mCond ζ x) ψ *
      priorPredictiveDensity νΨ πΨ mCond x = mCond ψ x := by
  rw [relativeBeliefRatio_posteriorDensity νΨ πΨ mCond x hπΨ, div_mul_cancel₀ _ hm.ne']

/-! #### Principle of Evidence -/

section PrincipleOfEvidence

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Principle of Evidence (in favor): $P(A \mid C) > P(A)$. -/
def HasEvidenceInFavor (P : Measure Ω) (A C : Set Ω) : Prop := P.real A < (P[|C]).real A

/-- Principle of Evidence (against): $P(A \mid C) < P(A)$. -/
def HasEvidenceAgainst (P : Measure Ω) (A C : Set Ω) : Prop := (P[|C]).real A < P.real A

/-- Principle of Evidence (neutral): $P(A \mid C) = P(A)$. -/
def HasNoEvidenceEitherWay (P : Measure Ω) (A C : Set Ω) : Prop := (P[|C]).real A = P.real A

/-- Definitional unfolding of `HasEvidenceInFavor`. -/
lemma hasEvidenceInFavor_def (P : Measure Ω) (A C : Set Ω) :
    HasEvidenceInFavor P A C = (P.real A < (P[|C]).real A) := by rfl

/-- Characterization of `HasEvidenceInFavor`. -/
@[grind =]
lemma hasEvidenceInFavor_iff {P : Measure Ω} {A C : Set Ω} :
    HasEvidenceInFavor P A C ↔ P.real A < (P[|C]).real A := by rfl

/-- Definitional unfolding of `HasEvidenceAgainst`. -/
lemma hasEvidenceAgainst_def (P : Measure Ω) (A C : Set Ω) :
    HasEvidenceAgainst P A C = ((P[|C]).real A < P.real A) := by rfl

/-- Characterization of `HasEvidenceAgainst`. -/
@[grind =]
lemma hasEvidenceAgainst_iff {P : Measure Ω} {A C : Set Ω} :
    HasEvidenceAgainst P A C ↔ (P[|C]).real A < P.real A := by rfl

/-- Definitional unfolding of `HasNoEvidenceEitherWay`. -/
lemma hasNoEvidenceEitherWay_def (P : Measure Ω) (A C : Set Ω) :
    HasNoEvidenceEitherWay P A C = ((P[|C]).real A = P.real A) := by rfl

/-- Characterization of `HasNoEvidenceEitherWay`. -/
@[grind =]
lemma hasNoEvidenceEitherWay_iff {P : Measure Ω} {A C : Set Ω} :
    HasNoEvidenceEitherWay P A C ↔ (P[|C]).real A = P.real A := by rfl

/-- Equivalence of evidence in favor with `setRelativeBeliefRatio P (P[|C]) A > 1` when
$P(A) > 0$. -/
theorem hasEvidenceInFavor_iff_setRelativeBeliefRatio_gt_one {P : Measure Ω} {A C : Set Ω}
    (hA : 0 < P.real A) : HasEvidenceInFavor P A C ↔ 1 < setRelativeBeliefRatio P (P[|C]) A := by
  rw [hasEvidenceInFavor_iff, setRelativeBeliefRatio_apply, one_lt_div hA]

/-- Equivalence of evidence against with `setRelativeBeliefRatio P (P[|C]) A < 1` when
$P(A) > 0$. -/
theorem hasEvidenceAgainst_iff_setRelativeBeliefRatio_lt_one {P : Measure Ω} {A C : Set Ω}
    (hA : 0 < P.real A) : HasEvidenceAgainst P A C ↔ setRelativeBeliefRatio P (P[|C]) A < 1 := by
  rw [hasEvidenceAgainst_iff, setRelativeBeliefRatio_apply, div_lt_one hA]

/-- Equivalence of neutral evidence with `setRelativeBeliefRatio P (P[|C]) A = 1` when
$P(A) > 0$. -/
theorem hasNoEvidenceEitherWay_iff_setRelativeBeliefRatio_eq_one {P : Measure Ω} {A C : Set Ω}
    (hA : 0 < P.real A) : HasNoEvidenceEitherWay P A C ↔ setRelativeBeliefRatio P (P[|C]) A = 1 :=
  by rw [hasNoEvidenceEitherWay_iff, setRelativeBeliefRatio_apply, div_eq_one_iff_eq hA.ne']

/-- Symmetry of `HasEvidenceInFavor` under positive prior probabilities $P(A), P(C) > 0$. -/
theorem hasEvidenceInFavor_symm {P : Measure Ω} {A C : Set Ω}
    (hmA : MeasurableSet A) (hmC : MeasurableSet C) (hA : 0 < P.real A) (hC : 0 < P.real C) :
    HasEvidenceInFavor P A C ↔ HasEvidenceInFavor P C A := by
  have hcondC : (P[|C]).real A = P.real (C ∩ A) / P.real C := by
    rw [measureReal_def, cond_apply hmC, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul,
      measureReal_def, measureReal_def]
  have hcondA : (P[|A]).real C = P.real (A ∩ C) / P.real A := by
    rw [measureReal_def, cond_apply hmA, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul,
      measureReal_def, measureReal_def]
  rw [hasEvidenceInFavor_iff, hasEvidenceInFavor_iff, hcondC, hcondA, lt_div_iff₀ hC,
    lt_div_iff₀ hA, Set.inter_comm, mul_comm]

end PrincipleOfEvidence

/-! #### Shrinking-Neighborhood Ratio Limit -/

private lemma tendsto_densityMeasure_real_div {E ι : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {νΨ : Measure E} {g : E → ℝ} {ψ : E} (hg_cont : ContinuousAt g ψ) (hg_nn : ∀ ζ, 0 ≤ g ζ)
    {l : Filter ι} {N : ι → Set E} (hN_meas : ∀ᶠ i in l, MeasurableSet (N i))
    (hN_nhds : ∀ U ∈ 𝓝 ψ, ∀ᶠ i in l, N i ⊆ U)
    (hN_pos : ∀ᶠ i in l, 0 < νΨ (N i) ∧ νΨ (N i) ≠ ∞) :
    Tendsto (fun i ↦ (densityMeasure νΨ g).real (N i) / νΨ.real (N i)) l (𝓝 (g ψ)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hU : g ⁻¹' Metric.ball (g ψ) (ε / 2) ∈ 𝓝 ψ :=
    hg_cont (Metric.ball_mem_nhds (g ψ) (half_pos hε))
  filter_upwards [hN_meas, hN_nhds _ hU, hN_pos] with i hi_meas hi_sub ⟨hi_pos, hi_fin⟩
  have hν_real_pos : 0 < νΨ.real (N i) := ENNReal.toReal_pos hi_pos.ne' hi_fin
  have hmem_abs : ∀ ζ ∈ N i, |g ζ - g ψ| < ε / 2 := fun ζ hζ ↦ by
    simpa [Metric.mem_ball, Real.dist_eq] using hi_sub hζ
  have h_lower_enn : ENNReal.ofReal (g ψ - ε / 2) * νΨ (N i) ≤ densityMeasure νΨ g (N i) := by
    rw [densityMeasure_apply _ _ hi_meas, ← setLIntegral_const]
    exact setLIntegral_mono' hi_meas fun ζ hζ ↦
      ENNReal.ofReal_le_ofReal (by linarith [(abs_lt.mp (hmem_abs ζ hζ)).1])
  have h_upper_enn : densityMeasure νΨ g (N i) ≤ ENNReal.ofReal (g ψ + ε / 2) * νΨ (N i) := by
    rw [densityMeasure_apply _ _ hi_meas, ← setLIntegral_const]
    exact setLIntegral_mono' hi_meas fun ζ hζ ↦
      ENNReal.ofReal_le_ofReal (by linarith [(abs_lt.mp (hmem_abs ζ hζ)).2])
  have h_fin_dens : densityMeasure νΨ g (N i) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hi_fin) h_upper_enn
  have h_upper_real : (densityMeasure νΨ g).real (N i) ≤ (g ψ + ε / 2) * νΨ.real (N i) := by
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hi_fin) h_upper_enn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [hg_nn ψ]), ← measureReal_def,
      ← measureReal_def] at htr
  have h_lower_real : (g ψ - ε / 2) * νΨ.real (N i) ≤ (densityMeasure νΨ g).real (N i) := by
    by_cases hnonneg : 0 ≤ g ψ - ε / 2
    · have htr := ENNReal.toReal_mono h_fin_dens h_lower_enn
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnonneg, ← measureReal_def,
        ← measureReal_def] at htr
    · push Not at hnonneg
      exact (mul_nonpos_of_nonpos_of_nonneg hnonneg.le hν_real_pos.le).trans measureReal_nonneg
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(le_div_iff₀ hν_real_pos).mpr h_lower_real],
    by linarith [(div_le_iff₀ hν_real_pos).mpr h_upper_real]⟩

/-- Shrinking-neighborhood limit for the relative belief ratio: if $\pi_\Psi$ and
$\pi_{\mathrm{post}}$ are continuous at $\psi$ with $\pi_\Psi(\psi) > 0$, and $N_i$ is a family of
measurable sets eventually contained in every neighborhood of $\psi$ with $0 < \nu_\Psi(N_i) <
\infty$, then $RB_\Psi(N_i \mid x) \to RB_\Psi(\psi \mid x)$. -/
theorem tendsto_setRelativeBeliefRatio_nhds {E ι : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {νΨ : Measure E} {πΨ πPost : E → ℝ} {ψ : E}
    (hπΨ_cont : ContinuousAt πΨ ψ) (hπPost_cont : ContinuousAt πPost ψ)
    (hπΨ_pos : 0 < πΨ ψ) (hπΨ_nn : ∀ ζ, 0 ≤ πΨ ζ) (hπPost_nn : ∀ ζ, 0 ≤ πPost ζ)
    {l : Filter ι} {N : ι → Set E} (hN_meas : ∀ᶠ i in l, MeasurableSet (N i))
    (hN_nhds : ∀ U ∈ 𝓝 ψ, ∀ᶠ i in l, N i ⊆ U)
    (hN_pos : ∀ᶠ i in l, 0 < νΨ (N i) ∧ νΨ (N i) ≠ ∞) :
    Tendsto (fun i ↦ setRelativeBeliefRatio (densityMeasure νΨ πΨ) (densityMeasure νΨ πPost) (N i))
      l (𝓝 (relativeBeliefRatio πΨ πPost ψ)) := by
  have ht_prior := tendsto_densityMeasure_real_div hπΨ_cont hπΨ_nn hN_meas hN_nhds hN_pos
  have ht_post := tendsto_densityMeasure_real_div hπPost_cont hπPost_nn hN_meas hN_nhds hN_pos
  refine (ht_post.div ht_prior hπΨ_pos.ne').congr' ?_
  filter_upwards [hN_pos] with i ⟨hi_pos, hi_fin⟩
  change (densityMeasure νΨ πPost).real (N i) / νΨ.real (N i) /
      ((densityMeasure νΨ πΨ).real (N i) / νΨ.real (N i)) =
    (densityMeasure νΨ πPost).real (N i) / (densityMeasure νΨ πΨ).real (N i)
  exact div_div_div_cancel_right₀ (ENNReal.toReal_pos hi_pos.ne' hi_fin).ne' _ _

/-! #### Relative Belief Estimate, Plausible Region, Credible Regions, and Strength -/

/-- Relative belief estimate predicate: $\psi_{RB}$ globally maximizes $RB_\Psi(\cdot \mid x)$. -/
def IsRelativeBeliefEstimate {E : Type*} (πΨ πPost : E → ℝ) (ψRB : E) : Prop :=
  ∀ ψ : E, relativeBeliefRatio πΨ πPost ψ ≤ relativeBeliefRatio πΨ πPost ψRB

/-- Definitional unfolding of `IsRelativeBeliefEstimate`. -/
lemma isRelativeBeliefEstimate_def {E : Type*} (πΨ πPost : E → ℝ) (ψRB : E) :
    IsRelativeBeliefEstimate πΨ πPost ψRB =
      ∀ ψ : E, relativeBeliefRatio πΨ πPost ψ ≤ relativeBeliefRatio πΨ πPost ψRB := by rfl

/-- Characterization of `IsRelativeBeliefEstimate`. -/
@[grind =]
lemma isRelativeBeliefEstimate_iff {E : Type*} {πΨ πPost : E → ℝ} {ψRB : E} :
    IsRelativeBeliefEstimate πΨ πPost ψRB ↔
      ∀ ψ : E, relativeBeliefRatio πΨ πPost ψ ≤ relativeBeliefRatio πΨ πPost ψRB := by rfl

/-- Unique relative belief estimate predicate. -/
def IsUniqueRelativeBeliefEstimate {E : Type*} (πΨ πPost : E → ℝ) (ψRB : E) : Prop :=
  IsRelativeBeliefEstimate πΨ πPost ψRB ∧
    ∀ ψ : E, ψ ≠ ψRB → relativeBeliefRatio πΨ πPost ψ < relativeBeliefRatio πΨ πPost ψRB

/-- Definitional unfolding of `IsUniqueRelativeBeliefEstimate`. -/
lemma isUniqueRelativeBeliefEstimate_def {E : Type*} (πΨ πPost : E → ℝ) (ψRB : E) :
    IsUniqueRelativeBeliefEstimate πΨ πPost ψRB =
      (IsRelativeBeliefEstimate πΨ πPost ψRB ∧
        ∀ ψ : E, ψ ≠ ψRB → relativeBeliefRatio πΨ πPost ψ < relativeBeliefRatio πΨ πPost ψRB) := by
  rfl

/-- Characterization of `IsUniqueRelativeBeliefEstimate`. -/
@[grind =]
lemma isUniqueRelativeBeliefEstimate_iff {E : Type*} {πΨ πPost : E → ℝ} {ψRB : E} :
    IsUniqueRelativeBeliefEstimate πΨ πPost ψRB ↔
      IsRelativeBeliefEstimate πΨ πPost ψRB ∧
        ∀ ψ : E, ψ ≠ ψRB → relativeBeliefRatio πΨ πPost ψ < relativeBeliefRatio πΨ πPost ψRB := by
  rfl

/-- Every relative belief estimate satisfies $RB_\Psi(\psi_{RB} \mid x) \ge 1$ when $\pi_\Psi > 0$
and both $\pi_\Psi$ and $\pi_{\mathrm{post}}$ integrate to $1$. -/
theorem one_le_relativeBeliefRatio_of_isRelativeBeliefEstimate {E : Type*} [MeasurableSpace E]
    {νΨ : Measure E} {πΨ πPost : E → ℝ} {ψRB : E}
    (hπΨ_pos : ∀ ψ, 0 < πΨ ψ) (hπΨ_int : Integrable πΨ νΨ) (hπPost_int : Integrable πPost νΨ)
    (hπΨ_norm : ∫ ψ, πΨ ψ ∂νΨ = 1) (hπPost_norm : ∫ ψ, πPost ψ ∂νΨ = 1)
    (hRB : IsRelativeBeliefEstimate πΨ πPost ψRB) :
    1 ≤ relativeBeliefRatio πΨ πPost ψRB := by
  have hint_le : ∫ ψ, πPost ψ ∂νΨ ≤ ∫ ψ, relativeBeliefRatio πΨ πPost ψRB * πΨ ψ ∂νΨ :=
    integral_mono hπPost_int (hπΨ_int.const_mul _) fun ψ ↦ (div_le_iff₀ (hπΨ_pos ψ)).mp (hRB ψ)
  rwa [integral_const_mul, hπΨ_norm, hπPost_norm, mul_one] at hint_le

/-- Plausible region $Pl_\Psi(x) = \{\psi : RB_\Psi(\psi \mid x) > 1\}$. -/
def plausibleRegion {E : Type*} (πΨ πPost : E → ℝ) : Set E :=
  {ψ | 1 < relativeBeliefRatio πΨ πPost ψ}

/-- Definitional unfolding of `plausibleRegion`. -/
lemma plausibleRegion_def {E : Type*} (πΨ πPost : E → ℝ) :
    plausibleRegion πΨ πPost = {ψ | 1 < relativeBeliefRatio πΨ πPost ψ} := by rfl

/-- Membership characterization for `plausibleRegion`. -/
@[simp, grind =]
lemma mem_plausibleRegion_iff {E : Type*} {πΨ πPost : E → ℝ} {ψ : E} :
    ψ ∈ plausibleRegion πΨ πPost ↔ 1 < relativeBeliefRatio πΨ πPost ψ := by rfl

/-- Threshold $c_\gamma(x) = \sup\{c : \Pi_\Psi(RB_\Psi(\psi \mid x) \ge c \mid x) \ge \gamma\}$. -/
noncomputable def rbCredibleThreshold {E : Type*} [MeasurableSpace E] (νΨ : Measure E)
    (πΨ πPost : E → ℝ) (γ : ℝ) : ℝ :=
  sSup {c : ℝ | γ ≤ (densityMeasure νΨ πPost).real {ψ | c ≤ relativeBeliefRatio πΨ πPost ψ}}

/-- Definitional unfolding of `rbCredibleThreshold`. -/
lemma rbCredibleThreshold_def {E : Type*} [MeasurableSpace E] (νΨ : Measure E)
    (πΨ πPost : E → ℝ) (γ : ℝ) : rbCredibleThreshold νΨ πΨ πPost γ =
      sSup {c : ℝ | γ ≤ (densityMeasure νΨ πPost).real {ψ | c ≤ relativeBeliefRatio πΨ πPost ψ}} :=
  by rfl

/-- Relative belief $\gamma$-credible region
$C_{\Psi,\gamma}(x) = \{\psi : RB_\Psi(\psi \mid x) \ge c_\gamma(x)\}$. -/
noncomputable def rbCredibleRegion {E : Type*} [MeasurableSpace E] (νΨ : Measure E)
    (πΨ πPost : E → ℝ) (γ : ℝ) : Set E :=
  {ψ | rbCredibleThreshold νΨ πΨ πPost γ ≤ relativeBeliefRatio πΨ πPost ψ}

/-- Definitional unfolding of `rbCredibleRegion`. -/
lemma rbCredibleRegion_def {E : Type*} [MeasurableSpace E] (νΨ : Measure E)
    (πΨ πPost : E → ℝ) (γ : ℝ) : rbCredibleRegion νΨ πΨ πPost γ =
      {ψ | rbCredibleThreshold νΨ πΨ πPost γ ≤ relativeBeliefRatio πΨ πPost ψ} := by rfl

/-- Membership characterization for `rbCredibleRegion`. -/
@[simp, grind =]
lemma mem_rbCredibleRegion_iff {E : Type*} [MeasurableSpace E] {νΨ : Measure E}
    {πΨ πPost : E → ℝ} {γ : ℝ} {ψ : E} : ψ ∈ rbCredibleRegion νΨ πΨ πPost γ ↔
      rbCredibleThreshold νΨ πΨ πPost γ ≤ relativeBeliefRatio πΨ πPost ψ := by rfl

/-- Nonemptiness of the threshold set of `rbCredibleThreshold` when $\gamma \le 1$. -/
lemma rbCredibleThresholdSet_nonempty {E : Type*} [MeasurableSpace E] {νΨ : Measure E}
    {πΨ πPost : E → ℝ} {γ : ℝ} [IsProbabilityMeasure (densityMeasure νΨ πPost)]
    (hγ : γ ≤ 1) (hπΨ : ∀ ψ, 0 ≤ πΨ ψ) (hπPost : ∀ ψ, 0 ≤ πPost ψ) :
    {c : ℝ | γ ≤ (densityMeasure νΨ πPost).real
      {ψ | c ≤ relativeBeliefRatio πΨ πPost ψ}}.Nonempty := by
  refine ⟨0, ?_⟩
  have huniv : {ψ : E | 0 ≤ relativeBeliefRatio πΨ πPost ψ} = Set.univ :=
    Set.eq_univ_of_forall fun ψ ↦ relativeBeliefRatio_nonneg (hπΨ ψ) (hπPost ψ)
  change γ ≤ (densityMeasure νΨ πPost).real {ψ | 0 ≤ relativeBeliefRatio πΨ πPost ψ}
  rw [huniv, probReal_univ]; exact hγ

/-- Upper boundedness of the threshold set of `rbCredibleThreshold` when $\gamma > 0$. -/
lemma rbCredibleThresholdSet_bddAbove {E : Type*} [MeasurableSpace E] {νΨ : Measure E}
    {πΨ πPost : E → ℝ} {γ : ℝ} [IsFiniteMeasure (densityMeasure νΨ πPost)]
    (hπΨ_meas : Measurable πΨ) (hπPost_meas : Measurable πPost) (hγ : 0 < γ) :
    BddAbove {c : ℝ | γ ≤ (densityMeasure νΨ πPost).real
      {ψ | c ≤ relativeBeliefRatio πΨ πPost ψ}} :=
  upperThresholdSet_bddAbove (hπPost_meas.div hπΨ_meas) hγ

/-- Nonnegativity of `rbCredibleThreshold` for $\gamma \in (0, 1]$. -/
lemma rbCredibleThreshold_nonneg {E : Type*} [MeasurableSpace E] {νΨ : Measure E}
    {πΨ πPost : E → ℝ} {γ : ℝ} [IsProbabilityMeasure (densityMeasure νΨ πPost)]
    (hπΨ_meas : Measurable πΨ) (hπPost_meas : Measurable πPost)
    (hπΨ : ∀ ψ, 0 ≤ πΨ ψ) (hπPost : ∀ ψ, 0 ≤ πPost ψ) (hγ : γ ∈ Set.Ioc 0 1) :
    0 ≤ rbCredibleThreshold νΨ πΨ πPost γ := by
  refine le_csSup (rbCredibleThresholdSet_bddAbove hπΨ_meas hπPost_meas hγ.1) ?_
  have huniv : {ψ : E | 0 ≤ relativeBeliefRatio πΨ πPost ψ} = Set.univ :=
    Set.eq_univ_of_forall fun ψ ↦ relativeBeliefRatio_nonneg (hπΨ ψ) (hπPost ψ)
  change γ ≤ (densityMeasure νΨ πPost).real {ψ | 0 ≤ relativeBeliefRatio πΨ πPost ψ}
  rw [huniv, probReal_univ]; exact hγ.2

/-- Posterior coverage guarantee: for $\gamma \in (0, 1]$, `rbCredibleRegion` has posterior
probability at least $\gamma$. -/
theorem le_measureReal_rbCredibleRegion {E : Type*} [MeasurableSpace E] {νΨ : Measure E}
    {πΨ πPost : E → ℝ} {γ : ℝ} [IsProbabilityMeasure (densityMeasure νΨ πPost)]
    (hπΨ_meas : Measurable πΨ) (hπPost_meas : Measurable πPost)
    (hπΨ : ∀ ψ, 0 ≤ πΨ ψ) (hπPost : ∀ ψ, 0 ≤ πPost ψ) (hγ : γ ∈ Set.Ioc 0 1) :
    γ ≤ (densityMeasure νΨ πPost).real (rbCredibleRegion νΨ πΨ πPost γ) :=
  le_measureReal_sSup_superlevel (hπPost_meas.div hπΨ_meas)
    (rbCredibleThresholdSet_nonempty hγ.2 hπΨ hπPost)
    (rbCredibleThresholdSet_bddAbove hπΨ_meas hπPost_meas hγ.1)

/-- `rbCredibleThreshold` is antitone in $\gamma \in (0, 1]$. -/
lemma rbCredibleThreshold_anti {E : Type*} [MeasurableSpace E] {νΨ : Measure E}
    {πΨ πPost : E → ℝ} [IsProbabilityMeasure (densityMeasure νΨ πPost)]
    (hπΨ_meas : Measurable πΨ) (hπPost_meas : Measurable πPost)
    (hπΨ : ∀ ψ, 0 ≤ πΨ ψ) (hπPost : ∀ ψ, 0 ≤ πPost ψ)
    {γ₁ γ₂ : ℝ} (hγ₁ : γ₁ ∈ Set.Ioc 0 1) (hγ₂ : γ₂ ∈ Set.Ioc 0 1) (hle : γ₁ ≤ γ₂) :
    rbCredibleThreshold νΨ πΨ πPost γ₂ ≤ rbCredibleThreshold νΨ πΨ πPost γ₁ :=
  csSup_le_csSup (rbCredibleThresholdSet_bddAbove hπΨ_meas hπPost_meas hγ₁.1)
    (rbCredibleThresholdSet_nonempty hγ₂.2 hπΨ hπPost) fun _ hc ↦ le_trans hle hc

/-- `rbCredibleRegion` is monotone in $\gamma \in (0, 1]$. -/
lemma rbCredibleRegion_mono {E : Type*} [MeasurableSpace E] {νΨ : Measure E}
    {πΨ πPost : E → ℝ} [IsProbabilityMeasure (densityMeasure νΨ πPost)]
    (hπΨ_meas : Measurable πΨ) (hπPost_meas : Measurable πPost)
    (hπΨ : ∀ ψ, 0 ≤ πΨ ψ) (hπPost : ∀ ψ, 0 ≤ πPost ψ)
    {γ₁ γ₂ : ℝ} (hγ₁ : γ₁ ∈ Set.Ioc 0 1) (hγ₂ : γ₂ ∈ Set.Ioc 0 1) (hle : γ₁ ≤ γ₂) :
    rbCredibleRegion νΨ πΨ πPost γ₁ ⊆ rbCredibleRegion νΨ πΨ πPost γ₂ :=
  fun _ hψ ↦ le_trans (rbCredibleThreshold_anti hπΨ_meas hπPost_meas hπΨ hπPost hγ₁ hγ₂ hle) hψ

/-- When $c_\gamma(x) > 1$, $C_{\Psi,\gamma}(x) \subseteq Pl_\Psi(x)$. -/
lemma rbCredibleRegion_subset_plausibleRegion {E : Type*} [MeasurableSpace E] {νΨ : Measure E}
    {πΨ πPost : E → ℝ} {γ : ℝ} (hc : 1 < rbCredibleThreshold νΨ πΨ πPost γ) :
    rbCredibleRegion νΨ πΨ πPost γ ⊆ plausibleRegion πΨ πPost :=
  fun _ hψ ↦ lt_of_lt_of_le hc hψ

/-- Relative belief evidence strength
$Str_\Psi(\psi_0 \mid x) = \Pi_\Psi(RB_\Psi(\psi \mid x) \le RB_\Psi(\psi_0 \mid x) \mid x)$. -/
noncomputable def rbStrength {E : Type*} [MeasurableSpace E] (νΨ : Measure E)
    (πΨ πPost : E → ℝ) (ψ₀ : E) : ℝ :=
  (densityMeasure νΨ πPost).real
    {ψ | relativeBeliefRatio πΨ πPost ψ ≤ relativeBeliefRatio πΨ πPost ψ₀}

/-- Definitional unfolding of `rbStrength`. -/
lemma rbStrength_def {E : Type*} [MeasurableSpace E] (νΨ : Measure E)
    (πΨ πPost : E → ℝ) (ψ₀ : E) : rbStrength νΨ πΨ πPost ψ₀ =
      (densityMeasure νΨ πPost).real
        {ψ | relativeBeliefRatio πΨ πPost ψ ≤ relativeBeliefRatio πΨ πPost ψ₀} := by rfl

/-- Under a posterior probability measure, `rbStrength` lies in $[0, 1]$. -/
lemma rbStrength_mem_Icc {E : Type*} [MeasurableSpace E] {νΨ : Measure E}
    {πΨ πPost : E → ℝ} [IsProbabilityMeasure (densityMeasure νΨ πPost)] (ψ₀ : E) :
    rbStrength νΨ πΨ πPost ψ₀ ∈ Set.Icc 0 1 :=
  ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩

/-! #### Strict-Quantile Relative Belief Credible Regions (Section 5 Opening Remarks) -/

/-- The $(1 - \gamma)$-th posterior quantile threshold
$c^*_\gamma(x) = \inf\{c : \Pi_\Psi(RB_\Psi(\psi \mid x) \le c \mid x) \ge 1 - \gamma\}$. -/
noncomputable def rbStrictThreshold {E : Type*} [MeasurableSpace E] (νΨ : Measure E)
    (πΨ πPost : E → ℝ) (γ : ℝ) : ℝ :=
  sInf {c : ℝ | 1 - γ ≤ (densityMeasure νΨ πPost).real {ψ | relativeBeliefRatio πΨ πPost ψ ≤ c}}

/-- Definitional unfolding of `rbStrictThreshold`. -/
lemma rbStrictThreshold_def {E : Type*} [MeasurableSpace E] (νΨ : Measure E)
    (πΨ πPost : E → ℝ) (γ : ℝ) : rbStrictThreshold νΨ πΨ πPost γ =
      sInf {c : ℝ | 1 - γ ≤
        (densityMeasure νΨ πPost).real {ψ | relativeBeliefRatio πΨ πPost ψ ≤ c}} := by rfl

/-- Strict-inequality relative belief $\gamma$-credible region
$C^*_{\Psi,\gamma}(x) = \{\psi : RB_\Psi(\psi \mid x) > c^*_\gamma(x)\}$. -/
noncomputable def rbStrictCredibleRegion {E : Type*} [MeasurableSpace E] (νΨ : Measure E)
    (πΨ πPost : E → ℝ) (γ : ℝ) : Set E :=
  {ψ | rbStrictThreshold νΨ πΨ πPost γ < relativeBeliefRatio πΨ πPost ψ}

/-- Definitional unfolding of `rbStrictCredibleRegion`. -/
lemma rbStrictCredibleRegion_def {E : Type*} [MeasurableSpace E] (νΨ : Measure E)
    (πΨ πPost : E → ℝ) (γ : ℝ) : rbStrictCredibleRegion νΨ πΨ πPost γ =
      {ψ | rbStrictThreshold νΨ πΨ πPost γ < relativeBeliefRatio πΨ πPost ψ} := by rfl

/-- Membership characterization for `rbStrictCredibleRegion`. -/
@[simp, grind =]
lemma mem_rbStrictCredibleRegion_iff {E : Type*} [MeasurableSpace E] {νΨ : Measure E}
    {πΨ πPost : E → ℝ} {γ : ℝ} {ψ : E} : ψ ∈ rbStrictCredibleRegion νΨ πΨ πPost γ ↔
      rbStrictThreshold νΨ πΨ πPost γ < relativeBeliefRatio πΨ πPost ψ := by rfl

/-- Right-continuity attainment of the posterior CDF at `rbStrictThreshold` for
$\gamma \in (0, 1)$. -/
lemma one_sub_le_measureReal_le_rbStrictThreshold {E : Type*} [MeasurableSpace E]
    (νΨ : Measure E) {πΨ πPost : E → ℝ} [IsProbabilityMeasure (densityMeasure νΨ πPost)]
    (hπΨ_meas : Measurable πΨ) (hπPost_meas : Measurable πPost)
    (hπΨ : ∀ ψ, 0 ≤ πΨ ψ) (hπPost : ∀ ψ, 0 ≤ πPost ψ) {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    1 - γ ≤ (densityMeasure νΨ πPost).real
      {ψ | relativeBeliefRatio πΨ πPost ψ ≤ rbStrictThreshold νΨ πΨ πPost γ} :=
  le_measureReal_sInf_sublevel (hπPost_meas.div hπΨ_meas)
    (sublevelSet_nonempty_of_lt_one (densityMeasure νΨ πPost) _ (sub_lt_self 1 hγ.1))
    (sublevelSet_bddBelow_zero (densityMeasure νΨ πPost)
      (fun ψ ↦ relativeBeliefRatio_nonneg (hπΨ ψ) (hπPost ψ)) (sub_pos.mpr hγ.2))

/-- Inclusion $Pl_\Psi(x) \subseteq C^*_{\Psi,\gamma}(x)$ for $\gamma = \Pi_\Psi(Pl_\Psi(x) \mid x)
< 1$. -/
theorem plausibleRegion_subset_rbStrictCredibleRegion {E : Type*} [MeasurableSpace E]
    {νΨ : Measure E} {πΨ πPost : E → ℝ} [IsProbabilityMeasure (densityMeasure νΨ πPost)]
    (hπΨ_meas : Measurable πΨ) (hπPost_meas : Measurable πPost)
    (hπΨ : ∀ ψ, 0 ≤ πΨ ψ) (hπPost : ∀ ψ, 0 ≤ πPost ψ)
    (hγ_lt : (densityMeasure νΨ πPost).real (plausibleRegion πΨ πPost) < 1) :
    plausibleRegion πΨ πPost ⊆
      rbStrictCredibleRegion νΨ πΨ πPost
        ((densityMeasure νΨ πPost).real (plausibleRegion πΨ πPost)) := by
  let μPost := densityMeasure νΨ πPost
  let γ := μPost.real (plausibleRegion πΨ πPost)
  have hpl_meas : MeasurableSet (plausibleRegion πΨ πPost) :=
    measurableSet_lt measurable_const (hπPost_meas.div hπΨ_meas)
  have hcompl_eq : (plausibleRegion πΨ πPost)ᶜ = {ψ | relativeBeliefRatio πΨ πPost ψ ≤ 1} := by
    ext ψ; simp [plausibleRegion]
  have h1_mem : 1 - γ ≤ μPost.real {ψ | relativeBeliefRatio πΨ πPost ψ ≤ 1} := by
    have hsum := measureReal_add_measureReal_compl (μ := μPost) hpl_meas
    rw [probReal_univ, hcompl_eq] at hsum; linarith
  have hbdd := sublevelSet_bddBelow_zero μPost
    (fun ψ ↦ relativeBeliefRatio_nonneg (hπΨ ψ) (hπPost ψ)) (sub_pos.mpr hγ_lt)
  exact fun _ hψ ↦ lt_of_le_of_lt (csInf_le hbdd h1_mem) hψ

/-- Posterior a.e. equality $Pl_\Psi(x) =^{\mathrm{a.e.}} C^*_{\Psi,\gamma}(x)$ for
$\gamma = \Pi_\Psi(Pl_\Psi(x) \mid x) < 1$ (covering all $\gamma \in [0, 1)$). -/
theorem plausibleRegion_ae_eq_rbStrictCredibleRegion {E : Type*} [MeasurableSpace E]
    {νΨ : Measure E} {πΨ πPost : E → ℝ} [IsProbabilityMeasure (densityMeasure νΨ πPost)]
    (hπΨ_meas : Measurable πΨ) (hπPost_meas : Measurable πPost)
    (hπΨ : ∀ ψ, 0 ≤ πΨ ψ) (hπPost : ∀ ψ, 0 ≤ πPost ψ)
    (hγ_lt : (densityMeasure νΨ πPost).real (plausibleRegion πΨ πPost) < 1) :
    plausibleRegion πΨ πPost =ᵐ[densityMeasure νΨ πPost]
      rbStrictCredibleRegion νΨ πΨ πPost
        ((densityMeasure νΨ πPost).real (plausibleRegion πΨ πPost)) := by
  let μPost := densityMeasure νΨ πPost
  let γ := μPost.real (plausibleRegion πΨ πPost)
  have hsub := plausibleRegion_subset_rbStrictCredibleRegion hπΨ_meas hπPost_meas hπΨ hπPost hγ_lt
  have hmeas_pl : MeasurableSet (plausibleRegion πΨ πPost) :=
    measurableSet_lt measurable_const (hπPost_meas.div hπΨ_meas)
  have hcompl_pl : (plausibleRegion πΨ πPost)ᶜ = {ψ | relativeBeliefRatio πΨ πPost ψ ≤ 1} := by
    ext ψ; simp [plausibleRegion]
  have h1_mem : 1 - γ ≤ μPost.real {ψ | relativeBeliefRatio πΨ πPost ψ ≤ 1} := by
    have hsum := measureReal_add_measureReal_compl (μ := μPost) hmeas_pl
    rw [probReal_univ, hcompl_pl] at hsum; linarith
  have hbdd := sublevelSet_bddBelow_zero μPost
    (fun ψ ↦ relativeBeliefRatio_nonneg (hπΨ ψ) (hπPost ψ)) (sub_pos.mpr hγ_lt)
  have hcdf : 1 - γ ≤ μPost.real
      {ψ | relativeBeliefRatio πΨ πPost ψ ≤ rbStrictThreshold νΨ πΨ πPost γ} :=
    le_measureReal_sInf_sublevel (hπPost_meas.div hπΨ_meas) ⟨1, h1_mem⟩ hbdd
  have hmeas_strict : MeasurableSet (rbStrictCredibleRegion νΨ πΨ πPost γ) :=
    measurableSet_lt measurable_const (hπPost_meas.div hπΨ_meas)
  have hcompl_strict : (rbStrictCredibleRegion νΨ πΨ πPost γ)ᶜ =
      {ψ | relativeBeliefRatio πΨ πPost ψ ≤ rbStrictThreshold νΨ πΨ πPost γ} := by
    ext ψ; simp [rbStrictCredibleRegion]
  have hle_γ : μPost.real (rbStrictCredibleRegion νΨ πΨ πPost γ) ≤ γ := by
    have hsum := measureReal_add_measureReal_compl (μ := μPost) hmeas_strict
    rw [probReal_univ, hcompl_strict] at hsum; linarith
  have heq_real : μPost.real (rbStrictCredibleRegion νΨ πΨ πPost γ) =
      μPost.real (plausibleRegion πΨ πPost) := le_antisymm hle_γ (measureReal_mono hsub)
  have hadd := measureReal_inter_add_sdiff (μ := μPost) hmeas_pl
    (s := rbStrictCredibleRegion νΨ πΨ πPost γ)
  rw [Set.inter_eq_self_of_subset_right hsub, heq_real] at hadd
  have hdiff_zero : μPost (rbStrictCredibleRegion νΨ πΨ πPost γ \ plausibleRegion πΨ πPost) = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top μPost _)).mp (by linarith)
  have hdiff_empty :
      μPost (plausibleRegion πΨ πPost \ rbStrictCredibleRegion νΨ πΨ πPost γ) = 0 := by
    rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
  exact ae_eq_set.mpr ⟨hdiff_empty, hdiff_zero⟩

/-- Exact set identity $Pl_\Psi(x) = C^*_{\Psi,\gamma}(x)$ at $\gamma = \Pi_\Psi(Pl_\Psi(x) \mid x)$
when the posterior CDF of $RB_\Psi$ strictly increases up to $1$. -/
theorem plausibleRegion_eq_rbStrictCredibleRegion_of_strict {E : Type*} [MeasurableSpace E]
    {νΨ : Measure E} {πΨ πPost : E → ℝ} [IsProbabilityMeasure (densityMeasure νΨ πPost)]
    (hπΨ_meas : Measurable πΨ) (hπPost_meas : Measurable πPost)
    (hπΨ : ∀ ψ, 0 ≤ πΨ ψ) (hπPost : ∀ ψ, 0 ≤ πPost ψ)
    (hγ_lt : (densityMeasure νΨ πPost).real (plausibleRegion πΨ πPost) < 1)
    (hstrict : ∀ c < 1,
      (densityMeasure νΨ πPost).real {ψ | relativeBeliefRatio πΨ πPost ψ ≤ c} <
        (densityMeasure νΨ πPost).real {ψ | relativeBeliefRatio πΨ πPost ψ ≤ 1}) :
    plausibleRegion πΨ πPost =
      rbStrictCredibleRegion νΨ πΨ πPost
        ((densityMeasure νΨ πPost).real (plausibleRegion πΨ πPost)) := by
  let μPost := densityMeasure νΨ πPost
  let γ := μPost.real (plausibleRegion πΨ πPost)
  have hmeas_pl : MeasurableSet (plausibleRegion πΨ πPost) :=
    measurableSet_lt measurable_const (hπPost_meas.div hπΨ_meas)
  have hcompl_eq : (plausibleRegion πΨ πPost)ᶜ = {ψ | relativeBeliefRatio πΨ πPost ψ ≤ 1} := by
    ext ψ; simp [plausibleRegion]
  have hsum := measureReal_add_measureReal_compl (μ := μPost) hmeas_pl
  rw [probReal_univ, hcompl_eq] at hsum
  have h1_mem :
      (1 : ℝ) ∈ {c : ℝ | 1 - γ ≤ μPost.real {ψ | relativeBeliefRatio πΨ πPost ψ ≤ c}} := by
    change 1 - γ ≤ μPost.real {ψ | relativeBeliefRatio πΨ πPost ψ ≤ 1}
    linarith [show γ = μPost.real (plausibleRegion πΨ πPost) from rfl]
  have hbdd := sublevelSet_bddBelow_zero μPost
    (fun ψ ↦ relativeBeliefRatio_nonneg (hπΨ ψ) (hπPost ψ)) (sub_pos.mpr hγ_lt)
  have hthresh_eq : rbStrictThreshold νΨ πΨ πPost γ = 1 := by
    refine le_antisymm (csInf_le hbdd h1_mem) (le_csInf ⟨1, h1_mem⟩ fun c hc ↦ ?_)
    by_contra! hc_lt
    have hlt := hstrict c hc_lt
    have hc' : 1 - γ ≤ μPost.real {ψ | relativeBeliefRatio πΨ πPost ψ ≤ c} := hc
    linarith [show γ = μPost.real (plausibleRegion πΨ πPost) from rfl]
  ext ψ; rw [mem_plausibleRegion_iff, mem_rbStrictCredibleRegion_iff]
  change 1 < relativeBeliefRatio πΨ πPost ψ ↔
    rbStrictThreshold νΨ πΨ πPost γ < relativeBeliefRatio πΨ πPost ψ
  rw [hthresh_eq]

/-- Evidence-strength identity $Str_\Psi(\psi_0 \mid x) = 1 - \Pi_\Psi(C^*_{\Psi,\gamma}(x) \mid x)$
at $\gamma = 1 - Str_\Psi(\psi_0 \mid x)$ when $Str_\Psi(\psi_0 \mid x) \in (0, 1]$ (including
$\psi_0 = \psi_{RB}(x)$ where $Str_\Psi = 1$). -/
theorem rbStrength_eq_one_sub_measureReal_rbStrictCredibleRegion {E : Type*} [MeasurableSpace E]
    {νΨ : Measure E} {πΨ πPost : E → ℝ} [IsProbabilityMeasure (densityMeasure νΨ πPost)]
    (hπΨ_meas : Measurable πΨ) (hπPost_meas : Measurable πPost)
    (hπΨ : ∀ ψ, 0 ≤ πΨ ψ) (hπPost : ∀ ψ, 0 ≤ πPost ψ) {ψ₀ : E}
    (hstr : rbStrength νΨ πΨ πPost ψ₀ ∈ Set.Ioc 0 1) :
    rbStrength νΨ πΨ πPost ψ₀ =
      1 - (densityMeasure νΨ πPost).real
        (rbStrictCredibleRegion νΨ πΨ πPost (1 - rbStrength νΨ πΨ πPost ψ₀)) := by
  let μPost := densityMeasure νΨ πPost
  let s := rbStrength νΨ πΨ πPost ψ₀
  let γ := 1 - s
  have h1γ : 1 - γ = s := sub_sub_cancel 1 s
  have h1γ_pos : 0 < 1 - γ := by rw [h1γ]; exact hstr.1
  have hbdd := sublevelSet_bddBelow_zero μPost
    (fun ψ ↦ relativeBeliefRatio_nonneg (hπΨ ψ) (hπPost ψ)) h1γ_pos
  have hc0_mem : 1 - γ ≤ μPost.real {ψ | relativeBeliefRatio πΨ πPost ψ ≤
      relativeBeliefRatio πΨ πPost ψ₀} := by rw [h1γ]; exact le_rfl
  have hcdf : s ≤ μPost.real
      {ψ | relativeBeliefRatio πΨ πPost ψ ≤ rbStrictThreshold νΨ πΨ πPost γ} := by
    rw [← h1γ]
    exact le_measureReal_sInf_sublevel (hπPost_meas.div hπΨ_meas)
      ⟨relativeBeliefRatio πΨ πPost ψ₀, hc0_mem⟩ hbdd
  have hthresh_le : rbStrictThreshold νΨ πΨ πPost γ ≤ relativeBeliefRatio πΨ πPost ψ₀ :=
    csInf_le hbdd hc0_mem
  have hcdf_eq : μPost.real
      {ψ | relativeBeliefRatio πΨ πPost ψ ≤ rbStrictThreshold νΨ πΨ πPost γ} = s :=
    le_antisymm (measureReal_mono fun _ hψ ↦ le_trans hψ hthresh_le) hcdf
  have hmeas_strict : MeasurableSet (rbStrictCredibleRegion νΨ πΨ πPost γ) :=
    measurableSet_lt measurable_const (hπPost_meas.div hπΨ_meas)
  have hcompl_strict : (rbStrictCredibleRegion νΨ πΨ πPost γ)ᶜ =
      {ψ | relativeBeliefRatio πΨ πPost ψ ≤ rbStrictThreshold νΨ πΨ πPost γ} := by
    ext ψ; simp [rbStrictCredibleRegion]
  have hsum := measureReal_add_measureReal_compl (μ := μPost) hmeas_strict
  rw [probReal_univ, hcompl_strict, hcdf_eq] at hsum; linarith

/-! #### Reparameterization Invariance of Relative Belief Inferences -/

section ReparameterizationInvariance

variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]

/-- Jacobian-transformed density $\pi_\Upsilon(\tau) = \pi(\Upsilon^{-1}(\tau))\,J(\tau)$ under a
measurable equivalence $\Upsilon : E \simeq^m F$ and positive Jacobian factor
$J : F \to \mathbb{R}$. -/
def reparamDensity (Υ : E ≃ᵐ F) (J : F → ℝ) (π : E → ℝ) (τ : F) : ℝ := π (Υ.symm τ) * J τ

/-- Definitional unfolding of `reparamDensity`. -/
lemma reparamDensity_def (Υ : E ≃ᵐ F) (J : F → ℝ) (π : E → ℝ) :
    reparamDensity Υ J π = fun τ ↦ π (Υ.symm τ) * J τ := by rfl

/-- Evaluation of `reparamDensity` at $\tau$. -/
@[simp, grind =]
lemma reparamDensity_apply (Υ : E ≃ᵐ F) (J : F → ℝ) (π : E → ℝ) (τ : F) :
    reparamDensity Υ J π τ = π (Υ.symm τ) * J τ := by rfl

/-- Pushforward of `densityMeasure νΨ π` along $\Upsilon : E \simeq^m F$ equals `densityMeasure` on
$F$ with `reparamDensity Υ 1 π` with respect to $\nu_\Psi.\mathrm{map}\,\Upsilon$. -/
theorem map_densityMeasure_equiv (νΨ : Measure E) (Υ : E ≃ᵐ F) (π : E → ℝ) :
    (densityMeasure νΨ π).map Υ = densityMeasure (νΨ.map Υ) (reparamDensity Υ (fun _ ↦ 1) π) := by
  ext B hB
  rw [Measure.map_apply Υ.measurable hB, densityMeasure_apply _ _ hB,
    densityMeasure_apply _ _ (Υ.measurable hB), MeasurableEquiv.restrict_map Υ νΨ B,
    MeasureTheory.lintegral_map_equiv _ Υ]
  simp [reparamDensity]

/-- Exact invariance of `relativeBeliefRatio` under any measurable equivalence $\Upsilon$ and
positive Jacobian $J > 0$. -/
theorem relativeBeliefRatio_reparamDensity (Υ : E ≃ᵐ F) {J : F → ℝ} (πΨ πPost : E → ℝ)
    {τ : F} (hJ : 0 < J τ) :
    relativeBeliefRatio (reparamDensity Υ J πΨ) (reparamDensity Υ J πPost) τ =
      relativeBeliefRatio πΨ πPost (Υ.symm τ) := by
  simp only [relativeBeliefRatio_apply, reparamDensity_apply]
  exact mul_div_mul_right _ _ hJ.ne'

/-- Evaluation of the reparameterized relative belief ratio at $\Upsilon(\psi)$. -/
theorem relativeBeliefRatio_reparamDensity_apply (Υ : E ≃ᵐ F) {J : F → ℝ} (πΨ πPost : E → ℝ)
    (hJ : ∀ τ, 0 < J τ) (ψ : E) :
    relativeBeliefRatio (reparamDensity Υ J πΨ) (reparamDensity Υ J πPost) (Υ ψ) =
      relativeBeliefRatio πΨ πPost ψ := by
  rw [relativeBeliefRatio_reparamDensity Υ πΨ πPost (hJ (Υ ψ)), Υ.symm_apply_apply]

/-- Reparameterization invariance of `IsRelativeBeliefEstimate`. -/
theorem isRelativeBeliefEstimate_reparamDensity_iff (Υ : E ≃ᵐ F) {J : F → ℝ} (πΨ πPost : E → ℝ)
    (hJ : ∀ τ, 0 < J τ) (ψRB : E) :
    IsRelativeBeliefEstimate (reparamDensity Υ J πΨ) (reparamDensity Υ J πPost) (Υ ψRB) ↔
      IsRelativeBeliefEstimate πΨ πPost ψRB := by
  constructor
  · intro h ψ
    have hψ := h (Υ ψ)
    rwa [relativeBeliefRatio_reparamDensity_apply Υ πΨ πPost hJ,
      relativeBeliefRatio_reparamDensity_apply Υ πΨ πPost hJ] at hψ
  · intro h τ
    rw [relativeBeliefRatio_reparamDensity Υ πΨ πPost (hJ τ),
      relativeBeliefRatio_reparamDensity_apply Υ πΨ πPost hJ]
    exact h (Υ.symm τ)

/-- Reparameterization invariance of `IsUniqueRelativeBeliefEstimate`. -/
theorem isUniqueRelativeBeliefEstimate_reparamDensity_iff (Υ : E ≃ᵐ F) {J : F → ℝ}
    (πΨ πPost : E → ℝ) (hJ : ∀ τ, 0 < J τ) (ψRB : E) :
    IsUniqueRelativeBeliefEstimate (reparamDensity Υ J πΨ) (reparamDensity Υ J πPost) (Υ ψRB) ↔
      IsUniqueRelativeBeliefEstimate πΨ πPost ψRB := by
  rw [isUniqueRelativeBeliefEstimate_iff, isUniqueRelativeBeliefEstimate_iff,
    isRelativeBeliefEstimate_reparamDensity_iff Υ πΨ πPost hJ]
  refine and_congr_right' ⟨fun h ψ hne ↦ ?_, fun h τ hne ↦ ?_⟩
  · have hψ := h (Υ ψ) (fun heq ↦ hne (Υ.injective heq))
    rwa [relativeBeliefRatio_reparamDensity_apply Υ πΨ πPost hJ,
      relativeBeliefRatio_reparamDensity_apply Υ πΨ πPost hJ] at hψ
  · have hne' : Υ.symm τ ≠ ψRB := fun heq ↦ hne (by rw [← heq, Υ.apply_symm_apply])
    rw [relativeBeliefRatio_reparamDensity Υ πΨ πPost (hJ τ),
      relativeBeliefRatio_reparamDensity_apply Υ πΨ πPost hJ]
    exact h (Υ.symm τ) hne'

/-- Equivariance of `plausibleRegion` under reparameterization. -/
theorem plausibleRegion_reparamDensity (Υ : E ≃ᵐ F) {J : F → ℝ} (πΨ πPost : E → ℝ)
    (hJ : ∀ τ, 0 < J τ) :
    plausibleRegion (reparamDensity Υ J πΨ) (reparamDensity Υ J πPost) =
      Υ '' plausibleRegion πΨ πPost := by
  ext τ
  constructor
  · intro hτ
    refine ⟨Υ.symm τ, ?_, Υ.apply_symm_apply τ⟩
    rwa [mem_plausibleRegion_iff, ← relativeBeliefRatio_reparamDensity Υ πΨ πPost (hJ τ)]
  · rintro ⟨ψ, hψ, rfl⟩
    rwa [mem_plausibleRegion_iff, relativeBeliefRatio_reparamDensity_apply Υ πΨ πPost hJ]

/-- Reparameterization invariance of `rbCredibleThreshold`. -/
theorem rbCredibleThreshold_reparamDensity {νΨ : Measure E} {νF : Measure F} (Υ : E ≃ᵐ F)
    {J : F → ℝ} (πΨ πPost : E → ℝ) (hJ : ∀ τ, 0 < J τ)
    (hmap : densityMeasure νF (reparamDensity Υ J πPost) = (densityMeasure νΨ πPost).map Υ)
    (γ : ℝ) : rbCredibleThreshold νF (reparamDensity Υ J πΨ) (reparamDensity Υ J πPost) γ =
      rbCredibleThreshold νΨ πΨ πPost γ := by
  simp only [rbCredibleThreshold_def, hmap]; congr 1; ext c
  have hpre : Υ ⁻¹' {τ : F | c ≤ relativeBeliefRatio (reparamDensity Υ J πΨ)
      (reparamDensity Υ J πPost) τ} = {ψ : E | c ≤ relativeBeliefRatio πΨ πPost ψ} := by
    ext ψ; simp only [mem_preimage, mem_ofPred_eq,
      relativeBeliefRatio_reparamDensity_apply Υ πΨ πPost hJ]
  simp only [mem_ofPred_eq, measureReal_def, MeasurableEquiv.map_apply, hpre]

/-- Equivariance of `rbCredibleRegion` under reparameterization. -/
theorem rbCredibleRegion_reparamDensity {νΨ : Measure E} {νF : Measure F} (Υ : E ≃ᵐ F)
    {J : F → ℝ} (πΨ πPost : E → ℝ) (hJ : ∀ τ, 0 < J τ)
    (hmap : densityMeasure νF (reparamDensity Υ J πPost) = (densityMeasure νΨ πPost).map Υ)
    (γ : ℝ) : rbCredibleRegion νF (reparamDensity Υ J πΨ) (reparamDensity Υ J πPost) γ =
      Υ '' rbCredibleRegion νΨ πΨ πPost γ := by
  ext τ
  rw [mem_rbCredibleRegion_iff, rbCredibleThreshold_reparamDensity Υ πΨ πPost hJ hmap γ,
    relativeBeliefRatio_reparamDensity Υ πΨ πPost (hJ τ)]
  exact ⟨fun hτ ↦ ⟨Υ.symm τ, hτ, Υ.apply_symm_apply τ⟩, fun ⟨ψ, hψ, h⟩ ↦ by simpa [← h] using hψ⟩

/-- Reparameterization invariance of `rbStrength`. -/
theorem rbStrength_reparamDensity {νΨ : Measure E} {νF : Measure F} (Υ : E ≃ᵐ F)
    {J : F → ℝ} (πΨ πPost : E → ℝ) (hJ : ∀ τ, 0 < J τ)
    (hmap : densityMeasure νF (reparamDensity Υ J πPost) = (densityMeasure νΨ πPost).map Υ)
    (ψ₀ : E) : rbStrength νF (reparamDensity Υ J πΨ) (reparamDensity Υ J πPost) (Υ ψ₀) =
      rbStrength νΨ πΨ πPost ψ₀ := by
  simp only [rbStrength_def, hmap, measureReal_def, MeasurableEquiv.map_apply]
  congr 2; ext ψ
  simp only [mem_preimage, mem_ofPred_eq, relativeBeliefRatio_reparamDensity_apply Υ πΨ πPost hJ]

end ReparameterizationInvariance

end RelativeBelief

end Papers.arxiv_2406_08732
