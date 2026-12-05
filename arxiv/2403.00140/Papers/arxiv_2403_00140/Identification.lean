module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polina Arsenteva, Mohamed Amine Benadjaoud,
   Hervé Cardot, "Bootstrap inference for linear regression between variables that are never
   jointly observed: application in in vivo experiments", arXiv:2403.00140 (v1),
   https://arxiv.org/abs/2403.00140. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
public import Papers.arxiv_2403_00140.EmpiricalDefs

import Mathlib.Probability.Independence.InfinitePi

/-!
# Population Identification and Weighted Moment Optimality for Grouped Linear Regression

This module proves the population moment and optimal-transport identification results, the
full-design-rank matrix characterizations, the Gaussian Bures–Wasserstein derivation of the
optimal-transport objective, the weighted least-squares moment optimality, the uniform-weights
specialization, and the existence of independent two-cohort stratified sampling spaces for
Polina Arsenteva, Mohamed Amine Benadjaoud, and Hervé Cardot, *"Bootstrap inference for linear
regression between variables that are never jointly observed: application in in vivo experiments"*,
`arXiv:2403.00140v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_00140.cond_map_eps_eq`,
  `Papers.arxiv_2403_00140.indepFun_eps_X_cond`,
  `Papers.arxiv_2403_00140.condMeanY_eq`,
  `Papers.arxiv_2403_00140.augDesignMatrix_mulVec_beta`,
  `Papers.arxiv_2403_00140.condVarY_eq`: conditional residual law, conditional independence of
  $\epsilon$ and $\mathbf{X}$ given $G = k$, conditional first-moment regression equation, and
  within-group conditional variance decomposition.
- `Papers.arxiv_2403_00140.hasFullDesignRank_iff_injective`,
  `Papers.arxiv_2403_00140.le_of_hasFullDesignRank`,
  `Papers.arxiv_2403_00140.posDef_gram_of_hasFullDesignRank`,
  `Papers.arxiv_2403_00140.posDef_weightedGram_of_hasFullDesignRank`,
  `Papers.arxiv_2403_00140.isUnit_det_weightedGram_of_hasFullDesignRank`: matrix rank and
  positive-definiteness characterizations of $\mathbf{H}_1$.
- `Papers.arxiv_2403_00140.mm_ident_beta`,
  `Papers.arxiv_2403_00140.mm_ident_beta_weighted`,
  `Papers.arxiv_2403_00140.mm_ident_sigmaSq`,
  `Papers.arxiv_2403_00140.covMatrix_eq_sum_groupProb_condCovX_add_between`: moment-based
  identification of $\boldsymbol{\beta}$ and $\sigma_\epsilon^2$, together with the exact
  total-covariance decomposition across groups.
- `Papers.arxiv_2403_00140.sum_wassersteinEDist_sq_eq_otLoss`,
  `Papers.arxiv_2403_00140.ot_ident_zero`,
  `Papers.arxiv_2403_00140.otLoss_nonneg`,
  `Papers.arxiv_2403_00140.otLoss_eq_zero_iff`,
  `Papers.arxiv_2403_00140.isMinOn_otLoss_iff`: univariate Gaussian $W_2^2$ link to `otLoss` and
  optimal-transport parameter identification over $\{\boldsymbol{\theta} \mid \sigma^2 \ge 0\}$.
- `Papers.arxiv_2403_00140.isMinOn_momentCriterion_iff`,
  `Papers.arxiv_2403_00140.momentMap_uniformGroupWeights`,
  `Papers.arxiv_2403_00140.exists_isTwoCohortSample`: unique global minimization of the weighted
  moment criterion, uniform-weights reduction, and construction of a two-cohort probability space.

## Source correspondence

Source: `Vivo_LR_11-24.tex` (`arXiv:2403.00140v1`).

- `\label{def:lmmG}` (`Vivo_LR_11-24.tex:125-138`): `condMeanY_eq`,
  `augDesignMatrix_mulVec_beta`, `hasFullDesignRank_iff_injective`, `le_of_hasFullDesignRank`,
  `posDef_gram_of_hasFullDesignRank`, `posDef_weightedGram_of_hasFullDesignRank`.
- `\label{lem:mm_ident}` (`Vivo_LR_11-24.tex:140-153`): `mm_ident_beta`,
  `mm_ident_beta_weighted`, `mm_ident_sigmaSq`, `covMatrix_eq_sum_groupProb_condCovX_add_between`.
- `\label{eq:wass_g}` and `\label{lem:ot_ident}` (`Vivo_LR_11-24.tex:156-183`): `condVarY_eq`,
  `wassersteinEDist_two_multivariateGaussian_fin_one_toReal_sq`,
  `sum_wassersteinEDist_sq_eq_otLoss`, `ot_ident_zero`, `otLoss_nonneg`, `otLoss_eq_zero_iff`,
  `isMinOn_otLoss_iff`.
- `\label{def:estmom_no_w}` and `\label{def:estmom}` (`Vivo_LR_11-24.tex:185-216`):
  `isMinOn_momentCriterion_iff`, `momentMap_uniformGroupWeights`, `exists_isTwoCohortSample`.

## Formalization Notes

In `\label{lem:mm_ident}` (`Vivo_LR_11-24.tex:147-153`), the noise-variance identity
$\sigma_\epsilon^2 = \sigma_Y^2 - \boldsymbol{\beta}_{-0}^\top \boldsymbol{\Gamma}_X
\boldsymbol{\beta}_{-0}$ holds for the unconditional covariance matrix
$\boldsymbol{\Gamma}_X = \mathrm{Cov}(\mathbf{X})$, which decomposes into within-group plus
between-group covariance in `covMatrix_eq_sum_groupProb_condCovX_add_between` rather than the
within-group sum alone; see `README.md#formalization-notes`. In `\label{lem:ot_ident}`,
minimization of $\varphi(\boldsymbol{\gamma}, \sigma^2)$ is stated over the variance domain
$\sigma^2 \ge 0$ (`{θ | 0 ≤ paramSigmaSq θ}`).
-/

public section

namespace Papers.arxiv_2403_00140

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix MatrixOrder InnerProductSpace ENNReal NNReal

section PopulationConditionalMoments

private lemma measurableSet_group {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} {G : Ω → Fin K}
    (hG : Measurable G) (k : Fin K) : MeasurableSet (G ⁻¹' {k}) :=
  hG (measurableSet_singleton k)

private lemma pairwiseDisjoint_group {Ω : Type*} {K : ℕ} (G : Ω → Fin K) :
    Set.Pairwise ((Finset.univ : Finset (Fin K)) : Set (Fin K))
      (fun k₁ k₂ ↦ Disjoint (G ⁻¹' ({k₁} : Set (Fin K))) (G ⁻¹' ({k₂} : Set (Fin K)))) := by
  intro k₁ _ k₂ _ hk
  exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hk (h₁.symm.trans h₂)

/-- Conditioning on group $G = k$ yields a probability measure under a grouped linear regression
model on a probability space. -/
theorem isProbabilityMeasure_cond_group {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (k : Fin K) :
    IsProbabilityMeasure (P[|G ⁻¹' {k}]) := by
  obtain ⟨_, _, _, _, _, _, _, hG_pos, _⟩ := isGroupedLinearModel_iff.mp h
  exact cond_isProbabilityMeasure (hG_pos k)

/-- Every group $k \in \mathrm{Fin}\,K$ has strictly positive probability $\pi_k > 0$. -/
theorem groupProb_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (k : Fin K) :
    0 < groupProb P G k := by
  obtain ⟨_, _, _, _, _, _, _, hG_pos, _⟩ := isGroupedLinearModel_iff.mp h
  rw [groupProb_apply, Measure.real]
  exact ENNReal.toReal_pos (hG_pos k) (measure_ne_top P _)

/-- The group probabilities $\pi_k = \mathbb{P}[G = k]$ sum to $1$ across
$k \in \mathrm{Fin}\,K$. -/
theorem sum_groupProb_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} {G : Ω → Fin K} (hG : Measurable G) :
    ∑ k : Fin K, groupProb P G k = 1 := by
  have hunion : (⋃ k ∈ (Finset.univ : Finset (Fin K)), G ⁻¹' ({k} : Set (Fin K))) = Set.univ := by
    ext ω
    simp
  simp only [groupProb_apply, Measure.real]
  rw [← ENNReal.toReal_sum fun k _ ↦ measure_ne_top P _,
    ← measure_biUnion_finset (pairwiseDisjoint_group G) fun k _ ↦ measurableSet_group hG k,
    hunion, measure_univ, ENNReal.toReal_one]

/-- Under a grouped linear regression model, the group probabilities form strictly positive
probability weights summing to $1$. -/
theorem isProbabilityWeights_groupProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) :
    IsProbabilityWeights (groupProb P G) := by
  obtain ⟨_, _, hG, _, _, _, _, _, _⟩ := isGroupedLinearModel_iff.mp h
  exact isProbabilityWeights_iff.mpr ⟨groupProb_pos h, sum_groupProb_eq_one hG⟩

private lemma measure_eps_inter_group_inter_X {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K} {ε : Ω → ℝ}
    {β : EuclideanSpace ℝ (Fin (d + 1))} (h : IsGroupedLinearModel P X Y G ε β) (k : Fin K)
    {A : Set ℝ} (hA : MeasurableSet A) {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : MeasurableSet B) :
    P (ε ⁻¹' A ∩ (G ⁻¹' {k} ∩ X ⁻¹' B)) = P (ε ⁻¹' A) * P (G ⁻¹' {k} ∩ X ⁻¹' B) := by
  obtain ⟨_, _, _, _, _, _, hind, _, _⟩ := isGroupedLinearModel_iff.mp h
  have hpre : G ⁻¹' ({k} : Set (Fin K)) ∩ X ⁻¹' B =
      (fun ω ↦ (X ω, G ω)) ⁻¹' (B ×ˢ ({k} : Set (Fin K))) := by
    ext ω
    simp [and_comm]
  rw [hpre]
  exact hind.measure_inter_preimage_eq_mul A (B ×ˢ {k}) hA (hB.prod (measurableSet_singleton k))

/-- Conditional on $G = k$, the residual $\epsilon$ has the same distribution as its unconditional
distribution under $P$. -/
theorem cond_map_eps_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (k : Fin K) :
    (P[|G ⁻¹' {k}]).map ε = P.map ε := by
  obtain ⟨_, _, hG, hε, _, _, _, hG_pos, _⟩ := isGroupedLinearModel_iff.mp h
  have hs : MeasurableSet (G ⁻¹' {k}) := measurableSet_group hG k
  ext A hA
  rw [Measure.map_apply hε hA, Measure.map_apply hε hA, cond_apply hs]
  have hinter : G ⁻¹' {k} ∩ ε ⁻¹' A = ε ⁻¹' A ∩ (G ⁻¹' {k} ∩ X ⁻¹' Set.univ) := by
    ext ω
    simp [and_comm]
  rw [hinter, measure_eps_inter_group_inter_X h k hA MeasurableSet.univ, Set.preimage_univ,
    Set.inter_univ, ← mul_assoc, mul_comm (P (G ⁻¹' {k}))⁻¹, mul_assoc,
    ENNReal.inv_mul_cancel (hG_pos k) (measure_ne_top P _), mul_one]

/-- Conditional on $G = k$, the residual $\epsilon$ and covariate vector $\mathbf{X}$ remain
independent. -/
theorem indepFun_eps_X_cond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (k : Fin K) :
    IndepFun ε X (P[|G ⁻¹' {k}]) := by
  obtain ⟨_, _, hG, hε, _, _, _, _, _⟩ := isGroupedLinearModel_iff.mp h
  have hs : MeasurableSet (G ⁻¹' {k}) := measurableSet_group hG k
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  have hε_eq : (P[|G ⁻¹' {k}]) (ε ⁻¹' A) = P (ε ⁻¹' A) := by
    rw [← Measure.map_apply hε hA, cond_map_eps_eq h k, Measure.map_apply hε hA]
  rw [hε_eq, cond_apply hs, cond_apply hs]
  have hinter : G ⁻¹' {k} ∩ (ε ⁻¹' A ∩ X ⁻¹' B) = ε ⁻¹' A ∩ (G ⁻¹' {k} ∩ X ⁻¹' B) := by
    ext ω
    simp only [Set.mem_inter_iff]
    tauto
  rw [hinter, measure_eps_inter_group_inter_X h k hA hB]
  ring

private lemma memLp_cond_of_ne_zero {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {s : Set Ω} (hs : P s ≠ 0) {p : ℝ≥0∞} {Z : Ω → E} (hZ : MemLp Z p P) :
    MemLp Z p (P[|s]) :=
  (hZ.restrict s).smul_measure (ENNReal.inv_ne_top.mpr hs)

private lemma integrable_cond_of_ne_zero {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {s : Set Ω} (hs : P s ≠ 0) {Z : Ω → E} (hZ : Integrable Z P) :
    Integrable Z (P[|s]) :=
  (hZ.restrict).smul_measure (ENNReal.inv_ne_top.mpr hs)

/-- The residual $\epsilon$ is square-integrable under the conditional measure given $G = k$. -/
theorem memLp_eps_cond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (k : Fin K) :
    MemLp ε 2 (P[|G ⁻¹' {k}]) := by
  obtain ⟨_, _, _, _, hε_Lp, _, _, hG_pos, _⟩ := isGroupedLinearModel_iff.mp h
  exact memLp_cond_of_ne_zero (hG_pos k) hε_Lp

/-- Conditional on $G = k$, the residual $\epsilon$ has expectation zero:
$\mathbb{E}[\epsilon \mid G = k] = 0$. -/
theorem integral_eps_cond_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (k : Fin K) :
    ∫ ω, ε ω ∂(P[|G ⁻¹' {k}]) = 0 := by
  obtain ⟨_, _, _, hε, _, hε_mean, _, _, _⟩ := isGroupedLinearModel_iff.mp h
  have h₁ : (∫ ω, ε ω ∂(P[|G ⁻¹' {k}])) = ∫ z, z ∂((P[|G ⁻¹' {k}]).map ε) :=
    (integral_map hε.aemeasurable (f := fun z : ℝ ↦ z) aestronglyMeasurable_id).symm
  have h₂ : (∫ ω, ε ω ∂P) = ∫ z, z ∂(P.map ε) :=
    (integral_map hε.aemeasurable (f := fun z : ℝ ↦ z) aestronglyMeasurable_id).symm
  rw [h₁, cond_map_eps_eq h k, ← h₂, hε_mean]

/-- Conditional on $G = k$, the residual variance equals the unconditional noise variance
$\mathrm{Var}(\epsilon \mid G = k) = \mathrm{Var}(\epsilon)$. -/
theorem variance_eps_cond_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (k : Fin K) :
    Var[ε; P[|G ⁻¹' {k}]] = Var[ε; P] := by
  obtain ⟨_, _, _, hε, _, _, _, _, _⟩ := isGroupedLinearModel_iff.mp h
  rw [← variance_id_map hε.aemeasurable, cond_map_eps_eq h k, variance_id_map hε.aemeasurable]

/-- Square-integrability of $\mathbf{X}$ under $P$ passes to the conditional measure given
$G = k$. -/
theorem memLp_X_cond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P) (k : Fin K) :
    MemLp X 2 (P[|G ⁻¹' {k}]) := by
  obtain ⟨_, _, _, _, _, _, _, hG_pos, _⟩ := isGroupedLinearModel_iff.mp h
  exact memLp_cond_of_ne_zero (hG_pos k) hX

/-- Under a grouped linear regression model with square-integrable covariates $\mathbf{X}$, the
response $Y$ is square-integrable under $P$. -/
theorem memLp_Y {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P) :
    MemLp Y 2 P := by
  obtain ⟨_, _, _, _, hε_Lp, _, _, _, hY_model⟩ := isGroupedLinearModel_iff.mp h
  have hlin : MemLp (fun ω ↦ ⟪slopeVec β, X ω⟫_ℝ) 2 P :=
    (innerSL ℝ (slopeVec β)).comp_memLp' hX
  have hsum : MemLp (fun ω ↦ β 0 + ⟪slopeVec β, X ω⟫_ℝ + ε ω) 2 P :=
    ((memLp_const (β 0)).add hlin).add hε_Lp
  exact hsum.ae_eq (Filter.Eventually.of_forall fun ω ↦ (hY_model ω).symm)

/-- Under a grouped linear regression model with square-integrable covariates $\mathbf{X}$, the
response $Y$ is square-integrable conditional on $G = k$. -/
theorem memLp_Y_cond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P) (k : Fin K) :
    MemLp Y 2 (P[|G ⁻¹' {k}]) := by
  obtain ⟨_, _, _, _, _, _, _, hG_pos, _⟩ := isGroupedLinearModel_iff.mp h
  exact memLp_cond_of_ne_zero (hG_pos k) (memLp_Y h hX)

/-- Evaluating $\boldsymbol{\mu}_{1,X} \boldsymbol{\gamma}$ at group $k$ produces the affine
predictor $\gamma_0 + \langle \boldsymbol{\gamma}_{-0}, \boldsymbol{\mu}_X^k \rangle$. -/
@[simp]
lemma augDesignMatrix_mulVec_ofLp_apply {d K : ℕ} (μX : Fin K → EuclideanSpace ℝ (Fin d))
    (γ : EuclideanSpace ℝ (Fin (d + 1))) (k : Fin K) :
    (augDesignMatrix μX *ᵥ γ.ofLp) k = γ 0 + ⟪slopeVec γ, μX k⟫_ℝ := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, augDesignMatrix_apply_zero, one_mul,
    PiLp.inner_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [augDesignMatrix_apply_succ, RCLike.inner_apply, conj_trivial, slopeVec_apply, mul_comm]

/-- Within-group conditional expectation identity
$\mu_Y^k = \beta_0 + \langle \boldsymbol{\beta}_{-0}, \boldsymbol{\mu}_X^k \rangle$ for every group
$k \in \mathrm{Fin}\,K$. -/
theorem condMeanY_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : Integrable X P) (k : Fin K) :
    condMeanY P Y G k = β 0 + ⟪slopeVec β, condMeanX P X G k⟫_ℝ := by
  obtain ⟨_, _, _, _, _, _, _, hG_pos, hY_model⟩ := isGroupedLinearModel_iff.mp h
  let μk := P[|G ⁻¹' {k}]
  have hprob : IsProbabilityMeasure μk := isProbabilityMeasure_cond_group h k
  have hXk : Integrable X μk := integrable_cond_of_ne_zero (hG_pos k) hX
  have hεk : Integrable ε μk := (memLp_eps_cond h k).integrable one_le_two
  have hlink : Integrable (fun ω ↦ ⟪slopeVec β, X ω⟫_ℝ) μk :=
    (innerSL ℝ (slopeVec β)).integrable_comp hXk
  have haffk : Integrable (fun ω ↦ β 0 + ⟪slopeVec β, X ω⟫_ℝ) μk :=
    (integrable_const (β 0)).add hlink
  rw [condMeanY_apply, condMeanX_apply]
  have hY_eq : (∫ ω, Y ω ∂μk) = ∫ ω, ((β 0 + ⟪slopeVec β, X ω⟫_ℝ) + ε ω) ∂μk :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ hY_model ω)
  change (∫ ω, Y ω ∂μk) = β 0 + ⟪slopeVec β, ∫ ω, X ω ∂μk⟫_ℝ
  rw [hY_eq, integral_add haffk hεk, integral_add (integrable_const (β 0)) hlink,
    integral_eps_cond_eq_zero h k, add_zero, integral_const, probReal_univ, one_smul]
  congr 1
  exact (innerSL ℝ (slopeVec β)).integral_comp_comm hXk

/-- Matrix form $\boldsymbol{\mu}_{1,X} \boldsymbol{\beta} = \boldsymbol{\mu}_Y$ of the conditional
expectation equations across all $K$ groups. -/
theorem augDesignMatrix_mulVec_beta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : Integrable X P) :
    augDesignMatrix (condMeanX P X G) *ᵥ β.ofLp = condMeanY P Y G := by
  ext k
  rw [augDesignMatrix_mulVec_ofLp_apply, condMeanY_eq h hX k]

private lemma variance_linear_add_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y ε : Ω → ℝ}
    {β : EuclideanSpace ℝ (Fin (d + 1))} (hX_meas : Measurable X) (hX : MemLp X 2 μ)
    (hε : MemLp ε 2 μ) (hindep : IndepFun ε X μ)
    (hY : ∀ ω, Y ω = β 0 + ⟪slopeVec β, X ω⟫_ℝ + ε ω) :
    Var[Y; μ] = Var[ε; μ] + quadFormSymm (TauCeti.covMatrix (μ.map X)) (slopeVec β) := by
  let L : Ω → ℝ := fun ω ↦ ⟪slopeVec β, X ω⟫_ℝ
  have hL_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪slopeVec β, z⟫_ℝ) :=
    (innerSL ℝ (slopeVec β)).continuous.measurable
  have hL : MemLp L 2 μ := (innerSL ℝ (slopeVec β)).comp_memLp' hX
  have hY_eq : Y = fun ω ↦ β 0 + (L + ε) ω := by
    ext ω
    simpa [L, Pi.add_apply, add_assoc] using hY ω
  have hcov : cov[L, ε; μ] = 0 := by
    have hindL : IndepFun L ε μ := (hindep.comp measurable_id hL_meas).symm
    exact hindL.covariance_eq_zero hL hε
  have hmap_id : MemLp id 2 (μ.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX_meas.aemeasurable).mpr hX
  have hVarL : Var[L; μ] = quadFormSymm (TauCeti.covMatrix (μ.map X)) (slopeVec β) := by
    calc
      Var[L; μ] = Var[fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪slopeVec β, z⟫_ℝ; μ.map X] :=
        (variance_map hL_meas.aemeasurable hX_meas.aemeasurable).symm
      _ = covarianceBilin (μ.map X) (slopeVec β) (slopeVec β) :=
        (covarianceBilin_self hmap_id (slopeVec β)).symm
      _ = quadFormSymm (TauCeti.covMatrix (μ.map X)) (slopeVec β) := by
        rw [TauCeti.covarianceBilin_eq_covMatrix (μ.map X) hmap_id, quadFormSymm_apply]
  rw [hY_eq, variance_const_add (hL.add hε).aestronglyMeasurable (β 0), variance_add hL hε, hcov,
    hVarL]
  ring

/-- Within-group conditional variance decomposition
$\sigma_{Y,k}^2 = \sigma_\epsilon^2 + \boldsymbol{\beta}_{-0}^\top \boldsymbol{\Gamma}_X^k
\boldsymbol{\beta}_{-0}$ for every group $k \in \mathrm{Fin}\,K$. -/
theorem condVarY_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P) (k : Fin K) :
    condVarY P Y G k = Var[ε; P] + quadFormSymm (condCovX P X G k) (slopeVec β) := by
  obtain ⟨hX_meas, _, _, _, _, _, _, _, hY_model⟩ := isGroupedLinearModel_iff.mp h
  have hprob : IsProbabilityMeasure (P[|G ⁻¹' {k}]) := isProbabilityMeasure_cond_group h k
  rw [condVarY_apply, condCovX_apply,
    variance_linear_add_indep hX_meas (memLp_X_cond h hX k) (memLp_eps_cond h k)
      (indepFun_eps_X_cond h k) hY_model,
    variance_eps_cond_eq h k]

end PopulationConditionalMoments

section DesignRankAndMomentIdentification

/-- Full column rank $\mathbf{H}_1$ holds if and only if multiplication by the augmented group-mean
design matrix $\boldsymbol{\mu}_{1,X}$ is injective. -/
theorem hasFullDesignRank_iff_injective {d K : ℕ} {μX : Fin K → EuclideanSpace ℝ (Fin d)} :
    HasFullDesignRank μX ↔ Function.Injective (augDesignMatrix μX).mulVec := by
  have hdim : Module.finrank ℝ (LinearMap.range (augDesignMatrix μX).mulVecLin) +
      Module.finrank ℝ (LinearMap.ker (augDesignMatrix μX).mulVecLin) = d + 1 := by
    simpa [Module.finrank_fin_fun] using
      LinearMap.finrank_range_add_finrank_ker (augDesignMatrix μX).mulVecLin
  rw [hasFullDesignRank_iff, Matrix.rank]
  constructor
  · intro hrank
    have hker0 : Module.finrank ℝ (LinearMap.ker (augDesignMatrix μX).mulVecLin) = 0 := by omega
    have hbot : LinearMap.ker (augDesignMatrix μX).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hker0
    exact LinearMap.ker_eq_bot.mp hbot
  · intro hinj
    have hbot : LinearMap.ker (augDesignMatrix μX).mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hinj
    have hker0 : Module.finrank ℝ (LinearMap.ker (augDesignMatrix μX).mulVecLin) = 0 := by
      simp [hbot]
    omega

/-- Full column rank $\mathbf{H}_1$ implies that there are at least $K \ge d + 1$ groups. -/
theorem le_of_hasFullDesignRank {d K : ℕ} {μX : Fin K → EuclideanSpace ℝ (Fin d)}
    (hRank : HasFullDesignRank μX) :
    d + 1 ≤ K := by
  have hle : (augDesignMatrix μX)ᵀ.rank ≤ K := Matrix.rank_le_width (augDesignMatrix μX)ᵀ
  rw [Matrix.rank_transpose, hasFullDesignRank_iff.mp hRank] at hle
  exact hle

/-- Under $\mathbf{H}_1$, the unweighted Gram matrix
$\boldsymbol{\mu}_{1,X}^\top \boldsymbol{\mu}_{1,X}$ is positive definite. -/
theorem posDef_gram_of_hasFullDesignRank {d K : ℕ} {μX : Fin K → EuclideanSpace ℝ (Fin d)}
    (hRank : HasFullDesignRank μX) :
    ((augDesignMatrix μX)ᵀ * augDesignMatrix μX).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_self (augDesignMatrix μX)
      (hasFullDesignRank_iff_injective.mp hRank)

/-- Under $\mathbf{H}_1$, the unweighted Gram matrix
$\boldsymbol{\mu}_{1,X}^\top \boldsymbol{\mu}_{1,X}$ has invertible determinant. -/
theorem isUnit_det_gram_of_hasFullDesignRank {d K : ℕ} {μX : Fin K → EuclideanSpace ℝ (Fin d)}
    (hRank : HasFullDesignRank μX) :
    IsUnit ((augDesignMatrix μX)ᵀ * augDesignMatrix μX).det :=
  isUnit_iff_ne_zero.mpr (posDef_gram_of_hasFullDesignRank hRank).det_pos.ne'

private lemma posDef_diagonal_of_pos {K : ℕ} {w : Fin K → ℝ} (hw : ∀ k, 0 < w k) :
    (Matrix.diagonal w).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    exact Matrix.isSymm_diagonal w
  · obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hx
    simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
    · have hsq : 0 ≤ w k * (x k * x k) := mul_nonneg (hw k).le (mul_self_nonneg (x k))
      linarith
    · have hsq : 0 < x k₀ * x k₀ := mul_self_pos.mpr hk₀
      nlinarith [hw k₀]

/-- Under $\mathbf{H}_1$ and strictly positive group weights $w_k > 0$, the weighted Gram matrix
$\boldsymbol{\mu}_{1,X}^\top \mathbf{w} \boldsymbol{\mu}_{1,X}$ is positive definite. -/
theorem posDef_weightedGram_of_hasFullDesignRank {d K : ℕ} {w : Fin K → ℝ}
    {μX : Fin K → EuclideanSpace ℝ (Fin d)} (hw : ∀ k, 0 < w k) (hRank : HasFullDesignRank μX) :
    (weightedGram w μX).PosDef := by
  rw [weightedGram_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posDef_diagonal_of_pos hw).conjTranspose_mul_mul_same
      (hasFullDesignRank_iff_injective.mp hRank)

/-- Under $\mathbf{H}_1$ and strictly positive group weights $w_k > 0$, the weighted Gram matrix
$\boldsymbol{\mu}_{1,X}^\top \mathbf{w} \boldsymbol{\mu}_{1,X}$ has invertible determinant. -/
theorem isUnit_det_weightedGram_of_hasFullDesignRank {d K : ℕ} {w : Fin K → ℝ}
    {μX : Fin K → EuclideanSpace ℝ (Fin d)} (hw : ∀ k, 0 < w k) (hRank : HasFullDesignRank μX) :
    IsUnit (weightedGram w μX).det :=
  isUnit_iff_ne_zero.mpr (posDef_weightedGram_of_hasFullDesignRank hw hRank).det_pos.ne'

/-- Under the grouped linear regression model and $\mathbf{H}_1$, $\boldsymbol{\beta}$ is the
unique solution $\boldsymbol{\gamma} \in \mathbb{R}^{d+1}$ to the population first-moment system
$\boldsymbol{\mu}_{1,X} \boldsymbol{\gamma} = \boldsymbol{\mu}_Y$. -/
theorem augDesignMatrix_mulVec_eq_condMeanY_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : Integrable X P)
    (hRank : HasFullDesignRank (condMeanX P X G)) (γ : EuclideanSpace ℝ (Fin (d + 1))) :
    augDesignMatrix (condMeanX P X G) *ᵥ γ.ofLp = condMeanY P Y G ↔ γ = β := by
  constructor
  · intro hγ
    have heq : augDesignMatrix (condMeanX P X G) *ᵥ γ.ofLp =
        augDesignMatrix (condMeanX P X G) *ᵥ β.ofLp := by
      rw [hγ, augDesignMatrix_mulVec_beta h hX]
    have hofLp := (hasFullDesignRank_iff_injective.mp hRank) heq
    ext i
    exact congrFun hofLp i
  · rintro rfl
    exact augDesignMatrix_mulVec_beta h hX

/-- Unweighted moment identification of the regression parameter vector:
$\boldsymbol{\beta} = (\boldsymbol{\mu}_{1,X}^\top \boldsymbol{\mu}_{1,X})^{-1}
\boldsymbol{\mu}_{1,X}^\top \boldsymbol{\mu}_Y$. -/
theorem mm_ident_beta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : Integrable X P)
    (hRank : HasFullDesignRank (condMeanX P X G)) :
    β = unweightedMomentMap (condMeanX P X G) (condMeanY P Y G) := by
  let M := augDesignMatrix (condMeanX P X G)
  have hdet : IsUnit (Mᵀ * M).det := isUnit_det_gram_of_hasFullDesignRank hRank
  rw [unweightedMomentMap_def, ← augDesignMatrix_mulVec_beta h hX]
  change β = WithLp.toLp 2 ((Mᵀ * M)⁻¹ *ᵥ (Mᵀ *ᵥ (M *ᵥ β.ofLp)))
  rw [Matrix.mulVec_mulVec β.ofLp Mᵀ M, Matrix.mulVec_mulVec β.ofLp (Mᵀ * M)⁻¹ (Mᵀ * M),
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Weighted moment identification of the regression parameter vector for any strictly positive
group weights $w_k > 0$:
$\boldsymbol{\beta} = (\boldsymbol{\mu}_{1,X}^\top \mathbf{w} \boldsymbol{\mu}_{1,X})^{-1}
\boldsymbol{\mu}_{1,X}^\top \mathbf{w} \boldsymbol{\mu}_Y$. -/
theorem mm_ident_beta_weighted {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : Integrable X P)
    (hRank : HasFullDesignRank (condMeanX P X G)) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k) :
    β = momentMap w (condMeanX P X G) (condMeanY P Y G) := by
  let M := augDesignMatrix (condMeanX P X G)
  have hdet : IsUnit (weightedGram w (condMeanX P X G)).det :=
    isUnit_det_weightedGram_of_hasFullDesignRank hw hRank
  rw [momentMap_def, ← augDesignMatrix_mulVec_beta h hX]
  have hmul : Mᵀ *ᵥ (Matrix.diagonal w *ᵥ (M *ᵥ β.ofLp)) =
      weightedGram w (condMeanX P X G) *ᵥ β.ofLp := by
    rw [weightedGram_def]
    change Mᵀ *ᵥ (Matrix.diagonal w *ᵥ (M *ᵥ β.ofLp)) = (Mᵀ * Matrix.diagonal w * M) *ᵥ β.ofLp
    rw [Matrix.mulVec_mulVec β.ofLp (Matrix.diagonal w) M,
      Matrix.mulVec_mulVec β.ofLp Mᵀ (Matrix.diagonal w * M), Matrix.mul_assoc]
  change β = WithLp.toLp 2
    ((weightedGram w (condMeanX P X G))⁻¹ *ᵥ (Mᵀ *ᵥ (Matrix.diagonal w *ᵥ (M *ᵥ β.ofLp))))
  rw [hmul, Matrix.mulVec_mulVec β.ofLp (weightedGram w (condMeanX P X G))⁻¹
      (weightedGram w (condMeanX P X G)),
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Moment identification of the noise variance using the unconditional covariate covariance matrix:
$\sigma_\epsilon^2 = \sigma_Y^2 - \boldsymbol{\beta}_{-0}^\top \boldsymbol{\Gamma}_X
\boldsymbol{\beta}_{-0}$ where $\boldsymbol{\Gamma}_X = \mathrm{Cov}(\mathbf{X})$. -/
theorem mm_ident_sigmaSq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P) :
    Var[ε; P] = sigmaSqFromMoments (Var[Y; P]) (TauCeti.covMatrix (P.map X)) β := by
  obtain ⟨hX_meas, _, _, _, hε_Lp, _, hind, _, hY_model⟩ := isGroupedLinearModel_iff.mp h
  have hindX : IndepFun ε X P := hind.comp measurable_id measurable_fst
  have hVarY := variance_linear_add_indep hX_meas hX hε_Lp hindX hY_model
  rw [sigmaSqFromMoments_apply]
  linarith

private lemma sum_groupProb_mul_integral_cond_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} {G : Ω → Fin K} (hG : Measurable G)
    (hG_pos : ∀ k : Fin K, P (G ⁻¹' {k}) ≠ 0) {f : Ω → ℝ} (hf : Integrable f P) :
    ∑ k : Fin K, groupProb P G k * (∫ ω, f ω ∂(P[|G ⁻¹' {k}])) = ∫ ω, f ω ∂P := by
  have hunion : (⋃ k ∈ (Finset.univ : Finset (Fin K)), G ⁻¹' ({k} : Set (Fin K))) = Set.univ := by
    ext ω
    simp
  have hterm : ∀ k : Fin K,
      groupProb P G k * (∫ ω, f ω ∂(P[|G ⁻¹' {k}])) = ∫ ω in G ⁻¹' {k}, f ω ∂P := by
    intro k
    have hk0 : P (G ⁻¹' {k}) ≠ 0 := hG_pos k
    have hktop : P (G ⁻¹' {k}) ≠ ∞ := measure_ne_top P _
    rw [groupProb_apply, Measure.real, ProbabilityTheory.cond, integral_smul_measure,
      ENNReal.toReal_inv, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (ENNReal.toReal_pos hk0 hktop).ne', one_mul]
  calc
    ∑ k : Fin K, groupProb P G k * (∫ ω, f ω ∂(P[|G ⁻¹' {k}])) =
        ∑ k ∈ (Finset.univ : Finset (Fin K)), ∫ ω in G ⁻¹' {k}, f ω ∂P :=
      Finset.sum_congr rfl fun k _ ↦ hterm k
    _ = ∫ ω in ⋃ k ∈ (Finset.univ : Finset (Fin K)), G ⁻¹' {k}, f ω ∂P := by
      symm
      exact integral_biUnion_finset Finset.univ (fun k _ ↦ measurableSet_group hG k)
        (pairwiseDisjoint_group G) fun k _ ↦ hf.integrableOn
    _ = ∫ ω, f ω ∂P := by
      rw [hunion, Measure.restrict_univ]

/-- Exact Law of Total Covariance decomposition across groups $k \in \mathrm{Fin}\,K$:
$\mathrm{Cov}(X_i, X_j) = \sum_{k=1}^K \pi_k \mathrm{Cov}(X_i, X_j \mid G = k) +
\sum_{k=1}^K \pi_k (\mu_{X_i}^k - \mathbb{E}[X_i])(\mu_{X_j}^k - \mathbb{E}[X_j])$. -/
theorem covMatrix_eq_sum_groupProb_condCovX_add_between {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    {G : Ω → Fin K} (hX_meas : Measurable X) (hG : Measurable G)
    (hG_pos : ∀ k : Fin K, P (G ⁻¹' {k}) ≠ 0) (hX : MemLp X 2 P) (i j : Fin d) :
    TauCeti.covMatrix (P.map X) i j =
      (∑ k : Fin K, groupProb P G k * condCovX P X G k i j) +
        ∑ k : Fin K, groupProb P G k *
          (condMeanX P X G k i - (∫ ω, X ω ∂P) i) *
          (condMeanX P X G k j - (∫ ω, X ω ∂P) j) := by
  let m := ∫ ω, X ω ∂P
  have hproj_i : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).continuous.measurable
  have hproj_j : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ z j) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j).continuous.measurable
  have hX_int : Integrable X P := hX.integrable one_le_two
  have hXi : MemLp (fun ω ↦ X ω i) 2 P := hX.eval_piLp i
  have hXj : MemLp (fun ω ↦ X ω j) 2 P := hX.eval_piLp j
  have hmi : m i = ∫ ω, X ω i ∂P := eval_integral_piLp hX_int.eval_piLp i
  have hmj : m j = ∫ ω, X ω j ∂P := eval_integral_piLp hX_int.eval_piLp j
  have hcovP : TauCeti.covMatrix (P.map X) i j = ∫ ω, (X ω i - m i) * (X ω j - m j) ∂P := by
    rw [TauCeti.covMatrix_apply,
      covariance_map hproj_i.aestronglyMeasurable hproj_j.aestronglyMeasurable hX_meas.aemeasurable]
    simp only [Function.comp_def, covariance, hmi, hmj]
  have hf_int : Integrable (fun ω ↦ (X ω i - m i) * (X ω j - m j)) P :=
    (hXi.sub (memLp_const (m i))).integrable_mul (hXj.sub (memLp_const (m j)))
  rw [hcovP, ← sum_groupProb_mul_integral_cond_eq hG hG_pos hf_int, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let μk := P[|G ⁻¹' {k}]
  have hprobk : IsProbabilityMeasure μk := cond_isProbabilityMeasure (hG_pos k)
  have hXk : MemLp X 2 μk := memLp_cond_of_ne_zero (hG_pos k) hX
  have hXk_int : Integrable X μk := hXk.integrable one_le_two
  have hXik : MemLp (fun ω ↦ X ω i) 2 μk := hXk.eval_piLp i
  have hXjk : MemLp (fun ω ↦ X ω j) 2 μk := hXk.eval_piLp j
  have hmik : condMeanX P X G k i = ∫ ω, X ω i ∂μk := by
    rw [condMeanX_apply]
    exact eval_integral_piLp hXk_int.eval_piLp i
  have hmjk : condMeanX P X G k j = ∫ ω, X ω j ∂μk := by
    rw [condMeanX_apply]
    exact eval_integral_piLp hXk_int.eval_piLp j
  have hcovk : condCovX P X G k i j =
      ∫ ω, (X ω i - condMeanX P X G k i) * (X ω j - condMeanX P X G k j) ∂μk := by
    rw [condCovX_apply, TauCeti.covMatrix_apply,
      covariance_map hproj_i.aestronglyMeasurable hproj_j.aestronglyMeasurable hX_meas.aemeasurable]
    simp only [Function.comp_def, covariance, hmik, hmjk]
    rfl
  let di := condMeanX P X G k i - m i
  let dj := condMeanX P X G k j - m j
  let ui : Ω → ℝ := fun ω ↦ X ω i - condMeanX P X G k i
  let uj : Ω → ℝ := fun ω ↦ X ω j - condMeanX P X G k j
  have hui : MemLp ui 2 μk := hXik.sub (memLp_const _)
  have huj : MemLp uj 2 μk := hXjk.sub (memLp_const _)
  have hui_int : Integrable ui μk := hui.integrable one_le_two
  have huj_int : Integrable uj μk := huj.integrable one_le_two
  have hui0 : ∫ ω, ui ω ∂μk = 0 := by
    dsimp only [ui]
    rw [integral_sub (hXik.integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul, hmik, sub_self]
  have huj0 : ∫ ω, uj ω ∂μk = 0 := by
    dsimp only [uj]
    rw [integral_sub (hXjk.integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul, hmjk, sub_self]
  have hprod_int : Integrable (fun ω ↦ ui ω * uj ω) μk := hui.integrable_mul huj
  have hlin1_int : Integrable (fun ω ↦ ui ω * dj) μk := hui_int.mul_const dj
  have hlin2_int : Integrable (fun ω ↦ di * uj ω) μk := huj_int.const_mul di
  have hlin_int : Integrable (fun ω ↦ ui ω * dj + di * uj ω) μk := hlin1_int.add hlin2_int
  have hmain_int : Integrable (fun ω ↦ ui ω * uj ω + (ui ω * dj + di * uj ω)) μk :=
    hprod_int.add hlin_int
  have hsplit : (fun ω ↦ (X ω i - m i) * (X ω j - m j)) =
      fun ω ↦ (ui ω * uj ω + (ui ω * dj + di * uj ω)) + di * dj := by
    ext ω
    simp only [ui, uj, di, dj]
    ring
  have hdecomp : ∫ ω, (X ω i - m i) * (X ω j - m j) ∂μk =
      condCovX P X G k i j + di * dj := by
    rw [hsplit, integral_add hmain_int (integrable_const (di * dj)),
      integral_add hprod_int hlin_int, integral_add hlin1_int hlin2_int,
      integral_mul_const, integral_const_mul, hui0, huj0, integral_const, probReal_univ, one_smul,
      hcovk]
    ring
  change groupProb P G k * (∫ ω, (X ω i - m i) * (X ω j - m j) ∂μk) =
    groupProb P G k * condCovX P X G k i j + groupProb P G k * di * dj
  rw [hdecomp]
  ring

end DesignRankAndMomentIdentification

section OptimalTransportIdentification

private lemma posSemidef_fin_one {a : ℝ} (ha : 0 ≤ a) :
    (Matrix.of fun _ _ : Fin 1 ↦ a).PosSemidef := by
  have hdiag : (Matrix.of fun _ _ : Fin 1 ↦ a) = Matrix.diagonal fun _ : Fin 1 ↦ a := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp
  rw [hdiag]
  exact Matrix.PosSemidef.diagonal fun _ ↦ ha

private lemma cfc_sqrt_fin_one {a : ℝ} (ha : 0 ≤ a) :
    CFC.sqrt (Matrix.of fun _ _ : Fin 1 ↦ a) = Matrix.of fun _ _ : Fin 1 ↦ √a := by
  refine CFC.sqrt_unique ?_
    (Matrix.nonneg_iff_posSemidef.mpr (posSemidef_fin_one (Real.sqrt_nonneg a)))
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [Matrix.mul_apply, Real.mul_self_sqrt ha]

/-- Exact squared quadratic Wasserstein distance between univariate Gaussians
$\mathcal{N}(\mu_1, v_1)$ and $\mathcal{N}(\mu_2, \sigma_2^2)$ on `EuclideanSpace ℝ (Fin 1)`. -/
theorem wassersteinEDist_two_multivariateGaussian_fin_one_toReal_sq (μ₁ μ₂ : ℝ) {v₁ σ₂ : ℝ}
    (hv₁ : 0 ≤ v₁) (hσ₂ : 0 ≤ σ₂) :
    (TauCeti.wassersteinEDist 2
        (multivariateGaussian (WithLp.toLp 2 fun _ : Fin 1 ↦ μ₁)
          (Matrix.of fun _ _ : Fin 1 ↦ v₁))
        (multivariateGaussian (WithLp.toLp 2 fun _ : Fin 1 ↦ μ₂)
          (Matrix.of fun _ _ : Fin 1 ↦ σ₂ ^ 2))).toReal ^ 2 =
      (μ₂ - μ₁) ^ 2 + (σ₂ - √v₁) ^ 2 := by
  let m₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ μ₁
  let m₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ μ₂
  let S₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ : Fin 1 ↦ v₁
  let S₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ : Fin 1 ↦ σ₂ ^ 2
  have hS₁ : S₁.PosSemidef := posSemidef_fin_one hv₁
  have hS₂ : S₂.PosSemidef := posSemidef_fin_one (sq_nonneg σ₂)
  have hnorm_m : ‖m₁ - m₂‖ ^ 2 = (μ₁ - μ₂) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [m₁, m₂]
  have hprod : CFC.sqrt S₁ * S₂ * CFC.sqrt S₁ =
      Matrix.of fun _ _ : Fin 1 ↦ (√v₁ * σ₂) ^ 2 := by
    rw [cfc_sqrt_fin_one hv₁]
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [S₂, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply]
    ring
  have hsqrt_prod : CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁) =
      Matrix.of fun _ _ : Fin 1 ↦ √v₁ * σ₂ := by
    rw [hprod, cfc_sqrt_fin_one (sq_nonneg (√v₁ * σ₂)),
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg v₁) hσ₂)]
  rw [wassersteinEDist_two_multivariateGaussian_toReal_sq_of_posSemidef hS₁ hS₂ m₁ m₂,
    TauCeti.gaussianWassersteinSq_def, hnorm_m, hsqrt_prod]
  simp only [S₁, S₂, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Matrix.of_apply]
  have hsq : (√v₁) ^ 2 = v₁ := Real.sq_sqrt hv₁
  nlinarith

/-- Group-weighted sum of squared univariate Gaussian quadratic Wasserstein distances equals the
optimal-transport loss functional `otLoss`. -/
theorem sum_wassersteinEDist_sq_eq_otLoss {d K : ℕ} (π : Fin K → ℝ)
    (μX : Fin K → EuclideanSpace ℝ (Fin d)) (μY σY : Fin K → ℝ)
    (ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ) (γ₀ : ℝ) (γSlope : EuclideanSpace ℝ (Fin d))
    (σSq : ℝ) (hv : ∀ k : Fin K, 0 ≤ quadFormSymm (ΓX k) γSlope + σSq)
    (hσY : ∀ k : Fin K, 0 ≤ σY k) :
    ∑ k : Fin K, π k *
      (TauCeti.wassersteinEDist 2
        (multivariateGaussian (WithLp.toLp 2 fun _ : Fin 1 ↦ γ₀ + ⟪γSlope, μX k⟫_ℝ)
          (Matrix.of fun _ _ : Fin 1 ↦ quadFormSymm (ΓX k) γSlope + σSq))
        (multivariateGaussian (WithLp.toLp 2 fun _ : Fin 1 ↦ μY k)
          (Matrix.of fun _ _ : Fin 1 ↦ (σY k) ^ 2))).toReal ^ 2 =
      otLoss π μX μY σY ΓX (joinParam (joinBeta γ₀ γSlope) σSq) := by
  rw [otLoss_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [wassersteinEDist_two_multivariateGaussian_fin_one_toReal_sq _ _ (hv k) (hσY k),
    paramBeta_joinParam, paramSigmaSq_joinParam, joinBeta_zero, slopeVec_joinBeta]
  ring

/-- The population optimal-transport loss functional $\varphi$ is nonnegative whenever all group
weights $\pi_k$ are nonnegative. -/
theorem otLoss_nonneg {d K : ℕ} {π : Fin K → ℝ} (hπ : ∀ k, 0 ≤ π k)
    (μX : Fin K → EuclideanSpace ℝ (Fin d)) (μY σY : Fin K → ℝ)
    (ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin (d + 2))) :
    0 ≤ otLoss π μX μY σY ΓX θ := by
  rw [otLoss_apply]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hπ k) (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- At the true parameter vector $\boldsymbol{\theta}_0 = (\boldsymbol{\beta}, \sigma_\epsilon^2)$,
the population optimal-transport loss vanishes identically: $\varphi(\boldsymbol{\beta},
\sigma_\epsilon^2) = 0$. -/
theorem ot_ident_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P) (π : Fin K → ℝ) :
    otLoss π (condMeanX P X G) (condMeanY P Y G) (condStdY P Y G) (condCovX P X G)
      (joinParam β (Var[ε; P])) = 0 := by
  rw [otLoss_apply, paramBeta_joinParam, paramSigmaSq_joinParam]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [condMeanY_eq h (hX.integrable one_le_two) k, condStdY_apply, condVarY_eq h hX k,
    add_comm (Var[ε; P])]
  ring

private lemma quadFormSymm_condCovX_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P) (k : Fin K)
    (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ quadFormSymm (condCovX P X G k) v := by
  obtain ⟨hX_meas, _, _, _, _, _, _, _, _⟩ := isGroupedLinearModel_iff.mp h
  have hprob : IsProbabilityMeasure (P[|G ⁻¹' {k}]) := isProbabilityMeasure_cond_group h k
  have hmap_id : MemLp id 2 ((P[|G ⁻¹' {k}]).map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX_meas.aemeasurable).mpr (memLp_X_cond h hX k)
  rw [condCovX_apply, quadFormSymm_apply,
    ← TauCeti.covarianceBilin_eq_covMatrix _ hmap_id v v]
  exact covarianceBilin_self_nonneg v

/-- Under the grouped linear regression model, $\mathbf{H}_1$, and strictly positive weights
$\pi_k > 0$, a parameter vector $\boldsymbol{\theta} = (\boldsymbol{\gamma}, \sigma^2)$ with
$\sigma^2 \ge 0$ achieves $\varphi(\boldsymbol{\gamma}, \sigma^2) = 0$ if and only if
$\boldsymbol{\theta} = (\boldsymbol{\beta}, \sigma_\epsilon^2)$. -/
theorem otLoss_eq_zero_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P)
    (hRank : HasFullDesignRank (condMeanX P X G)) {π : Fin K → ℝ} (hπ : ∀ k, 0 < π k)
    {θ : EuclideanSpace ℝ (Fin (d + 2))} (hθ : 0 ≤ paramSigmaSq θ) :
    otLoss π (condMeanX P X G) (condMeanY P Y G) (condStdY P Y G) (condCovX P X G) θ = 0 ↔
      θ = joinParam β (Var[ε; P]) := by
  constructor
  · intro hzero
    rw [otLoss_apply] at hzero
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hπ k).le (add_nonneg (sq_nonneg _) (sq_nonneg _))).mp hzero
    have hterm : ∀ k : Fin K,
        condMeanY P Y G k - (paramBeta θ) 0 - ⟪slopeVec (paramBeta θ), condMeanX P X G k⟫_ℝ = 0 ∧
          condStdY P Y G k -
            √(quadFormSymm (condCovX P X G k) (slopeVec (paramBeta θ)) + paramSigmaSq θ) = 0 := by
      intro k
      have hk0 := (mul_eq_zero.mp (hall k (Finset.mem_univ k))).resolve_left (hπ k).ne'
      have ha :
          (condMeanY P Y G k - (paramBeta θ) 0 -
            ⟪slopeVec (paramBeta θ), condMeanX P X G k⟫_ℝ) ^ 2 = 0 := by
        nlinarith [sq_nonneg (condMeanY P Y G k - (paramBeta θ) 0 -
            ⟪slopeVec (paramBeta θ), condMeanX P X G k⟫_ℝ),
          sq_nonneg (condStdY P Y G k -
            √(quadFormSymm (condCovX P X G k) (slopeVec (paramBeta θ)) + paramSigmaSq θ))]
      have hb :
          (condStdY P Y G k -
            √(quadFormSymm (condCovX P X G k) (slopeVec (paramBeta θ)) + paramSigmaSq θ)) ^ 2 =
            0 := by
        nlinarith
      exact ⟨sq_eq_zero_iff.mp ha, sq_eq_zero_iff.mp hb⟩
    have hmul : augDesignMatrix (condMeanX P X G) *ᵥ (paramBeta θ).ofLp = condMeanY P Y G := by
      ext k
      rw [augDesignMatrix_mulVec_ofLp_apply]
      linarith [(hterm k).1]
    have hbeta : paramBeta θ = β :=
      (augDesignMatrix_mulVec_eq_condMeanY_iff h (hX.integrable one_le_two) hRank (paramBeta θ)).mp
        hmul
    have hK_pos : 0 < K := by
      have hle := le_of_hasFullDesignRank hRank
      omega
    let k₀ : Fin K := ⟨0, hK_pos⟩
    have hstd := sub_eq_zero.mp (hterm k₀).2
    rw [hbeta, condStdY_apply, condVarY_eq h hX k₀] at hstd
    have hsq_eq := congrArg (fun z : ℝ ↦ z ^ 2) hstd
    have hq_nn : 0 ≤ quadFormSymm (condCovX P X G k₀) (slopeVec β) :=
      quadFormSymm_condCovX_nonneg h hX k₀ (slopeVec β)
    have hrad₁ : 0 ≤ Var[ε; P] + quadFormSymm (condCovX P X G k₀) (slopeVec β) :=
      add_nonneg (variance_nonneg _ _) hq_nn
    have hrad₂ : 0 ≤ quadFormSymm (condCovX P X G k₀) (slopeVec β) + paramSigmaSq θ :=
      add_nonneg hq_nn hθ
    rw [Real.sq_sqrt hrad₁, Real.sq_sqrt hrad₂] at hsq_eq
    have hsigma : paramSigmaSq θ = Var[ε; P] := by linarith
    rw [← joinParam_paramBeta_paramSigmaSq θ, hbeta, hsigma]
  · rintro rfl
    exact ot_ident_zero h hX π

/-- Under the grouped linear regression model, $\mathbf{H}_1$, and strictly positive weights
$\pi_k > 0$, $(\boldsymbol{\beta}, \sigma_\epsilon^2)$ is the unique global minimizer of the
optimal-transport loss $\varphi$ on the feasible variance domain
$\{\boldsymbol{\theta} \mid \sigma^2 \ge 0\}$. -/
theorem isMinOn_otLoss_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P)
    (hRank : HasFullDesignRank (condMeanX P X G)) {π : Fin K → ℝ} (hπ : ∀ k, 0 < π k)
    {θ : EuclideanSpace ℝ (Fin (d + 2))} (hθ : 0 ≤ paramSigmaSq θ) :
    IsMinOn (otLoss π (condMeanX P X G) (condMeanY P Y G) (condStdY P Y G) (condCovX P X G))
      {θ' | 0 ≤ paramSigmaSq θ'} θ ↔ θ = joinParam β (Var[ε; P]) := by
  rw [isMinOn_iff]
  constructor
  · intro hmin
    have hmem₀ : joinParam β (Var[ε; P]) ∈ {θ' : EuclideanSpace ℝ (Fin (d + 2)) |
        0 ≤ paramSigmaSq θ'} := by
      simp [variance_nonneg]
    have hle := hmin (joinParam β (Var[ε; P])) hmem₀
    rw [ot_ident_zero h hX π] at hle
    have hnn := otLoss_nonneg (fun k ↦ (hπ k).le) (condMeanX P X G) (condMeanY P Y G)
      (condStdY P Y G) (condCovX P X G) θ
    exact (otLoss_eq_zero_iff h hX hRank hπ hθ).mp (le_antisymm hle hnn)
  · rintro rfl θ' _
    rw [ot_ident_zero h hX π]
    exact otLoss_nonneg (fun k ↦ (hπ k).le) (condMeanX P X G) (condMeanY P Y G)
      (condStdY P Y G) (condCovX P X G) θ'

end OptimalTransportIdentification

section WeightedMomentMinimizerAndTwoCohortSampling

/-- Under $\mathbf{H}_1$ and strictly positive weights $w_k > 0$, the weighted moment mapping
`momentMap w μX μY` solves the weighted normal equations
$(\boldsymbol{\mu}_{1,X}^\top \mathbf{w} \boldsymbol{\mu}_{1,X}) \boldsymbol{\gamma} =
\boldsymbol{\mu}_{1,X}^\top \mathbf{w} \boldsymbol{\mu}_Y$. -/
theorem weightedGram_mulVec_momentMap {d K : ℕ} {w : Fin K → ℝ}
    {μX : Fin K → EuclideanSpace ℝ (Fin d)} (hw : ∀ k, 0 < w k) (hRank : HasFullDesignRank μX)
    (μY : Fin K → ℝ) :
    weightedGram w μX *ᵥ (momentMap w μX μY).ofLp =
      (augDesignMatrix μX)ᵀ *ᵥ (Matrix.diagonal w *ᵥ μY) := by
  have hdet : IsUnit (weightedGram w μX).det :=
    isUnit_det_weightedGram_of_hasFullDesignRank hw hRank
  rw [momentMap_def, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]

private lemma quadFormSymm_eq_dotProduct_mulVec {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    quadFormSymm A v = v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  rw [quadFormSymm_apply, PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, ← Matrix.toEuclideanCLM_apply,
    Matrix.toEuclideanCLM_apply_apply, mul_comm]
  rfl

/-- Exact quadratic decomposition of the weighted least-squares moment criterion around
`momentMap w μX μY`:
$\psi(\boldsymbol{\gamma}) = \psi(g(\boldsymbol{\mu}_X, \boldsymbol{\mu}_Y)) +
(\boldsymbol{\gamma} - g(\boldsymbol{\mu}_X, \boldsymbol{\mu}_Y))^\top
(\boldsymbol{\mu}_{1,X}^\top \mathbf{w} \boldsymbol{\mu}_{1,X})
(\boldsymbol{\gamma} - g(\boldsymbol{\mu}_X, \boldsymbol{\mu}_Y))$. -/
theorem momentCriterion_eq_add_quadForm {d K : ℕ} {w : Fin K → ℝ}
    {μX : Fin K → EuclideanSpace ℝ (Fin d)} (hw : ∀ k, 0 < w k) (hRank : HasFullDesignRank μX)
    (μY : Fin K → ℝ) (γ : EuclideanSpace ℝ (Fin (d + 1))) :
    momentCriterion w μX μY γ =
      momentCriterion w μX μY (momentMap w μX μY) +
        quadFormSymm (weightedGram w μX) (γ - momentMap w μX μY) := by
  let M := augDesignMatrix μX
  let W := Matrix.diagonal w
  let γHat := momentMap w μX μY
  let rHat : Fin K → ℝ := fun k ↦ μY k - (M *ᵥ γHat.ofLp) k
  let δ : Fin (d + 1) → ℝ := (γ - γHat).ofLp
  have hnorm := weightedGram_mulVec_momentMap hw hRank μY
  have horth : (M *ᵥ δ) ⬝ᵥ (W *ᵥ rHat) = 0 := by
    have hr : rHat = μY - M *ᵥ γHat.ofLp := rfl
    have hWr : Mᵀ *ᵥ (W *ᵥ rHat) = 0 := by
      rw [hr, Matrix.mulVec_sub, Matrix.mulVec_sub]
      have hGw : Mᵀ *ᵥ (W *ᵥ (M *ᵥ γHat.ofLp)) = weightedGram w μX *ᵥ γHat.ofLp := by
        rw [weightedGram_def]
        change Mᵀ *ᵥ (W *ᵥ (M *ᵥ γHat.ofLp)) = (Mᵀ * W * M) *ᵥ γHat.ofLp
        rw [Matrix.mulVec_mulVec γHat.ofLp W M, Matrix.mulVec_mulVec γHat.ofLp Mᵀ (W * M),
          Matrix.mul_assoc]
      rw [hGw, hnorm, sub_self]
    calc
      (M *ᵥ δ) ⬝ᵥ (W *ᵥ rHat) = δ ᵥ* Mᵀ ⬝ᵥ (W *ᵥ rHat) := by rw [Matrix.vecMul_transpose]
      _ = δ ⬝ᵥ (Mᵀ *ᵥ (W *ᵥ rHat)) := (Matrix.dotProduct_mulVec δ Mᵀ (W *ᵥ rHat)).symm
      _ = 0 := by rw [hWr, dotProduct_zero]
  have hquad : quadFormSymm (weightedGram w μX) (γ - γHat) =
      ∑ k : Fin K, w k * ((M *ᵥ δ) k) ^ 2 := by
    rw [quadFormSymm_eq_dotProduct_mulVec]
    have hGw : weightedGram w μX *ᵥ δ = Mᵀ *ᵥ (W *ᵥ (M *ᵥ δ)) := by
      rw [weightedGram_def]
      change (Mᵀ * W * M) *ᵥ δ = Mᵀ *ᵥ (W *ᵥ (M *ᵥ δ))
      rw [Matrix.mulVec_mulVec δ W M, Matrix.mulVec_mulVec δ Mᵀ (W * M), Matrix.mul_assoc]
    calc
      δ ⬝ᵥ (weightedGram w μX *ᵥ δ) = δ ⬝ᵥ (Mᵀ *ᵥ (W *ᵥ (M *ᵥ δ))) := by rw [hGw]
      _ = (M *ᵥ δ) ⬝ᵥ (W *ᵥ (M *ᵥ δ)) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = ∑ k : Fin K, w k * ((M *ᵥ δ) k) ^ 2 := by
        simp only [W, dotProduct, Matrix.mulVec_diagonal]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hcross : ∑ k : Fin K, w k * (rHat k * (M *ᵥ δ) k) = 0 := by
    have heq : (∑ k : Fin K, w k * (rHat k * (M *ᵥ δ) k)) = (M *ᵥ δ) ⬝ᵥ (W *ᵥ rHat) := by
      simp only [W, dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [heq, horth]
  rw [momentCriterion_apply, momentCriterion_apply, hquad]
  have hres : ∀ k : Fin K,
      μY k - (γ 0 + ⟪slopeVec γ, μX k⟫_ℝ) = rHat k - (M *ᵥ δ) k := by
    intro k
    have hγk : γ 0 + ⟪slopeVec γ, μX k⟫_ℝ = (M *ᵥ γ.ofLp) k :=
      (augDesignMatrix_mulVec_ofLp_apply μX γ k).symm
    have hδk : (M *ᵥ δ) k = (M *ᵥ γ.ofLp) k - (M *ᵥ γHat.ofLp) k := by
      have hsub : δ = γ.ofLp - γHat.ofLp := rfl
      rw [hsub, Matrix.mulVec_sub, Pi.sub_apply]
    rw [hγk]
    dsimp only [rHat]
    linarith
  have hresHat : ∀ k : Fin K,
      μY k - (γHat 0 + ⟪slopeVec γHat, μX k⟫_ℝ) = rHat k := by
    intro k
    rw [← augDesignMatrix_mulVec_ofLp_apply μX γHat k]
  calc
    ∑ k : Fin K, w k * (μY k - (γ 0 + ⟪slopeVec γ, μX k⟫_ℝ)) ^ 2 =
        ∑ k : Fin K, (w k * (rHat k) ^ 2 - 2 * (w k * (rHat k * (M *ᵥ δ) k)) +
          w k * ((M *ᵥ δ) k) ^ 2) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hres k]
      ring
    _ = (∑ k : Fin K, w k * (rHat k) ^ 2) - 2 * (∑ k : Fin K, w k * (rHat k * (M *ᵥ δ) k)) +
          ∑ k : Fin K, w k * ((M *ᵥ δ) k) ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = (∑ k : Fin K, w k * (μY k - (γHat 0 + ⟪slopeVec γHat, μX k⟫_ℝ)) ^ 2) +
          ∑ k : Fin K, w k * ((M *ᵥ δ) k) ^ 2 := by
      rw [hcross]
      have hHat_sum : (∑ k : Fin K, w k * (rHat k) ^ 2) =
          ∑ k : Fin K, w k * (μY k - (γHat 0 + ⟪slopeVec γHat, μX k⟫_ℝ)) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ by rw [hresHat k]
      linarith

/-- Under $\mathbf{H}_1$ and strictly positive weights $w_k > 0$, `momentMap w μX μY` minimizes
`momentCriterion w μX μY` over $\mathbb{R}^{d+1}$. -/
theorem momentCriterion_momentMap_le {d K : ℕ} {w : Fin K → ℝ}
    {μX : Fin K → EuclideanSpace ℝ (Fin d)} (hw : ∀ k, 0 < w k) (hRank : HasFullDesignRank μX)
    (μY : Fin K → ℝ) (γ : EuclideanSpace ℝ (Fin (d + 1))) :
    momentCriterion w μX μY (momentMap w μX μY) ≤ momentCriterion w μX μY γ := by
  rw [momentCriterion_eq_add_quadForm hw hRank μY γ, quadFormSymm_eq_dotProduct_mulVec]
  have hpd := (posDef_weightedGram_of_hasFullDesignRank hw hRank).posSemidef
  have hnn := hpd.dotProduct_mulVec_nonneg (γ - momentMap w μX μY).ofLp
  simp only [star_trivial] at hnn
  linarith

/-- Under $\mathbf{H}_1$ and strictly positive weights $w_k > 0$, `momentMap w μX μY` is the
unique global minimizer of `momentCriterion w μX μY` on $\mathbb{R}^{d+1}$. -/
theorem isMinOn_momentCriterion_iff {d K : ℕ} {w : Fin K → ℝ}
    {μX : Fin K → EuclideanSpace ℝ (Fin d)} (hw : ∀ k, 0 < w k) (hRank : HasFullDesignRank μX)
    (μY : Fin K → ℝ) (γ : EuclideanSpace ℝ (Fin (d + 1))) :
    IsMinOn (momentCriterion w μX μY) Set.univ γ ↔ γ = momentMap w μX μY := by
  rw [isMinOn_iff]
  constructor
  · intro hmin
    by_contra hne
    have hne_ofLp : (γ - momentMap w μX μY).ofLp ≠ 0 := by
      intro h0
      apply hne
      rw [← sub_eq_zero]
      ext i
      exact congrFun h0 i
    have hpos := (posDef_weightedGram_of_hasFullDesignRank hw hRank).dotProduct_mulVec_pos hne_ofLp
    simp only [star_trivial] at hpos
    have hle := hmin (momentMap w μX μY) (Set.mem_univ _)
    rw [momentCriterion_eq_add_quadForm hw hRank μY γ, quadFormSymm_eq_dotProduct_mulVec] at hle
    linarith
  · rintro rfl γ' _
    exact momentCriterion_momentMap_le hw hRank μY γ'

private lemma nonsing_inv_smul_real {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) {c : ℝ} (hc : c ≠ 0) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · have hcA : IsUnit (c • A).det := by
      rw [Matrix.det_smul, Fintype.card_fin]
      exact (IsUnit.pow m (isUnit_iff_ne_zero.mpr hc)).mul hA
    have hleft : (c⁻¹ • A⁻¹) * (c • A) = 1 := by
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, Matrix.nonsing_inv_mul _ hA, one_smul]
    calc
      (c • A)⁻¹ = ((c⁻¹ • A⁻¹) * (c • A)) * (c • A)⁻¹ := by rw [hleft, Matrix.one_mul]
      _ = (c⁻¹ • A⁻¹) * ((c • A) * (c • A)⁻¹) := by rw [Matrix.mul_assoc]
      _ = c⁻¹ • A⁻¹ := by rw [Matrix.mul_nonsing_inv _ hcA, Matrix.mul_one]
  · have hcA : ¬IsUnit (c • A).det := by
      rw [Matrix.det_smul, Fintype.card_fin]
      intro hunit
      apply hA
      have hdet0 : A.det ≠ 0 := right_ne_zero_of_mul (isUnit_iff_ne_zero.mp hunit)
      exact isUnit_iff_ne_zero.mpr hdet0
    rw [Matrix.nonsing_inv_apply_not_isUnit A hA,
      Matrix.nonsing_inv_apply_not_isUnit (c • A) hcA, smul_zero]

/-- For $K \ge 1$ groups, the weighted moment mapping with uniform weights $w_k = K^{-1}$ coincides
with the unweighted moment mapping. -/
theorem momentMap_uniformGroupWeights_of_pos {d K : ℕ} (hK : 1 ≤ K)
    (μX : Fin K → EuclideanSpace ℝ (Fin d)) (μY : Fin K → ℝ) :
    momentMap (uniformGroupWeights K) μX μY = unweightedMomentMap μX μY := by
  let c : ℝ := (K : ℝ)⁻¹
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc : c ≠ 0 := inv_ne_zero hK_ne
  have hdiag : Matrix.diagonal (uniformGroupWeights K) = c • (1 : Matrix (Fin K) (Fin K) ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [c, hij, Matrix.diagonal]
  have hGw : weightedGram (uniformGroupWeights K) μX =
      c • ((augDesignMatrix μX)ᵀ * augDesignMatrix μX) := by
    rw [weightedGram_def, hdiag, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hrhs : (augDesignMatrix μX)ᵀ *ᵥ (Matrix.diagonal (uniformGroupWeights K) *ᵥ μY) =
      c • ((augDesignMatrix μX)ᵀ *ᵥ μY) := by
    rw [hdiag, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul]
  rw [momentMap_def, unweightedMomentMap_def, hGw, hrhs, nonsing_inv_smul_real _ hc,
    Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Under $\mathbf{H}_1$, the weighted moment mapping with uniform weights $w_k = K^{-1}$ coincides
with the unweighted moment mapping. -/
theorem momentMap_uniformGroupWeights {d K : ℕ} {μX : Fin K → EuclideanSpace ℝ (Fin d)}
    (hRank : HasFullDesignRank μX) (μY : Fin K → ℝ) :
    momentMap (uniformGroupWeights K) μX μY = unweightedMomentMap μX μY := by
  have hle := le_of_hasFullDesignRank hRank
  exact momentMap_uniformGroupWeights_of_pos (by omega) μX μY

/-- Any population grouped linear regression model admits a concrete probability space carrying
independent two-cohort stratified sample sequences matching the conditional group distributions of
$\mathbf{X}$ and $Y$. -/
theorem exists_isTwoCohortSample {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d K : ℕ} (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ)
    (G : Ω → Fin K) (ε : Ω → ℝ) (β : EuclideanSpace ℝ (Fin (d + 1)))
    (h : IsGroupedLinearModel P X Y G ε β) :
    ∃ (Ωs : Type) (_ : MeasurableSpace Ωs) (Ps : Measure Ωs)
      (Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d))
      (Ys : Fin K → ℕ → Ωs → ℝ),
      IsProbabilityMeasure Ps ∧ IsTwoCohortSample P Ps X Y G Xs Ys := by
  obtain ⟨hX_meas, hY_meas, _, _, _, _, _, _, _⟩ := isGroupedLinearModel_iff.mp h
  have hprobCond : ∀ k : Fin K, IsProbabilityMeasure (P[|G ⁻¹' {k}]) :=
    fun k ↦ isProbabilityMeasure_cond_group h k
  let μX : Fin K → Measure (EuclideanSpace ℝ (Fin d)) := fun k ↦ (P[|G ⁻¹' {k}]).map X
  let μY : Fin K → Measure ℝ := fun k ↦ (P[|G ⁻¹' {k}]).map Y
  have hprobμX : ∀ k : Fin K, IsProbabilityMeasure (μX k) :=
    fun k ↦ (Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr (hprobCond k)
  have hprobμY : ∀ k : Fin K, IsProbabilityMeasure (μY k) :=
    fun k ↦ (Measure.isProbabilityMeasure_map_iff hY_meas.aemeasurable).mpr (hprobCond k)
  let PXk : Fin K → Measure (ℕ → EuclideanSpace ℝ (Fin d)) :=
    fun k ↦ Measure.infinitePi fun _ : ℕ ↦ μX k
  let PYk : Fin K → Measure (ℕ → ℝ) :=
    fun k ↦ Measure.infinitePi fun _ : ℕ ↦ μY k
  let PX : Measure (Fin K → ℕ → EuclideanSpace ℝ (Fin d)) := Measure.infinitePi PXk
  let PY : Measure (Fin K → ℕ → ℝ) := Measure.infinitePi PYk
  let Ps : Measure ((Fin K → ℕ → EuclideanSpace ℝ (Fin d)) × (Fin K → ℕ → ℝ)) := PX.prod PY
  let Xs : Fin K → ℕ → ((Fin K → ℕ → EuclideanSpace ℝ (Fin d)) × (Fin K → ℕ → ℝ)) →
      EuclideanSpace ℝ (Fin d) := fun k i ω ↦ ω.1 k i
  let Ys : Fin K → ℕ → ((Fin K → ℕ → EuclideanSpace ℝ (Fin d)) × (Fin K → ℕ → ℝ)) → ℝ :=
    fun k i ω ↦ ω.2 k i
  have hPs_prob : IsProbabilityMeasure Ps := inferInstance
  have hmap_fst : Ps.map Prod.fst = PX := Measure.fst_prod
  have hmap_snd : Ps.map Prod.snd = PY := Measure.snd_prod
  have hmap_Xk : ∀ k : Fin K, Ps.map (fun ω ↦ ω.1 k) = PXk k := by
    intro k
    calc
      Ps.map (fun ω ↦ ω.1 k) =
          (Ps.map Prod.fst).map (fun z : Fin K → ℕ → EuclideanSpace ℝ (Fin d) ↦ z k) :=
        (Measure.map_map (measurable_pi_apply k) measurable_fst).symm
      _ = PXk k := by rw [hmap_fst, Measure.infinitePi_map_eval]
  have hmap_Yk : ∀ k : Fin K, Ps.map (fun ω ↦ ω.2 k) = PYk k := by
    intro k
    calc
      Ps.map (fun ω ↦ ω.2 k) = (Ps.map Prod.snd).map (fun z : Fin K → ℕ → ℝ ↦ z k) :=
        (Measure.map_map (measurable_pi_apply k) measurable_snd).symm
      _ = PYk k := by rw [hmap_snd, Measure.infinitePi_map_eval]
  have hmap_Xki : ∀ (k : Fin K) (i : ℕ), Ps.map (Xs k i) = μX k := by
    intro k i
    calc
      Ps.map (Xs k i) =
          (Ps.map fun ω ↦ ω.1 k).map (fun s : ℕ → EuclideanSpace ℝ (Fin d) ↦ s i) :=
        (Measure.map_map (measurable_pi_apply i) ((measurable_pi_apply k).comp measurable_fst)).symm
      _ = μX k := by rw [hmap_Xk k, Measure.infinitePi_map_eval]
  have hmap_Yki : ∀ (k : Fin K) (i : ℕ), Ps.map (Ys k i) = μY k := by
    intro k i
    calc
      Ps.map (Ys k i) = (Ps.map fun ω ↦ ω.2 k).map (fun s : ℕ → ℝ ↦ s i) :=
        (Measure.map_map (measurable_pi_apply i) ((measurable_pi_apply k).comp measurable_snd)).symm
      _ = μY k := by rw [hmap_Yk k, Measure.infinitePi_map_eval]
  have hmeas_X : ∀ (k : Fin K) (i : ℕ), Measurable (Xs k i) :=
    fun k i ↦ (measurable_pi_apply i).comp ((measurable_pi_apply k).comp measurable_fst)
  have hmeas_Y : ∀ (k : Fin K) (i : ℕ), Measurable (Ys k i) :=
    fun k i ↦ (measurable_pi_apply i).comp ((measurable_pi_apply k).comp measurable_snd)
  refine ⟨(Fin K → ℕ → EuclideanSpace ℝ (Fin d)) × (Fin K → ℕ → ℝ),
    inferInstance, Ps, Xs, Ys, hPs_prob, ?_⟩
  rw [isTwoCohortSample_def]
  refine ⟨hmeas_X, hmeas_Y, indepFun_prod measurable_id measurable_id, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)]
    change Ps.map Prod.fst = Measure.infinitePi fun k ↦ Ps.map (fun ω ↦ ω.1 k)
    rw [hmap_fst]
    simp_rw [hmap_Xk]
    rfl
  · rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)]
    change Ps.map Prod.snd = Measure.infinitePi fun k ↦ Ps.map (fun ω ↦ ω.2 k)
    rw [hmap_snd]
    simp_rw [hmap_Yk]
    rfl
  · intro k
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)]
    change Ps.map (fun ω ↦ ω.1 k) = Measure.infinitePi fun i ↦ Ps.map (Xs k i)
    rw [hmap_Xk k]
    simp_rw [hmap_Xki k]
    rfl
  · intro k
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)]
    change Ps.map (fun ω ↦ ω.2 k) = Measure.infinitePi fun i ↦ Ps.map (Ys k i)
    rw [hmap_Yk k]
    simp_rw [hmap_Yki k]
    rfl
  · exact fun k i ↦ { aemeasurable := (hmeas_X k i).aemeasurable, map_eq := hmap_Xki k i }
  · exact fun k i ↦ { aemeasurable := (hmeas_Y k i).aemeasurable, map_eq := hmap_Yki k i }

end WeightedMomentMinimizerAndTwoCohortSampling

end Papers.arxiv_2403_00140
