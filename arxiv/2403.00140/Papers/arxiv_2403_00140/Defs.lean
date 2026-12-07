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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Probability.Moments.Covariance

/-!
# Population Model and Identification Functionals for Grouped Linear Regression

This module defines the Euclidean parameter decompositions, population grouped linear regression
model, within-group conditional moments, augmented group-mean design matrix, rank identifiability
condition $\mathbf{H}_1$, population Wasserstein loss functional $\varphi$, and moment-based
parameter mappings studied in Polina Arsenteva, Mohamed Amine Benadjaoud, and Hervé Cardot,
*"Bootstrap inference for linear regression between variables that are never jointly observed:
application in in vivo experiments"*, `arXiv:2403.00140v4`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_00140.slopeVec`, `Papers.arxiv_2403_00140.joinBeta`,
  `Papers.arxiv_2403_00140.joinParam`, `Papers.arxiv_2403_00140.paramBeta`,
  `Papers.arxiv_2403_00140.paramSigmaSq`: Euclidean parameter decompositions for
  $\boldsymbol{\beta} = (\beta_0, \boldsymbol{\beta}_{-0}) \in \mathbb{R}^{d+1}$ and
  $\boldsymbol{\theta} = (\boldsymbol{\gamma}, \sigma^2) \in \mathbb{R}^{d+2}$.
- `Papers.arxiv_2403_00140.IsGroupedLinearModel`: grouped linear regression model
  $Y = \beta_0 + \langle \boldsymbol{\beta}_{-0}, \mathbf{X} \rangle + \epsilon$ with group
  variable $G : \Omega \to \mathrm{Fin}\,K$.
- `Papers.arxiv_2403_00140.groupProb`, `Papers.arxiv_2403_00140.condMeanY`,
  `Papers.arxiv_2403_00140.condMeanX`, `Papers.arxiv_2403_00140.condVarY`,
  `Papers.arxiv_2403_00140.condStdY`, `Papers.arxiv_2403_00140.condCovX`: group probabilities
  and within-group first and second conditional moments.
- `Papers.arxiv_2403_00140.augDesignMatrix`, `Papers.arxiv_2403_00140.HasFullDesignRank`,
  `Papers.arxiv_2403_00140.otLoss`: augmented design matrix $\boldsymbol{\mu}_{1,X}$, full
  column rank condition $\mathbf{H}_1$, and Wasserstein loss functional $\varphi$.
- `Papers.arxiv_2403_00140.weightedGram`, `Papers.arxiv_2403_00140.momentCriterion`,
  `Papers.arxiv_2403_00140.unweightedMomentMap`, `Papers.arxiv_2403_00140.momentMap`,
  `Papers.arxiv_2403_00140.sigmaSqFromMoments`: least-squares moment mappings and residual
  variance functional.

## Source correspondence

Source: `Vivo_LR_11-24.tex` (`arXiv:2403.00140v4`).

- `\label{def:lmm}` (`Vivo_LR_11-24.tex:109-139`): `IsGroupedLinearModel`, `groupProb`,
  `condMeanY`, `condMeanX`, `condVarY`, `condStdY`, `condCovX`, `augDesignMatrix`,
  `HasFullDesignRank`.
- `\label{eq:wass_g}` (`Vivo_LR_11-24.tex:171-178`): `otLoss`.
- `\label{def:estmom_no_w}`, `\label{def:estmom0}`
  (`Vivo_LR_11-24.tex:200-221`): `weightedGram`, `momentCriterion`, `unweightedMomentMap`,
  `momentMap`, `sigmaSqFromMoments`.

## Formalization Notes

None in definitions; statement-level repairs are proved in downstream modules and documented in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_00140

open MeasureTheory ProbabilityTheory
open scoped Matrix InnerProductSpace ENNReal NNReal

section ParameterVectors

/-- Extracts the slope vector $\boldsymbol{\beta}_{-0} = (\beta_1, \dots, \beta_d) \in
\mathbb{R}^d$ from a regression parameter vector $\boldsymbol{\beta} = (\beta_0, \beta_1, \dots,
\beta_d) \in \mathbb{R}^{d+1}$. -/
noncomputable def slopeVec {d : ℕ} (β : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ β j.succ

lemma slopeVec_def {d : ℕ} (β : EuclideanSpace ℝ (Fin (d + 1))) :
    slopeVec β = WithLp.toLp 2 fun j : Fin d ↦ β j.succ := by
  rfl

@[simp]
lemma slopeVec_apply {d : ℕ} (β : EuclideanSpace ℝ (Fin (d + 1))) (j : Fin d) :
    slopeVec β j = β j.succ := by
  rfl

/-- Assembles a regression parameter vector $\boldsymbol{\beta} = (\beta_0, \boldsymbol{\beta}_{-0})
\in \mathbb{R}^{d+1}$ from an intercept $\beta_0 \in \mathbb{R}$ and a slope vector
$\boldsymbol{\beta}_{-0} \in \mathbb{R}^d$. -/
noncomputable def joinBeta {d : ℕ} (β₀ : ℝ) (βSlope : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.cases β₀ fun j : Fin d ↦ βSlope j)

lemma joinBeta_def {d : ℕ} (β₀ : ℝ) (βSlope : EuclideanSpace ℝ (Fin d)) :
    joinBeta β₀ βSlope = WithLp.toLp 2 (Fin.cases β₀ fun j : Fin d ↦ βSlope j) := by
  rfl

@[simp]
lemma joinBeta_zero {d : ℕ} (β₀ : ℝ) (βSlope : EuclideanSpace ℝ (Fin d)) :
    joinBeta β₀ βSlope 0 = β₀ := by
  rfl

@[simp]
lemma joinBeta_succ {d : ℕ} (β₀ : ℝ) (βSlope : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    joinBeta β₀ βSlope j.succ = βSlope j := by
  rfl

@[simp]
lemma slopeVec_joinBeta {d : ℕ} (β₀ : ℝ) (βSlope : EuclideanSpace ℝ (Fin d)) :
    slopeVec (joinBeta β₀ βSlope) = βSlope := by
  ext j
  simp

@[simp]
lemma joinBeta_zero_slopeVec {d : ℕ} (β : EuclideanSpace ℝ (Fin (d + 1))) :
    joinBeta (β 0) (slopeVec β) = β := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

/-- Packs a regression coefficient vector $\boldsymbol{\gamma} \in \mathbb{R}^{d+1}$ and a variance
parameter $\sigma^2 \in \mathbb{R}$ into a single joint parameter vector
$\boldsymbol{\theta} = (\boldsymbol{\gamma}, \sigma^2) \in \mathbb{R}^{d+2}$. -/
noncomputable def joinParam {d : ℕ} (γ : EuclideanSpace ℝ (Fin (d + 1))) (σSq : ℝ) :
    EuclideanSpace ℝ (Fin (d + 2)) :=
  WithLp.toLp 2 (Fin.snoc (fun i : Fin (d + 1) ↦ γ i) σSq)

lemma joinParam_def {d : ℕ} (γ : EuclideanSpace ℝ (Fin (d + 1))) (σSq : ℝ) :
    joinParam γ σSq = WithLp.toLp 2 (Fin.snoc (fun i : Fin (d + 1) ↦ γ i) σSq) := by
  rfl

@[simp]
lemma joinParam_castSucc {d : ℕ} (γ : EuclideanSpace ℝ (Fin (d + 1))) (σSq : ℝ)
    (i : Fin (d + 1)) :
    joinParam γ σSq i.castSucc = γ i := by
  simp [joinParam_def]

@[simp]
lemma joinParam_last {d : ℕ} (γ : EuclideanSpace ℝ (Fin (d + 1))) (σSq : ℝ) :
    joinParam γ σSq (Fin.last (d + 1)) = σSq := by
  simp [joinParam_def]

/-- Extracts the regression coefficient component $\boldsymbol{\gamma} \in \mathbb{R}^{d+1}$ from a
joint parameter vector $\boldsymbol{\theta} \in \mathbb{R}^{d+2}$. -/
noncomputable def paramBeta {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + 2))) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 fun i : Fin (d + 1) ↦ θ i.castSucc

lemma paramBeta_def {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + 2))) :
    paramBeta θ = WithLp.toLp 2 fun i : Fin (d + 1) ↦ θ i.castSucc := by
  rfl

@[simp]
lemma paramBeta_apply {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + 2))) (i : Fin (d + 1)) :
    paramBeta θ i = θ i.castSucc := by
  rfl

/-- Extracts the noise-variance component $\sigma^2 \in \mathbb{R}$ from a joint parameter vector
$\boldsymbol{\theta} \in \mathbb{R}^{d+2}$. -/
noncomputable def paramSigmaSq {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + 2))) : ℝ :=
  θ (Fin.last (d + 1))

lemma paramSigmaSq_def {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + 2))) :
    paramSigmaSq θ = θ (Fin.last (d + 1)) := by
  rfl

lemma paramSigmaSq_apply {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + 2))) :
    paramSigmaSq θ = θ (Fin.last (d + 1)) := by
  rfl

@[simp]
lemma paramBeta_joinParam {d : ℕ} (γ : EuclideanSpace ℝ (Fin (d + 1))) (σSq : ℝ) :
    paramBeta (joinParam γ σSq) = γ := by
  ext i
  simp

@[simp]
lemma paramSigmaSq_joinParam {d : ℕ} (γ : EuclideanSpace ℝ (Fin (d + 1))) (σSq : ℝ) :
    paramSigmaSq (joinParam γ σSq) = σSq := by
  simp [paramSigmaSq_apply]

@[simp]
lemma joinParam_paramBeta_paramSigmaSq {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + 2))) :
    joinParam (paramBeta θ) (paramSigmaSq θ) = θ := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [paramSigmaSq_apply]

@[simp]
lemma joinParam_eq_zero_iff {d : ℕ} {γ : EuclideanSpace ℝ (Fin (d + 1))} {σSq : ℝ} :
    joinParam γ σSq = 0 ↔ γ = 0 ∧ σSq = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext j
      have hj := congrArg (fun z : EuclideanSpace ℝ (Fin (d + 2)) ↦ z j.castSucc) h
      simpa using hj
    · have hσ := congrArg paramSigmaSq h
      simpa [paramSigmaSq_apply] using hσ
  · rintro ⟨rfl, rfl⟩
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

/-- Symmetric quadratic form $\mathbf{v}^\top \boldsymbol{\Gamma} \mathbf{v} =
\langle \mathbf{v}, \boldsymbol{\Gamma} \mathbf{v} \rangle$ on $\mathbb{R}^d$. -/
noncomputable def quadFormSymm {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪v, Γ.toEuclideanLin v⟫_ℝ

lemma quadFormSymm_def {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) :
    quadFormSymm Γ = fun v ↦ ⟪v, Γ.toEuclideanLin v⟫_ℝ := by
  rfl

@[simp]
lemma quadFormSymm_apply {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    quadFormSymm Γ v = ⟪v, Γ.toEuclideanLin v⟫_ℝ := by
  rfl

end ParameterVectors

section PopulationModel

/-- Standing population grouped linear regression model
$Y = \beta_0 + \sum_{j=1}^d \beta_j X_j + \epsilon$ across $K$ groups indexed by
$G : \Omega \to \mathrm{Fin}\,K$, where the residual $\epsilon$ is square-integrable with mean
zero, independent of $(\mathbf{X}, G)$, and every group $k$ has positive probability. -/
def IsGroupedLinearModel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d K : ℕ} (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ) (G : Ω → Fin K)
    (ε : Ω → ℝ) (β : EuclideanSpace ℝ (Fin (d + 1))) : Prop :=
  Measurable X ∧ Measurable Y ∧ Measurable G ∧ Measurable ε ∧
    MemLp ε 2 P ∧ (∫ ω, ε ω ∂P = 0) ∧
    IndepFun ε (fun ω ↦ (X ω, G ω)) P ∧
    (∀ k : Fin K, P (G ⁻¹' {k}) ≠ 0) ∧
    (∀ ω, Y ω = β 0 + ⟪slopeVec β, X ω⟫_ℝ + ε ω)

lemma isGroupedLinearModel_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d K : ℕ} (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ) (G : Ω → Fin K)
    (ε : Ω → ℝ) (β : EuclideanSpace ℝ (Fin (d + 1))) :
    IsGroupedLinearModel P X Y G ε β =
      (Measurable X ∧ Measurable Y ∧ Measurable G ∧ Measurable ε ∧
        MemLp ε 2 P ∧ (∫ ω, ε ω ∂P = 0) ∧
        IndepFun ε (fun ω ↦ (X ω, G ω)) P ∧
        (∀ k : Fin K, P (G ⁻¹' {k}) ≠ 0) ∧
        (∀ ω, Y ω = β 0 + ⟪slopeVec β, X ω⟫_ℝ + ε ω)) := by
  rfl

@[simp]
lemma isGroupedLinearModel_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))} :
    IsGroupedLinearModel P X Y G ε β ↔
      Measurable X ∧ Measurable Y ∧ Measurable G ∧ Measurable ε ∧
        MemLp ε 2 P ∧ (∫ ω, ε ω ∂P = 0) ∧
        IndepFun ε (fun ω ↦ (X ω, G ω)) P ∧
        (∀ k : Fin K, P (G ⁻¹' {k}) ≠ 0) ∧
        (∀ ω, Y ω = β 0 + ⟪slopeVec β, X ω⟫_ℝ + ε ω) := by
  rfl

/-- Probability $\pi_k = \mathbb{P}[G = k]$ of observing group $k \in \mathrm{Fin}\,K$. -/
noncomputable def groupProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {K : ℕ}
    (G : Ω → Fin K) (k : Fin K) : ℝ :=
  P.real (G ⁻¹' {k})

lemma groupProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {K : ℕ}
    (G : Ω → Fin K) :
    groupProb P G = fun k ↦ P.real (G ⁻¹' {k}) := by
  rfl

@[simp]
lemma groupProb_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {K : ℕ}
    (G : Ω → Fin K) (k : Fin K) :
    groupProb P G k = P.real (G ⁻¹' {k}) := by
  rfl

/-- Conditional expectation $\mu_Y^k = \mathbb{E}[Y \mid G = k]$ within group $k$. -/
noncomputable def condMeanY {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {K : ℕ}
    (Y : Ω → ℝ) (G : Ω → Fin K) (k : Fin K) : ℝ :=
  ∫ ω, Y ω ∂(P[|G ⁻¹' {k}])

lemma condMeanY_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {K : ℕ}
    (Y : Ω → ℝ) (G : Ω → Fin K) :
    condMeanY P Y G = fun k ↦ ∫ ω, Y ω ∂(P[|G ⁻¹' {k}]) := by
  rfl

@[simp]
lemma condMeanY_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {K : ℕ}
    (Y : Ω → ℝ) (G : Ω → Fin K) (k : Fin K) :
    condMeanY P Y G k = ∫ ω, Y ω ∂(P[|G ⁻¹' {k}]) := by
  rfl

/-- Conditional mean vector $\boldsymbol{\mu}_X^k = \mathbb{E}[\mathbf{X} \mid G = k]$ within group
$k$. -/
noncomputable def condMeanX {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d K : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d)) (G : Ω → Fin K) (k : Fin K) :
    EuclideanSpace ℝ (Fin d) :=
  ∫ ω, X ω ∂(P[|G ⁻¹' {k}])

lemma condMeanX_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d K : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d)) (G : Ω → Fin K) :
    condMeanX P X G = fun k ↦ ∫ ω, X ω ∂(P[|G ⁻¹' {k}]) := by
  rfl

@[simp]
lemma condMeanX_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d K : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d)) (G : Ω → Fin K) (k : Fin K) :
    condMeanX P X G k = ∫ ω, X ω ∂(P[|G ⁻¹' {k}]) := by
  rfl

/-- Conditional variance $\sigma_{Y,k}^2 = \mathrm{Var}(Y \mid G = k)$ of $Y$ within group $k$. -/
noncomputable def condVarY {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {K : ℕ}
    (Y : Ω → ℝ) (G : Ω → Fin K) (k : Fin K) : ℝ :=
  Var[Y; P[|G ⁻¹' {k}]]

lemma condVarY_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {K : ℕ}
    (Y : Ω → ℝ) (G : Ω → Fin K) :
    condVarY P Y G = fun k ↦ Var[Y; P[|G ⁻¹' {k}]] := by
  rfl

@[simp]
lemma condVarY_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {K : ℕ}
    (Y : Ω → ℝ) (G : Ω → Fin K) (k : Fin K) :
    condVarY P Y G k = Var[Y; P[|G ⁻¹' {k}]] := by
  rfl

/-- Conditional standard deviation $\sigma_{Y,k} = \sqrt{\mathrm{Var}(Y \mid G = k)}$ within group
$k$. -/
noncomputable def condStdY {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {K : ℕ}
    (Y : Ω → ℝ) (G : Ω → Fin K) (k : Fin K) : ℝ :=
  √(condVarY P Y G k)

lemma condStdY_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {K : ℕ}
    (Y : Ω → ℝ) (G : Ω → Fin K) :
    condStdY P Y G = fun k ↦ √(condVarY P Y G k) := by
  rfl

@[simp]
lemma condStdY_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {K : ℕ}
    (Y : Ω → ℝ) (G : Ω → Fin K) (k : Fin K) :
    condStdY P Y G k = √(condVarY P Y G k) := by
  rfl

/-- Conditional covariance matrix $\boldsymbol{\Gamma}_X^k = \mathrm{Var}(\mathbf{X} \mid G = k)$
of $\mathbf{X}$ within group $k$. -/
noncomputable def condCovX {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d K : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d)) (G : Ω → Fin K) (k : Fin K) :
    Matrix (Fin d) (Fin d) ℝ :=
  TauCeti.covMatrix ((P[|G ⁻¹' {k}]).map X)

lemma condCovX_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d K : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d)) (G : Ω → Fin K) :
    condCovX P X G = fun k ↦ TauCeti.covMatrix ((P[|G ⁻¹' {k}]).map X) := by
  rfl

@[simp]
lemma condCovX_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d K : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d)) (G : Ω → Fin K) (k : Fin K) :
    condCovX P X G k = TauCeti.covMatrix ((P[|G ⁻¹' {k}]).map X) := by
  rfl

/-- Augmented $K \times (d + 1)$ design matrix $\boldsymbol{\mu}_{1,X}$ whose $k$-th row is
$(1, (\boldsymbol{\mu}_X^k)^\top)$. -/
def augDesignMatrix {d K : ℕ} (μX : Fin K → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin K) (Fin (d + 1)) ℝ :=
  Matrix.of fun k j ↦ Fin.cases 1 (fun i : Fin d ↦ μX k i) j

lemma augDesignMatrix_def {d K : ℕ} (μX : Fin K → EuclideanSpace ℝ (Fin d)) :
    augDesignMatrix μX = Matrix.of fun k j ↦ Fin.cases 1 (fun i : Fin d ↦ μX k i) j := by
  rfl

@[simp]
lemma augDesignMatrix_apply_zero {d K : ℕ} (μX : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    augDesignMatrix μX k 0 = 1 := by
  rfl

@[simp]
lemma augDesignMatrix_apply_succ {d K : ℕ} (μX : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K)
    (i : Fin d) :
    augDesignMatrix μX k i.succ = μX k i := by
  rfl

/-- Full column rank identifiability condition $\mathbf{H}_1$:
$\mathrm{rank}(\boldsymbol{\mu}_{1,X}) = d + 1$. -/
def HasFullDesignRank {d K : ℕ} (μX : Fin K → EuclideanSpace ℝ (Fin d)) : Prop :=
  (augDesignMatrix μX).rank = d + 1

lemma hasFullDesignRank_def {d K : ℕ} (μX : Fin K → EuclideanSpace ℝ (Fin d)) :
    HasFullDesignRank μX = ((augDesignMatrix μX).rank = d + 1) := by
  rfl

@[simp]
lemma hasFullDesignRank_iff {d K : ℕ} {μX : Fin K → EuclideanSpace ℝ (Fin d)} :
    HasFullDesignRank μX ↔ (augDesignMatrix μX).rank = d + 1 := by
  rfl

/-- Strictly positive group weights $w_1, \dots, w_K > 0$ summing to $1$. -/
def IsProbabilityWeights {K : ℕ} (w : Fin K → ℝ) : Prop :=
  (∀ k : Fin K, 0 < w k) ∧ ∑ k : Fin K, w k = 1

lemma isProbabilityWeights_def {K : ℕ} (w : Fin K → ℝ) :
    IsProbabilityWeights w = ((∀ k : Fin K, 0 < w k) ∧ ∑ k : Fin K, w k = 1) := by
  rfl

@[simp]
lemma isProbabilityWeights_iff {K : ℕ} {w : Fin K → ℝ} :
    IsProbabilityWeights w ↔ (∀ k : Fin K, 0 < w k) ∧ ∑ k : Fin K, w k = 1 := by
  rfl

/-- Uniform group weights $w_k = K^{-1}$ on $\mathrm{Fin}\,K$. -/
noncomputable def uniformGroupWeights (K : ℕ) : Fin K → ℝ :=
  fun _ ↦ (K : ℝ)⁻¹

lemma uniformGroupWeights_def (K : ℕ) :
    uniformGroupWeights K = fun _ ↦ (K : ℝ)⁻¹ := by
  rfl

@[simp]
lemma uniformGroupWeights_apply (K : ℕ) (k : Fin K) :
    uniformGroupWeights K k = (K : ℝ)⁻¹ := by
  rfl

/-- Population weighted Wasserstein loss functional
$\varphi(\boldsymbol{\gamma}, \sigma^2) = \sum_{k=1}^K \pi_k \bigl[(\mu_Y^k - \gamma_0 -
\langle \boldsymbol{\gamma}_{-0}, \boldsymbol{\mu}_X^k \rangle)^2 +
(\sigma_{Y,k} - \sqrt{\langle \boldsymbol{\gamma}_{-0}, \boldsymbol{\Gamma}_X^k
\boldsymbol{\gamma}_{-0} \rangle + \sigma^2})^2\bigr]$. -/
noncomputable def otLoss {d K : ℕ} (π : Fin K → ℝ) (μX : Fin K → EuclideanSpace ℝ (Fin d))
    (μY σY : Fin K → ℝ) (ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin (d + 2))) : ℝ :=
  ∑ k : Fin K, π k *
    ((μY k - (paramBeta θ) 0 - ⟪slopeVec (paramBeta θ), μX k⟫_ℝ) ^ 2 +
      (σY k - √(quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ)) ^ 2)

lemma otLoss_def {d K : ℕ} (π : Fin K → ℝ) (μX : Fin K → EuclideanSpace ℝ (Fin d))
    (μY σY : Fin K → ℝ) (ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ) :
    otLoss π μX μY σY ΓX = fun θ ↦
      ∑ k : Fin K, π k *
        ((μY k - (paramBeta θ) 0 - ⟪slopeVec (paramBeta θ), μX k⟫_ℝ) ^ 2 +
          (σY k - √(quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ)) ^ 2) := by
  rfl

@[simp]
lemma otLoss_apply {d K : ℕ} (π : Fin K → ℝ) (μX : Fin K → EuclideanSpace ℝ (Fin d))
    (μY σY : Fin K → ℝ) (ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin (d + 2))) :
    otLoss π μX μY σY ΓX θ =
      ∑ k : Fin K, π k *
        ((μY k - (paramBeta θ) 0 - ⟪slopeVec (paramBeta θ), μX k⟫_ℝ) ^ 2 +
          (σY k - √(quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ)) ^ 2) := by
  rfl

/-- Weighted Gram matrix $\boldsymbol{\mu}_{1,X}^\top \mathbf{w} \boldsymbol{\mu}_{1,X}$ of an
augmented group-mean design matrix. -/
def weightedGram {d K : ℕ} (w : Fin K → ℝ) (μX : Fin K → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  (augDesignMatrix μX)ᵀ * Matrix.diagonal w * augDesignMatrix μX

lemma weightedGram_def {d K : ℕ} (w : Fin K → ℝ) (μX : Fin K → EuclideanSpace ℝ (Fin d)) :
    weightedGram w μX = (augDesignMatrix μX)ᵀ * Matrix.diagonal w * augDesignMatrix μX := by
  rfl

/-- Weighted least-squares moment criterion
$\psi(\boldsymbol{\gamma}) = \sum_{k=1}^K w_k \bigl[\mu_Y^k - (\gamma_0 +
\langle \boldsymbol{\gamma}_{-0}, \boldsymbol{\mu}_X^k \rangle)\bigr]^2$. -/
noncomputable def momentCriterion {d K : ℕ} (w : Fin K → ℝ)
    (μX : Fin K → EuclideanSpace ℝ (Fin d)) (μY : Fin K → ℝ)
    (γ : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  ∑ k : Fin K, w k * (μY k - (γ 0 + ⟪slopeVec γ, μX k⟫_ℝ)) ^ 2

lemma momentCriterion_def {d K : ℕ} (w : Fin K → ℝ)
    (μX : Fin K → EuclideanSpace ℝ (Fin d)) (μY : Fin K → ℝ) :
    momentCriterion w μX μY =
      fun γ ↦ ∑ k : Fin K, w k * (μY k - (γ 0 + ⟪slopeVec γ, μX k⟫_ℝ)) ^ 2 := by
  rfl

@[simp]
lemma momentCriterion_apply {d K : ℕ} (w : Fin K → ℝ)
    (μX : Fin K → EuclideanSpace ℝ (Fin d)) (μY : Fin K → ℝ)
    (γ : EuclideanSpace ℝ (Fin (d + 1))) :
    momentCriterion w μX μY γ =
      ∑ k : Fin K, w k * (μY k - (γ 0 + ⟪slopeVec γ, μX k⟫_ℝ)) ^ 2 := by
  rfl

/-- Unweighted moment mapping
$(\boldsymbol{\mu}_{1,X}^\top \boldsymbol{\mu}_{1,X})^{-1} \boldsymbol{\mu}_{1,X}^\top
\boldsymbol{\mu}_Y$. -/
noncomputable def unweightedMomentMap {d K : ℕ} (μX : Fin K → EuclideanSpace ℝ (Fin d))
    (μY : Fin K → ℝ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (((augDesignMatrix μX)ᵀ * augDesignMatrix μX)⁻¹ *ᵥ ((augDesignMatrix μX)ᵀ *ᵥ μY))

lemma unweightedMomentMap_def {d K : ℕ} (μX : Fin K → EuclideanSpace ℝ (Fin d))
    (μY : Fin K → ℝ) :
    unweightedMomentMap μX μY =
      WithLp.toLp 2
        (((augDesignMatrix μX)ᵀ * augDesignMatrix μX)⁻¹ *ᵥ ((augDesignMatrix μX)ᵀ *ᵥ μY)) := by
  rfl

/-- Weighted moment mapping
$g(\boldsymbol{\mu}_X, \boldsymbol{\mu}_Y) = (\boldsymbol{\mu}_{1,X}^\top \mathbf{w}
\boldsymbol{\mu}_{1,X})^{-1} \boldsymbol{\mu}_{1,X}^\top \mathbf{w} \boldsymbol{\mu}_Y$. -/
noncomputable def momentMap {d K : ℕ} (w : Fin K → ℝ) (μX : Fin K → EuclideanSpace ℝ (Fin d))
    (μY : Fin K → ℝ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2
    ((weightedGram w μX)⁻¹ *ᵥ ((augDesignMatrix μX)ᵀ *ᵥ (Matrix.diagonal w *ᵥ μY)))

lemma momentMap_def {d K : ℕ} (w : Fin K → ℝ) (μX : Fin K → EuclideanSpace ℝ (Fin d))
    (μY : Fin K → ℝ) :
    momentMap w μX μY =
      WithLp.toLp 2
        ((weightedGram w μX)⁻¹ *ᵥ ((augDesignMatrix μX)ᵀ *ᵥ (Matrix.diagonal w *ᵥ μY))) := by
  rfl

/-- Residual variance functional $\sigma_Y^2 - \boldsymbol{\beta}_{-0}^\top \boldsymbol{\Gamma}_X
\boldsymbol{\beta}_{-0}$ computed from response variance, covariate covariance, and regression
parameters. -/
noncomputable def sigmaSqFromMoments {d : ℕ} (σYSq : ℝ) (ΓX : Matrix (Fin d) (Fin d) ℝ)
    (β : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  σYSq - quadFormSymm ΓX (slopeVec β)

lemma sigmaSqFromMoments_def {d : ℕ} (σYSq : ℝ) (ΓX : Matrix (Fin d) (Fin d) ℝ) :
    sigmaSqFromMoments σYSq ΓX = fun β ↦ σYSq - quadFormSymm ΓX (slopeVec β) := by
  rfl

@[simp]
lemma sigmaSqFromMoments_apply {d : ℕ} (σYSq : ℝ) (ΓX : Matrix (Fin d) (Fin d) ℝ)
    (β : EuclideanSpace ℝ (Fin (d + 1))) :
    sigmaSqFromMoments σYSq ΓX β = σYSq - quadFormSymm ΓX (slopeVec β) := by
  rfl

end PopulationModel

end Papers.arxiv_2403_00140
