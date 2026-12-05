module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, Alexandre H Thiery, "Normalizing
   flow regularization for photoacoustic tomography", arXiv:2409.16564,
   https://arxiv.org/abs/2409.16564, DOI: https://doi.org/10.1088/1361-6420/ad7d30. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16564.WaveAndFlow
public import Papers.arxiv_2409_16564.GlowModel
public import Papers.arxiv_2409_16564.WellPosedness
public import Papers.arxiv_2409_16564.ParameterAdmissibility
public import Papers.arxiv_2409_16564.ParameterExistence

/-!
# Normalizing-Flow and Glow Regularization Specializations

Specializes the variational well-posedness and parameter-selection theory to concrete `C¹`
diffeomorphic normalizing flows (`NormalizingFlow`) and multi-step composite Glow architectures
(`GlowFlow` with any continuous scalar activation `act`, including `NeuralNetwork.continuous_relu`)
for Chao Wang and Alexandre H. Thiery's *Normalizing flow regularization for photoacoustic
tomography* (`arXiv:2409.16564`, compiled source `glow_3rd_clean.tex`, Sections `sec:3.2` and
`sec:3.3`), proved under standard Lean axioms. Because `NormalizingFlow.continuous_regularizer` and
`GlowFlow.continuous_regularizer` establish global continuity of the induced regularizers on
finite-dimensional Euclidean spaces, all `Continuous R` and `FiniteDimensional` hypotheses are
discharged automatically.

## Main declarations

* **Diffeomorphic normalizing-flow specializations (`NormalizingFlow`)**:
  `Papers.arxiv_2409_16564.NormalizingFlow.exists_isDeepPriorSol`,
  `Papers.arxiv_2409_16564.NormalizingFlow.thm_1_existence`,
  `Papers.arxiv_2409_16564.NormalizingFlow.isMinOn_of_subseq_tendsto_tikhonovMapObj`,
  `Papers.arxiv_2409_16564.NormalizingFlow.thm_1_stability`,
  `Papers.arxiv_2409_16564.NormalizingFlow.isDeepPriorSol_of_subseq_tendsto`,
  `Papers.arxiv_2409_16564.NormalizingFlow.thm_1_convergence`,
  `Papers.arxiv_2409_16564.NormalizingFlow.the_2_accumulation_deepPriorSol`,
  `Papers.arxiv_2409_16564.NormalizingFlow.thm_monotonicity_of_R_tendsto_atTop`,
  `Papers.arxiv_2409_16564.NormalizingFlow.thm_monotonicity_of_R_tendsto_nhdsWithin_zero`,
  `Papers.arxiv_2409_16564.NormalizingFlow.cor_exist_rx_strict`,
  `Papers.arxiv_2409_16564.NormalizingFlow.cor_exist_rx`,
  `Papers.arxiv_2409_16564.NormalizingFlow.thm_continuous_lambda_upper_hemicont`,
  `Papers.arxiv_2409_16564.NormalizingFlow.thm_continuous_lambda_of_unique`,
  `Papers.arxiv_2409_16564.NormalizingFlow.thm_exist_rx_lambda`,
  `Papers.arxiv_2409_16564.NormalizingFlow.thm_exist_rx_lambda_of_unique`,
  `Papers.arxiv_2409_16564.NormalizingFlow.thm_exist_rx_lambda_of_strict_noiseAssumptions`.
* **Multi-step Glow flow specializations (`GlowFlow`)**:
  `Papers.arxiv_2409_16564.GlowFlow.exists_isDeepPriorSol`,
  `Papers.arxiv_2409_16564.GlowFlow.thm_1_existence`,
  `Papers.arxiv_2409_16564.GlowFlow.isMinOn_of_subseq_tendsto_tikhonovMapObj`,
  `Papers.arxiv_2409_16564.GlowFlow.thm_1_stability`,
  `Papers.arxiv_2409_16564.GlowFlow.isDeepPriorSol_of_subseq_tendsto`,
  `Papers.arxiv_2409_16564.GlowFlow.thm_1_convergence`,
  `Papers.arxiv_2409_16564.GlowFlow.the_2_accumulation_deepPriorSol`,
  `Papers.arxiv_2409_16564.GlowFlow.thm_monotonicity_of_R_tendsto_atTop`,
  `Papers.arxiv_2409_16564.GlowFlow.thm_monotonicity_of_R_tendsto_nhdsWithin_zero`,
  `Papers.arxiv_2409_16564.GlowFlow.cor_exist_rx_strict`,
  `Papers.arxiv_2409_16564.GlowFlow.cor_exist_rx`,
  `Papers.arxiv_2409_16564.GlowFlow.thm_continuous_lambda_upper_hemicont`,
  `Papers.arxiv_2409_16564.GlowFlow.thm_continuous_lambda_of_unique`,
  `Papers.arxiv_2409_16564.GlowFlow.thm_exist_rx_lambda`,
  `Papers.arxiv_2409_16564.GlowFlow.thm_exist_rx_lambda_of_unique`,
  `Papers.arxiv_2409_16564.GlowFlow.thm_exist_rx_lambda_of_strict_noiseAssumptions`.

## Source correspondence

* `sec:3.2`, `eq:deep-prior-solu`, `the:1`: continuity-free flow specializations of deep-prior
  existence and MAP existence, stability, and convergence.
* `sec:3.3`, `the:2`, `the:monotonicity-of-R`, `cor:exist-rx`, `the:continuous-lambda`,
  `the:exist-rx-lambda`: continuity-free flow specializations of accumulation-point optimality,
  asymptotic regularizer limits, strict bracketing, compact argmin stability, and consistent
  parameter existence.

## Formalization notes

Statements requiring unbounded-domain sublevel compactness retain explicit coercivity of
`N.regularizer` or `G.regularizer hact`, as general Glow architectures need not be coercive
(`GlowFlow.nonCoerciveExample`; see `Papers/arxiv_2409_16564/README.md`), while regularizer
continuity is discharged unconditionally.
-/

public section

namespace Papers.arxiv_2409_16564

open Filter Metric Set
open scoped Topology

/-! ### 1. Diffeomorphic Normalizing-Flow Regularization (`NormalizingFlow`) -/

namespace NormalizingFlow

/-- Existence of a deep-prior solution to `F x = y` for a coercive `NormalizingFlow` regularizer
when `y` lies in the range of `F`. -/
theorem exists_isDeepPriorSol {Dx : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (N : NormalizingFlow Dx) (F : EuclideanSpace ℝ (Fin Dx) →L[ℝ] Y)
    (hCoerc : IsCoercive N.regularizer) {y : Y}
    (hy : ∃ x : EuclideanSpace ℝ (Fin Dx), F x = y) :
    ∃ xPlus : EuclideanSpace ℝ (Fin Dx), IsDeepPriorSol F N.regularizer y xPlus :=
  Papers.arxiv_2409_16564.exists_isDeepPriorSol F N.continuous_regularizer hCoerc hy

/-- Global minimizer existence for `tikhonovMapObj F N.regularizer lam y` under `0 < lam` and
coercive `N.regularizer`. -/
theorem thm_1_existence {Dx : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (N : NormalizingFlow Dx) (F : EuclideanSpace ℝ (Fin Dx) →L[ℝ] Y)
    (hCoerc : IsCoercive N.regularizer) (y : Y) {lam : ℝ} (hlam : 0 < lam) :
    ∃ x : EuclideanSpace ℝ (Fin Dx), IsMinOn (tikhonovMapObj F N.regularizer lam y) Set.univ x :=
  Papers.arxiv_2409_16564.thm_1_existence F N.continuous_regularizer hCoerc y hlam

/-- Subsequential limit optimality of global minimizers for `N.regularizer` as `ySeq → y`. -/
theorem isMinOn_of_subseq_tendsto_tikhonovMapObj {Dx : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (N : NormalizingFlow Dx) {F : EuclideanSpace ℝ (Fin Dx) →L[ℝ] Y}
    {lam : ℝ} {ySeq : ℕ → Y} {y : Y} (hy : Tendsto ySeq atTop (𝓝 y))
    {xSeq : ℕ → EuclideanSpace ℝ (Fin Dx)}
    (hmin : ∀ k, IsMinOn (tikhonovMapObj F N.regularizer lam (ySeq k)) Set.univ (xSeq k))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xLim : EuclideanSpace ℝ (Fin Dx)}
    (hx : Tendsto (xSeq ∘ φ) atTop (𝓝 xLim)) :
    IsMinOn (tikhonovMapObj F N.regularizer lam y) Set.univ xLim :=
  Papers.arxiv_2409_16564.isMinOn_of_subseq_tendsto_tikhonovMapObj
    N.continuous_regularizer hy hmin hφ hx

/-- Subsequential stability of global minimizers for a coercive `NormalizingFlow` regularizer under
`0 < lam` and `ySeq → y`. -/
theorem thm_1_stability {Dx : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (N : NormalizingFlow Dx) {F : EuclideanSpace ℝ (Fin Dx) →L[ℝ] Y}
    (hCoerc : IsCoercive N.regularizer) {lam : ℝ} (hlam : 0 < lam)
    {ySeq : ℕ → Y} {y : Y} (hy : Tendsto ySeq atTop (𝓝 y))
    {xSeq : ℕ → EuclideanSpace ℝ (Fin Dx)}
    (hmin : ∀ k, IsMinOn (tikhonovMapObj F N.regularizer lam (ySeq k)) Set.univ (xSeq k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xLim : EuclideanSpace ℝ (Fin Dx),
      Tendsto (xSeq ∘ φ) atTop (𝓝 xLim) ∧
        IsMinOn (tikhonovMapObj F N.regularizer lam y) Set.univ xLim :=
  Papers.arxiv_2409_16564.thm_1_stability N.continuous_regularizer hCoerc hlam hy hmin

/-- Deep-prior optimality of any convergent subsequence limit of `NormalizingFlow`-regularized MAP
minimizers as noise and regularization weight vanish. -/
theorem isDeepPriorSol_of_subseq_tendsto {Dx : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (N : NormalizingFlow Dx) {F : EuclideanSpace ℝ (Fin Dx) →L[ℝ] Y}
    (xStar : EuclideanSpace ℝ (Fin Dx)) {ySeq : ℕ → Y} {deltaSeq lamSeq : ℕ → ℝ}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin Dx)} (hlamPos : ∀ k, 0 < lamSeq k)
    (hlam : Tendsto lamSeq atTop (𝓝 0))
    (hdeltaBound : ∀ k, ‖F xStar - ySeq k‖ ≤ deltaSeq k)
    (hdelta : Tendsto deltaSeq atTop (𝓝 0))
    (hratio : Tendsto (fun k ↦ deltaSeq k ^ 2 / lamSeq k) atTop (𝓝 0))
    (hmin : ∀ k, IsMinOn (tikhonovMapObj F N.regularizer (lamSeq k) (ySeq k)) Set.univ (xSeq k))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xLim : EuclideanSpace ℝ (Fin Dx)}
    (hxLim : Tendsto (xSeq ∘ φ) atTop (𝓝 xLim)) :
    IsDeepPriorSol F N.regularizer (F xStar) xLim :=
  Papers.arxiv_2409_16564.isDeepPriorSol_of_subseq_tendsto N.continuous_regularizer xStar
    hlamPos hlam hdeltaBound hdelta hratio hmin hφ hxLim

/-- Subsequential convergence of `NormalizingFlow`-regularized MAP minimizers to a deep-prior
solution under vanishing noise and coercive `N.regularizer`. -/
theorem thm_1_convergence {Dx : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (N : NormalizingFlow Dx) {F : EuclideanSpace ℝ (Fin Dx) →L[ℝ] Y}
    (hCoerc : IsCoercive N.regularizer) (xStar : EuclideanSpace ℝ (Fin Dx))
    {ySeq : ℕ → Y} {deltaSeq lamSeq : ℕ → ℝ} {xSeq : ℕ → EuclideanSpace ℝ (Fin Dx)}
    (hlamPos : ∀ k, 0 < lamSeq k) (hlam : Tendsto lamSeq atTop (𝓝 0))
    (hdeltaBound : ∀ k, ‖F xStar - ySeq k‖ ≤ deltaSeq k)
    (hdelta : Tendsto deltaSeq atTop (𝓝 0))
    (hratio : Tendsto (fun k ↦ deltaSeq k ^ 2 / lamSeq k) atTop (𝓝 0))
    (hmin : ∀ k, IsMinOn (tikhonovMapObj F N.regularizer (lamSeq k) (ySeq k)) Set.univ (xSeq k)) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xLim : EuclideanSpace ℝ (Fin Dx),
      Tendsto (xSeq ∘ φ) atTop (𝓝 xLim) ∧
        IsMinOn (tikhonovMapObj F N.regularizer 0 (F xStar)) Set.univ xLim ∧
        IsDeepPriorSol F N.regularizer (F xStar) xLim) ∧
      ∀ (ψ : ℕ → ℕ) (xLim : EuclideanSpace ℝ (Fin Dx)),
        StrictMono ψ → Tendsto (xSeq ∘ ψ) atTop (𝓝 xLim) →
          IsMinOn (tikhonovMapObj F N.regularizer 0 (F xStar)) Set.univ xLim ∧
          IsDeepPriorSol F N.regularizer (F xStar) xLim :=
  Papers.arxiv_2409_16564.thm_1_convergence N.continuous_regularizer hCoerc xStar hlamPos hlam
    hdeltaBound hdelta hratio hmin

/-- Existence and deep-prior optimality of accumulation points of regularizer-consistent minimizers
for a coercive `NormalizingFlow` regularizer. -/
theorem the_2_accumulation_deepPriorSol {Dx : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (N : NormalizingFlow Dx) {F : EuclideanSpace ℝ (Fin Dx) →L[ℝ] Y}
    (hCoerc : IsCoercive N.regularizer) {xStar : EuclideanSpace ℝ (Fin Dx)}
    (hDeep : IsDeepPriorSol F N.regularizer (F xStar) xStar) {ηSeq : ℕ → Y}
    (hη : Tendsto ηSeq atTop (𝓝 0)) {lamSeq : ℕ → ℝ} {xSeq : ℕ → EuclideanSpace ℝ (Fin Dx)}
    (hmin : ∀ k,
      IsMinOn (tikhonovMapObj F N.regularizer (lamSeq k) (F xStar + ηSeq k)) Set.univ (xSeq k))
    (hCons : ∀ k, N.regularizer (xSeq k) = N.regularizer xStar) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xLim : EuclideanSpace ℝ (Fin Dx),
        Tendsto (xSeq ∘ φ) atTop (𝓝 xLim)) ∧
      ∀ (ψ : ℕ → ℕ) (xLim : EuclideanSpace ℝ (Fin Dx)), StrictMono ψ →
        Tendsto (xSeq ∘ ψ) atTop (𝓝 xLim) → IsDeepPriorSol F N.regularizer (F xStar) xLim :=
  Papers.arxiv_2409_16564.the_2_accumulation_deepPriorSol
    N.continuous_regularizer hCoerc hDeep hη hmin hCons

/-- Asymptotic convergence `N.regularizer (xLam lam) → min N.regularizer` as `lam → +∞` for a
coercive `NormalizingFlow` regularizer. -/
theorem thm_monotonicity_of_R_tendsto_atTop {Dx : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (N : NormalizingFlow Dx) {F : EuclideanSpace ℝ (Fin Dx) →L[ℝ] Y}
    (hCoerc : IsCoercive N.regularizer) {y : Y} {xLam : ℝ → EuclideanSpace ℝ (Fin Dx)}
    (hmin : ∀ lam > 0, IsMinOn (tikhonovMapObj F N.regularizer lam y) Set.univ (xLam lam)) :
    ∃ xBar : EuclideanSpace ℝ (Fin Dx), IsMinOn N.regularizer Set.univ xBar ∧
      Tendsto (fun lam ↦ N.regularizer (xLam lam)) atTop (𝓝 (N.regularizer xBar)) :=
  Papers.arxiv_2409_16564.thm_monotonicity_of_R_tendsto_atTop
    N.continuous_regularizer hCoerc hmin

/-- Asymptotic convergence of `N.regularizer (xLam lam)` along `𝓝[>] 0` to the minimal-regularizer
least-squares value for a coercive `NormalizingFlow` regularizer. -/
theorem thm_monotonicity_of_R_tendsto_nhdsWithin_zero {Dx : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (N : NormalizingFlow Dx) {F : EuclideanSpace ℝ (Fin Dx) →L[ℝ] Y}
    (hCoerc : IsCoercive N.regularizer) {y : Y} {xLam : ℝ → EuclideanSpace ℝ (Fin Dx)}
    (hmin : ∀ lam > 0, IsMinOn (tikhonovMapObj F N.regularizer lam y) Set.univ (xLam lam)) :
    ∃ xUnder : EuclideanSpace ℝ (Fin Dx), IsMinOn (fun z ↦ ‖y - F z‖ ^ 2) Set.univ xUnder ∧
      IsMinOn N.regularizer
        {x : EuclideanSpace ℝ (Fin Dx) | IsMinOn (fun z ↦ ‖y - F z‖ ^ 2) Set.univ x} xUnder ∧
      Tendsto (fun lam ↦ N.regularizer (xLam lam)) (𝓝[>] 0) (𝓝 (N.regularizer xUnder)) :=
  Papers.arxiv_2409_16564.thm_monotonicity_of_R_tendsto_nhdsWithin_zero
    N.continuous_regularizer hCoerc hmin

/-- Strict finite-`λ` bracketing of `N.regularizer` around `N.regularizer xStar` under coercivity
and strict endpoint bounds. -/
theorem cor_exist_rx_strict {Dx : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (N : NormalizingFlow Dx) {F : EuclideanSpace ℝ (Fin Dx) →L[ℝ] Y}
    (hCoerc : IsCoercive N.regularizer) (xStar : EuclideanSpace ℝ (Fin Dx)) (η : Y)
    (hx₀ : ∃ x₀ : EuclideanSpace ℝ (Fin Dx), N.regularizer x₀ < N.regularizer xStar)
    (hLS : ∀ xEta : EuclideanSpace ℝ (Fin Dx),
      IsMinOn (fun x ↦ ‖F x - (F xStar + η)‖ ^ 2) Set.univ xEta →
        N.regularizer xStar < N.regularizer xEta) :
    ∃ lamUnder lamOver : ℝ, 0 < lamOver ∧ lamOver ≤ lamUnder ∧
      (∃ xUnder : EuclideanSpace ℝ (Fin Dx),
        IsMinOn (tikhonovMapObj F N.regularizer lamUnder (F xStar + η)) Set.univ xUnder ∧
        N.regularizer xUnder < N.regularizer xStar) ∧
      (∀ xUnder : EuclideanSpace ℝ (Fin Dx),
        IsMinOn (tikhonovMapObj F N.regularizer lamUnder (F xStar + η)) Set.univ xUnder →
        N.regularizer xUnder < N.regularizer xStar) ∧
      (∃ xOver : EuclideanSpace ℝ (Fin Dx),
        IsMinOn (tikhonovMapObj F N.regularizer lamOver (F xStar + η)) Set.univ xOver ∧
        N.regularizer xStar < N.regularizer xOver) ∧
      (∀ xOver : EuclideanSpace ℝ (Fin Dx),
        IsMinOn (tikhonovMapObj F N.regularizer lamOver (F xStar + η)) Set.univ xOver →
        N.regularizer xStar < N.regularizer xOver) :=
  Papers.arxiv_2409_16564.cor_exist_rx_strict N.continuous_regularizer hCoerc xStar η hx₀ hLS

/-- Strict finite-`λ` bracketing of `N.regularizer` with positivity `0 < N.regularizer xUnder`
under `NoiseAssumptions` and coercivity. -/
theorem cor_exist_rx {Dx : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (N : NormalizingFlow Dx) {F : EuclideanSpace ℝ (Fin Dx) →L[ℝ] Y}
    (hCoerc : IsCoercive N.regularizer) (xStar : EuclideanSpace ℝ (Fin Dx)) (η : Y)
    (hNoise : NoiseAssumptions F N.regularizer xStar η)
    (hx₀ : ∃ x₀ : EuclideanSpace ℝ (Fin Dx), N.regularizer x₀ < N.regularizer xStar)
    (hLS : ∀ xEta : EuclideanSpace ℝ (Fin Dx),
      IsMinOn (fun x ↦ ‖F x - (F xStar + η)‖ ^ 2) Set.univ xEta →
        N.regularizer xStar < N.regularizer xEta) :
    ∃ lamUnder lamOver : ℝ, 0 < lamOver ∧ lamOver ≤ lamUnder ∧
      (∃ xUnder : EuclideanSpace ℝ (Fin Dx),
        IsMinOn (tikhonovMapObj F N.regularizer lamUnder (F xStar + η)) Set.univ xUnder ∧
        0 < N.regularizer xUnder ∧ N.regularizer xUnder < N.regularizer xStar) ∧
      (∀ xUnder : EuclideanSpace ℝ (Fin Dx),
        IsMinOn (tikhonovMapObj F N.regularizer lamUnder (F xStar + η)) Set.univ xUnder →
        0 < N.regularizer xUnder ∧ N.regularizer xUnder < N.regularizer xStar) ∧
      (∃ xOver : EuclideanSpace ℝ (Fin Dx),
        IsMinOn (tikhonovMapObj F N.regularizer lamOver (F xStar + η)) Set.univ xOver ∧
        N.regularizer xStar < N.regularizer xOver) ∧
      (∀ xOver : EuclideanSpace ℝ (Fin Dx),
        IsMinOn (tikhonovMapObj F N.regularizer lamOver (F xStar + η)) Set.univ xOver →
        N.regularizer xStar < N.regularizer xOver) :=
  Papers.arxiv_2409_16564.cor_exist_rx N.continuous_regularizer hCoerc xStar η hNoise hx₀ hLS

/-- Unconditional upper hemicontinuity of compact argmin sets wrt `lam` for any `NormalizingFlow`.
-/
theorem thm_continuous_lambda_upper_hemicont {Dx : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (N : NormalizingFlow Dx) {F : EuclideanSpace ℝ (Fin Dx) →L[ℝ] Y}
    {Ω : Set (EuclideanSpace ℝ (Fin Dx))} (hΩ : IsCompact Ω) (hΩne : Ω.Nonempty)
    (lam : ℝ) (y : Y) :
    ∀ ε > 0, ∃ δ > 0, ∀ lamBar : ℝ, |lamBar - lam| < δ → ∀ xBar ∈ Ω,
      IsMinOn (tikhonovMapObj F N.regularizer lamBar y) Ω xBar →
        ∃ xLam ∈ Ω, IsMinOn (tikhonovMapObj F N.regularizer lam y) Ω xLam ∧ ‖xBar - xLam‖ < ε :=
  Papers.arxiv_2409_16564.thm_continuous_lambda_upper_hemicont
    N.continuous_regularizer hΩ hΩne lam y

/-- Unconditional continuity at a unique compact minimizer wrt `lam` for any `NormalizingFlow`. -/
theorem thm_continuous_lambda_of_unique {Dx : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (N : NormalizingFlow Dx) {F : EuclideanSpace ℝ (Fin Dx) →L[ℝ] Y}
    {Ω : Set (EuclideanSpace ℝ (Fin Dx))} (hΩ : IsCompact Ω) (lam : ℝ) (y : Y)
    {xLam : EuclideanSpace ℝ (Fin Dx)} (hxLamMem : xLam ∈ Ω)
    (hxLamMin : IsMinOn (tikhonovMapObj F N.regularizer lam y) Ω xLam)
    (hxLamUniq : ∀ x' ∈ Ω, IsMinOn (tikhonovMapObj F N.regularizer lam y) Ω x' → x' = xLam) :
    ∀ ε > 0, ∃ δ > 0, ∀ lamBar : ℝ, |lamBar - lam| < δ → ∀ xBar ∈ Ω,
      IsMinOn (tikhonovMapObj F N.regularizer lamBar y) Ω xBar → ‖xBar - xLam‖ < ε :=
  Papers.arxiv_2409_16564.thm_continuous_lambda_of_unique
    N.continuous_regularizer hΩ lam y hxLamMem hxLamMin hxLamUniq

/-- Existence of regularizer-consistent parameters on a compact domain `Ω` containing `xBar` and
`xUnder` for any `NormalizingFlow`. -/
theorem thm_exist_rx_lambda {Dx : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (N : NormalizingFlow Dx) {F : EuclideanSpace ℝ (Fin Dx) →L[ℝ] Y}
    {Ω : Set (EuclideanSpace ℝ (Fin Dx))} (hΩ : IsCompact Ω)
    (xStar : EuclideanSpace ℝ (Fin Dx)) (η : Y)
    (hNoise : NoiseAssumptions F N.regularizer xStar η)
    {xBar xUnder : EuclideanSpace ℝ (Fin Dx)}
    (hxBarMem : xBar ∈ Ω) (hxBarMin : IsMinOn N.regularizer Set.univ xBar)
    (hxUnderMem : xUnder ∈ Ω)
    (hxUnderMin : IsMinOn (fun z ↦ ‖F z - (F xStar + η)‖ ^ 2) Set.univ xUnder)
    (hx₀ : ∃ x₀ : EuclideanSpace ℝ (Fin Dx), N.regularizer x₀ < N.regularizer xStar)
    (hLS : ∀ xEta : EuclideanSpace ℝ (Fin Dx),
      IsMinOn (fun x ↦ ‖F x - (F xStar + η)‖ ^ 2) Set.univ xEta →
        N.regularizer xStar < N.regularizer xEta) :
    let yEta := F xStar + η
    let l := sSup {lam : ℝ | 0 < lam ∧ ∀ x ∈ Ω,
      IsMinOn (tikhonovMapObj F N.regularizer lam yEta) Ω x → N.regularizer xStar < N.regularizer x}
    let u := sInf {lam : ℝ | 0 < lam ∧ ∀ x ∈ Ω,
      IsMinOn (tikhonovMapObj F N.regularizer lam yEta) Ω x → N.regularizer x < N.regularizer xStar}
    0 < l ∧ l ≤ u ∧
      (l < u → ∀ lam ∈ Set.Ioo l u, ∀ xLam ∈ Ω,
        IsMinOn (tikhonovMapObj F N.regularizer lam yEta) Ω xLam →
          N.regularizer xLam = N.regularizer xStar ∧ 0 < N.regularizer xLam) ∧
      (l = u →
        (∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, IsMinOn (tikhonovMapObj F N.regularizer l yEta) Ω x₁ →
          IsMinOn (tikhonovMapObj F N.regularizer l yEta) Ω x₂ →
          N.regularizer x₁ = N.regularizer x₂) →
        ∀ xLam ∈ Ω, IsMinOn (tikhonovMapObj F N.regularizer l yEta) Ω xLam →
          N.regularizer xLam = N.regularizer xStar ∧ 0 < N.regularizer xLam) ∧
      ((l = u → ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, IsMinOn (tikhonovMapObj F N.regularizer l yEta) Ω x₁ →
          IsMinOn (tikhonovMapObj F N.regularizer l yEta) Ω x₂ →
          N.regularizer x₁ = N.regularizer x₂) →
        ∃ lam > 0, (∃ xLam ∈ Ω, IsMinOn (tikhonovMapObj F N.regularizer lam yEta) Ω xLam ∧
            N.regularizer xLam = N.regularizer xStar ∧ 0 < N.regularizer xLam) ∧
          ∀ xLam ∈ Ω, IsMinOn (tikhonovMapObj F N.regularizer lam yEta) Ω xLam →
            N.regularizer xLam = N.regularizer xStar) :=
  Papers.arxiv_2409_16564.thm_exist_rx_lambda N.continuous_regularizer hΩ xStar η hNoise
    hxBarMem hxBarMin hxUnderMem hxUnderMin hx₀ hLS

/-- Unique-minimizer corollary of `NormalizingFlow.thm_exist_rx_lambda` on compact `Ω`. -/
theorem thm_exist_rx_lambda_of_unique {Dx : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (N : NormalizingFlow Dx) {F : EuclideanSpace ℝ (Fin Dx) →L[ℝ] Y}
    {Ω : Set (EuclideanSpace ℝ (Fin Dx))} (hΩ : IsCompact Ω)
    (xStar : EuclideanSpace ℝ (Fin Dx)) (η : Y)
    (hNoise : NoiseAssumptions F N.regularizer xStar η)
    {xBar xUnder : EuclideanSpace ℝ (Fin Dx)}
    (hxBarMem : xBar ∈ Ω) (hxBarMin : IsMinOn N.regularizer Set.univ xBar)
    (hxUnderMem : xUnder ∈ Ω)
    (hxUnderMin : IsMinOn (fun z ↦ ‖F z - (F xStar + η)‖ ^ 2) Set.univ xUnder)
    (hx₀ : ∃ x₀ : EuclideanSpace ℝ (Fin Dx), N.regularizer x₀ < N.regularizer xStar)
    (hLS : ∀ xEta : EuclideanSpace ℝ (Fin Dx),
      IsMinOn (fun x ↦ ‖F x - (F xStar + η)‖ ^ 2) Set.univ xEta →
        N.regularizer xStar < N.regularizer xEta)
    (hUniq : ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω,
      IsMinOn (tikhonovMapObj F N.regularizer
        (sSup {lam : ℝ | 0 < lam ∧ ∀ x ∈ Ω,
          IsMinOn (tikhonovMapObj F N.regularizer lam (F xStar + η)) Ω x →
            N.regularizer xStar < N.regularizer x}) (F xStar + η)) Ω x₁ →
      IsMinOn (tikhonovMapObj F N.regularizer
        (sSup {lam : ℝ | 0 < lam ∧ ∀ x ∈ Ω,
          IsMinOn (tikhonovMapObj F N.regularizer lam (F xStar + η)) Ω x →
            N.regularizer xStar < N.regularizer x}) (F xStar + η)) Ω x₂ →
      x₁ = x₂) :
    ∃ lam > 0, (∃ xLam ∈ Ω, IsMinOn (tikhonovMapObj F N.regularizer lam (F xStar + η)) Ω xLam ∧
        N.regularizer xLam = N.regularizer xStar ∧ 0 < N.regularizer xLam) ∧
      ∀ xLam ∈ Ω, IsMinOn (tikhonovMapObj F N.regularizer lam (F xStar + η)) Ω xLam →
        N.regularizer xLam = N.regularizer xStar :=
  Papers.arxiv_2409_16564.thm_exist_rx_lambda_of_unique N.continuous_regularizer hΩ xStar η
    hNoise hxBarMem hxBarMin hxUnderMem hxUnderMin hx₀ hLS hUniq

/-- Closed-ball existence of regularizer-consistent parameters from coercivity and strict
`NoiseAssumptions` for a `NormalizingFlow`. -/
theorem thm_exist_rx_lambda_of_strict_noiseAssumptions {Dx : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (N : NormalizingFlow Dx)
    {F : EuclideanSpace ℝ (Fin Dx) →L[ℝ] Y} (hCoerc : IsCoercive N.regularizer)
    (xStar : EuclideanSpace ℝ (Fin Dx)) (η : Y)
    (hNoise : NoiseAssumptions F N.regularizer xStar η)
    (hx₀ : ∃ x₀ : EuclideanSpace ℝ (Fin Dx), N.regularizer x₀ < N.regularizer xStar)
    (hLS : ∀ xEta : EuclideanSpace ℝ (Fin Dx),
      IsMinOn (fun x ↦ ‖F x - (F xStar + η)‖ ^ 2) Set.univ xEta →
        N.regularizer xStar < N.regularizer xEta) :
    ∃ M > 0,
      let Ω := closedBall (0 : EuclideanSpace ℝ (Fin Dx)) M
      let yEta := F xStar + η
      let l := sSup {lam : ℝ | 0 < lam ∧ ∀ x ∈ Ω,
        IsMinOn (tikhonovMapObj F N.regularizer lam yEta) Ω x →
          N.regularizer xStar < N.regularizer x}
      let u := sInf {lam : ℝ | 0 < lam ∧ ∀ x ∈ Ω,
        IsMinOn (tikhonovMapObj F N.regularizer lam yEta) Ω x →
          N.regularizer x < N.regularizer xStar}
      IsCompact Ω ∧ Ω.Nonempty ∧ xStar ∈ Ω ∧
        (∃ xBar ∈ Ω, IsMinOn N.regularizer Set.univ xBar ∧ 0 < N.regularizer xBar) ∧
        (∃ xUnder ∈ Ω, IsMinOn (fun z ↦ ‖F z - yEta‖ ^ 2) Set.univ xUnder ∧
          IsMinOn N.regularizer
            {z : EuclideanSpace ℝ (Fin Dx) | IsMinOn (fun w ↦ ‖F w - yEta‖ ^ 2) Set.univ z}
            xUnder) ∧
        0 < l ∧ l ≤ u ∧
        ((l = u → ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, IsMinOn (tikhonovMapObj F N.regularizer l yEta) Ω x₁ →
            IsMinOn (tikhonovMapObj F N.regularizer l yEta) Ω x₂ →
            N.regularizer x₁ = N.regularizer x₂) →
          ∃ lam > 0, (∃ xLam ∈ Ω, IsMinOn (tikhonovMapObj F N.regularizer lam yEta) Ω xLam ∧
              N.regularizer xLam = N.regularizer xStar ∧ 0 < N.regularizer xLam) ∧
            ∀ xLam ∈ Ω, IsMinOn (tikhonovMapObj F N.regularizer lam yEta) Ω xLam →
              N.regularizer xLam = N.regularizer xStar) :=
  Papers.arxiv_2409_16564.thm_exist_rx_lambda_of_strict_noiseAssumptions
    N.continuous_regularizer hCoerc xStar η hNoise hx₀ hLS

end NormalizingFlow

/-! ### 2. Multi-Step Glow Flow Regularization (`GlowFlow`) -/

namespace GlowFlow

/-- Existence of a deep-prior solution to `F x = y` for a coercive `GlowFlow` regularizer with
continuous activation `act`. -/
theorem exists_isDeepPriorSol {halfC spatial : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (G : GlowFlow halfC spatial) {act : ℝ → ℝ} (hact : Continuous act)
    (F : EuclideanSpace ℝ (Fin (glowDim halfC spatial)) →L[ℝ] Y)
    (hCoerc : IsCoercive (G.regularizer hact)) {y : Y}
    (hy : ∃ x : EuclideanSpace ℝ (Fin (glowDim halfC spatial)), F x = y) :
    ∃ xPlus : EuclideanSpace ℝ (Fin (glowDim halfC spatial)),
      IsDeepPriorSol F (G.regularizer hact) y xPlus :=
  Papers.arxiv_2409_16564.exists_isDeepPriorSol F (G.continuous_regularizer hact) hCoerc hy

/-- Global minimizer existence for `tikhonovMapObj F (G.regularizer hact) lam y` under `0 < lam` and
coercive `G.regularizer hact`. -/
theorem thm_1_existence {halfC spatial : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (G : GlowFlow halfC spatial) {act : ℝ → ℝ} (hact : Continuous act)
    (F : EuclideanSpace ℝ (Fin (glowDim halfC spatial)) →L[ℝ] Y)
    (hCoerc : IsCoercive (G.regularizer hact)) (y : Y) {lam : ℝ} (hlam : 0 < lam) :
    ∃ x : EuclideanSpace ℝ (Fin (glowDim halfC spatial)),
      IsMinOn (tikhonovMapObj F (G.regularizer hact) lam y) Set.univ x :=
  Papers.arxiv_2409_16564.thm_1_existence F (G.continuous_regularizer hact) hCoerc y hlam

/-- Subsequential limit optimality of global minimizers for `G.regularizer hact` as `ySeq → y`. -/
theorem isMinOn_of_subseq_tendsto_tikhonovMapObj {halfC spatial : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (G : GlowFlow halfC spatial) {act : ℝ → ℝ}
    (hact : Continuous act) {F : EuclideanSpace ℝ (Fin (glowDim halfC spatial)) →L[ℝ] Y}
    {lam : ℝ} {ySeq : ℕ → Y} {y : Y} (hy : Tendsto ySeq atTop (𝓝 y))
    {xSeq : ℕ → EuclideanSpace ℝ (Fin (glowDim halfC spatial))}
    (hmin : ∀ k, IsMinOn (tikhonovMapObj F (G.regularizer hact) lam (ySeq k)) Set.univ (xSeq k))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {xLim : EuclideanSpace ℝ (Fin (glowDim halfC spatial))}
    (hx : Tendsto (xSeq ∘ φ) atTop (𝓝 xLim)) :
    IsMinOn (tikhonovMapObj F (G.regularizer hact) lam y) Set.univ xLim :=
  Papers.arxiv_2409_16564.isMinOn_of_subseq_tendsto_tikhonovMapObj
    (G.continuous_regularizer hact) hy hmin hφ hx

/-- Subsequential stability of global minimizers for a coercive `GlowFlow` regularizer under
`0 < lam` and `ySeq → y`. -/
theorem thm_1_stability {halfC spatial : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (G : GlowFlow halfC spatial) {act : ℝ → ℝ} (hact : Continuous act)
    {F : EuclideanSpace ℝ (Fin (glowDim halfC spatial)) →L[ℝ] Y}
    (hCoerc : IsCoercive (G.regularizer hact)) {lam : ℝ} (hlam : 0 < lam)
    {ySeq : ℕ → Y} {y : Y} (hy : Tendsto ySeq atTop (𝓝 y))
    {xSeq : ℕ → EuclideanSpace ℝ (Fin (glowDim halfC spatial))}
    (hmin : ∀ k, IsMinOn (tikhonovMapObj F (G.regularizer hact) lam (ySeq k)) Set.univ (xSeq k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xLim : EuclideanSpace ℝ (Fin (glowDim halfC spatial)),
      Tendsto (xSeq ∘ φ) atTop (𝓝 xLim) ∧
        IsMinOn (tikhonovMapObj F (G.regularizer hact) lam y) Set.univ xLim :=
  Papers.arxiv_2409_16564.thm_1_stability (G.continuous_regularizer hact) hCoerc hlam hy hmin

/-- Deep-prior optimality of any convergent subsequence limit of `GlowFlow`-regularized MAP
minimizers as noise and regularization weight vanish. -/
theorem isDeepPriorSol_of_subseq_tendsto {halfC spatial : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (G : GlowFlow halfC spatial) {act : ℝ → ℝ} (hact : Continuous act)
    {F : EuclideanSpace ℝ (Fin (glowDim halfC spatial)) →L[ℝ] Y}
    (xStar : EuclideanSpace ℝ (Fin (glowDim halfC spatial))) {ySeq : ℕ → Y}
    {deltaSeq lamSeq : ℕ → ℝ} {xSeq : ℕ → EuclideanSpace ℝ (Fin (glowDim halfC spatial))}
    (hlamPos : ∀ k, 0 < lamSeq k) (hlam : Tendsto lamSeq atTop (𝓝 0))
    (hdeltaBound : ∀ k, ‖F xStar - ySeq k‖ ≤ deltaSeq k)
    (hdelta : Tendsto deltaSeq atTop (𝓝 0))
    (hratio : Tendsto (fun k ↦ deltaSeq k ^ 2 / lamSeq k) atTop (𝓝 0))
    (hmin : ∀ k,
      IsMinOn (tikhonovMapObj F (G.regularizer hact) (lamSeq k) (ySeq k)) Set.univ (xSeq k))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {xLim : EuclideanSpace ℝ (Fin (glowDim halfC spatial))}
    (hxLim : Tendsto (xSeq ∘ φ) atTop (𝓝 xLim)) :
    IsDeepPriorSol F (G.regularizer hact) (F xStar) xLim :=
  Papers.arxiv_2409_16564.isDeepPriorSol_of_subseq_tendsto (G.continuous_regularizer hact)
    xStar hlamPos hlam hdeltaBound hdelta hratio hmin hφ hxLim

/-- Subsequential convergence of `GlowFlow`-regularized MAP minimizers to a deep-prior solution
under vanishing noise and coercive `G.regularizer hact`. -/
theorem thm_1_convergence {halfC spatial : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (G : GlowFlow halfC spatial) {act : ℝ → ℝ} (hact : Continuous act)
    {F : EuclideanSpace ℝ (Fin (glowDim halfC spatial)) →L[ℝ] Y}
    (hCoerc : IsCoercive (G.regularizer hact))
    (xStar : EuclideanSpace ℝ (Fin (glowDim halfC spatial))) {ySeq : ℕ → Y}
    {deltaSeq lamSeq : ℕ → ℝ} {xSeq : ℕ → EuclideanSpace ℝ (Fin (glowDim halfC spatial))}
    (hlamPos : ∀ k, 0 < lamSeq k) (hlam : Tendsto lamSeq atTop (𝓝 0))
    (hdeltaBound : ∀ k, ‖F xStar - ySeq k‖ ≤ deltaSeq k)
    (hdelta : Tendsto deltaSeq atTop (𝓝 0))
    (hratio : Tendsto (fun k ↦ deltaSeq k ^ 2 / lamSeq k) atTop (𝓝 0))
    (hmin : ∀ k,
      IsMinOn (tikhonovMapObj F (G.regularizer hact) (lamSeq k) (ySeq k)) Set.univ (xSeq k)) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xLim : EuclideanSpace ℝ (Fin (glowDim halfC spatial)),
      Tendsto (xSeq ∘ φ) atTop (𝓝 xLim) ∧
        IsMinOn (tikhonovMapObj F (G.regularizer hact) 0 (F xStar)) Set.univ xLim ∧
        IsDeepPriorSol F (G.regularizer hact) (F xStar) xLim) ∧
      ∀ (ψ : ℕ → ℕ) (xLim : EuclideanSpace ℝ (Fin (glowDim halfC spatial))),
        StrictMono ψ → Tendsto (xSeq ∘ ψ) atTop (𝓝 xLim) →
          IsMinOn (tikhonovMapObj F (G.regularizer hact) 0 (F xStar)) Set.univ xLim ∧
          IsDeepPriorSol F (G.regularizer hact) (F xStar) xLim :=
  Papers.arxiv_2409_16564.thm_1_convergence (G.continuous_regularizer hact) hCoerc xStar
    hlamPos hlam hdeltaBound hdelta hratio hmin

/-- Existence and deep-prior optimality of accumulation points of regularizer-consistent minimizers
for a coercive `GlowFlow` regularizer. -/
theorem the_2_accumulation_deepPriorSol {halfC spatial : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (G : GlowFlow halfC spatial) {act : ℝ → ℝ} (hact : Continuous act)
    {F : EuclideanSpace ℝ (Fin (glowDim halfC spatial)) →L[ℝ] Y}
    (hCoerc : IsCoercive (G.regularizer hact))
    {xStar : EuclideanSpace ℝ (Fin (glowDim halfC spatial))}
    (hDeep : IsDeepPriorSol F (G.regularizer hact) (F xStar) xStar) {ηSeq : ℕ → Y}
    (hη : Tendsto ηSeq atTop (𝓝 0)) {lamSeq : ℕ → ℝ}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin (glowDim halfC spatial))}
    (hmin : ∀ k,
      IsMinOn (tikhonovMapObj F (G.regularizer hact) (lamSeq k) (F xStar + ηSeq k))
        Set.univ (xSeq k))
    (hCons : ∀ k, G.regularizer hact (xSeq k) = G.regularizer hact xStar) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xLim : EuclideanSpace ℝ (Fin (glowDim halfC spatial)),
        Tendsto (xSeq ∘ φ) atTop (𝓝 xLim)) ∧
      ∀ (ψ : ℕ → ℕ) (xLim : EuclideanSpace ℝ (Fin (glowDim halfC spatial))), StrictMono ψ →
        Tendsto (xSeq ∘ ψ) atTop (𝓝 xLim) →
        IsDeepPriorSol F (G.regularizer hact) (F xStar) xLim :=
  Papers.arxiv_2409_16564.the_2_accumulation_deepPriorSol
    (G.continuous_regularizer hact) hCoerc hDeep hη hmin hCons

/-- Asymptotic convergence `G.regularizer hact (xLam lam) → min (G.regularizer hact)` as
`lam → +∞` for a coercive `GlowFlow` regularizer. -/
theorem thm_monotonicity_of_R_tendsto_atTop {halfC spatial : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (G : GlowFlow halfC spatial) {act : ℝ → ℝ} (hact : Continuous act)
    {F : EuclideanSpace ℝ (Fin (glowDim halfC spatial)) →L[ℝ] Y}
    (hCoerc : IsCoercive (G.regularizer hact)) {y : Y}
    {xLam : ℝ → EuclideanSpace ℝ (Fin (glowDim halfC spatial))}
    (hmin : ∀ lam > 0,
      IsMinOn (tikhonovMapObj F (G.regularizer hact) lam y) Set.univ (xLam lam)) :
    ∃ xBar : EuclideanSpace ℝ (Fin (glowDim halfC spatial)),
      IsMinOn (G.regularizer hact) Set.univ xBar ∧
        Tendsto (fun lam ↦ G.regularizer hact (xLam lam)) atTop (𝓝 (G.regularizer hact xBar)) :=
  Papers.arxiv_2409_16564.thm_monotonicity_of_R_tendsto_atTop
    (G.continuous_regularizer hact) hCoerc hmin

/-- Asymptotic convergence of `G.regularizer hact (xLam lam)` along `𝓝[>] 0` to the
minimal-regularizer least-squares value for a coercive `GlowFlow` regularizer. -/
theorem thm_monotonicity_of_R_tendsto_nhdsWithin_zero {halfC spatial : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (G : GlowFlow halfC spatial) {act : ℝ → ℝ}
    (hact : Continuous act) {F : EuclideanSpace ℝ (Fin (glowDim halfC spatial)) →L[ℝ] Y}
    (hCoerc : IsCoercive (G.regularizer hact)) {y : Y}
    {xLam : ℝ → EuclideanSpace ℝ (Fin (glowDim halfC spatial))}
    (hmin : ∀ lam > 0,
      IsMinOn (tikhonovMapObj F (G.regularizer hact) lam y) Set.univ (xLam lam)) :
    ∃ xUnder : EuclideanSpace ℝ (Fin (glowDim halfC spatial)),
      IsMinOn (fun z ↦ ‖y - F z‖ ^ 2) Set.univ xUnder ∧
      IsMinOn (G.regularizer hact)
        {x : EuclideanSpace ℝ (Fin (glowDim halfC spatial)) |
          IsMinOn (fun z ↦ ‖y - F z‖ ^ 2) Set.univ x} xUnder ∧
      Tendsto (fun lam ↦ G.regularizer hact (xLam lam)) (𝓝[>] 0)
        (𝓝 (G.regularizer hact xUnder)) :=
  Papers.arxiv_2409_16564.thm_monotonicity_of_R_tendsto_nhdsWithin_zero
    (G.continuous_regularizer hact) hCoerc hmin

/-- Strict finite-`λ` bracketing of `G.regularizer hact` around `G.regularizer hact xStar` under
coercivity and strict endpoint bounds. -/
theorem cor_exist_rx_strict {halfC spatial : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (G : GlowFlow halfC spatial) {act : ℝ → ℝ} (hact : Continuous act)
    {F : EuclideanSpace ℝ (Fin (glowDim halfC spatial)) →L[ℝ] Y}
    (hCoerc : IsCoercive (G.regularizer hact))
    (xStar : EuclideanSpace ℝ (Fin (glowDim halfC spatial))) (η : Y)
    (hx₀ : ∃ x₀ : EuclideanSpace ℝ (Fin (glowDim halfC spatial)),
      G.regularizer hact x₀ < G.regularizer hact xStar)
    (hLS : ∀ xEta : EuclideanSpace ℝ (Fin (glowDim halfC spatial)),
      IsMinOn (fun x ↦ ‖F x - (F xStar + η)‖ ^ 2) Set.univ xEta →
        G.regularizer hact xStar < G.regularizer hact xEta) :
    ∃ lamUnder lamOver : ℝ, 0 < lamOver ∧ lamOver ≤ lamUnder ∧
      (∃ xUnder : EuclideanSpace ℝ (Fin (glowDim halfC spatial)),
        IsMinOn (tikhonovMapObj F (G.regularizer hact) lamUnder (F xStar + η)) Set.univ xUnder ∧
        G.regularizer hact xUnder < G.regularizer hact xStar) ∧
      (∀ xUnder : EuclideanSpace ℝ (Fin (glowDim halfC spatial)),
        IsMinOn (tikhonovMapObj F (G.regularizer hact) lamUnder (F xStar + η)) Set.univ xUnder →
        G.regularizer hact xUnder < G.regularizer hact xStar) ∧
      (∃ xOver : EuclideanSpace ℝ (Fin (glowDim halfC spatial)),
        IsMinOn (tikhonovMapObj F (G.regularizer hact) lamOver (F xStar + η)) Set.univ xOver ∧
        G.regularizer hact xStar < G.regularizer hact xOver) ∧
      (∀ xOver : EuclideanSpace ℝ (Fin (glowDim halfC spatial)),
        IsMinOn (tikhonovMapObj F (G.regularizer hact) lamOver (F xStar + η)) Set.univ xOver →
        G.regularizer hact xStar < G.regularizer hact xOver) :=
  Papers.arxiv_2409_16564.cor_exist_rx_strict
    (G.continuous_regularizer hact) hCoerc xStar η hx₀ hLS

/-- Strict finite-`λ` bracketing of `G.regularizer hact` with positivity
`0 < G.regularizer hact xUnder` under `NoiseAssumptions` and coercivity. -/
theorem cor_exist_rx {halfC spatial : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (G : GlowFlow halfC spatial) {act : ℝ → ℝ} (hact : Continuous act)
    {F : EuclideanSpace ℝ (Fin (glowDim halfC spatial)) →L[ℝ] Y}
    (hCoerc : IsCoercive (G.regularizer hact))
    (xStar : EuclideanSpace ℝ (Fin (glowDim halfC spatial))) (η : Y)
    (hNoise : NoiseAssumptions F (G.regularizer hact) xStar η)
    (hx₀ : ∃ x₀ : EuclideanSpace ℝ (Fin (glowDim halfC spatial)),
      G.regularizer hact x₀ < G.regularizer hact xStar)
    (hLS : ∀ xEta : EuclideanSpace ℝ (Fin (glowDim halfC spatial)),
      IsMinOn (fun x ↦ ‖F x - (F xStar + η)‖ ^ 2) Set.univ xEta →
        G.regularizer hact xStar < G.regularizer hact xEta) :
    ∃ lamUnder lamOver : ℝ, 0 < lamOver ∧ lamOver ≤ lamUnder ∧
      (∃ xUnder : EuclideanSpace ℝ (Fin (glowDim halfC spatial)),
        IsMinOn (tikhonovMapObj F (G.regularizer hact) lamUnder (F xStar + η)) Set.univ xUnder ∧
        0 < G.regularizer hact xUnder ∧ G.regularizer hact xUnder < G.regularizer hact xStar) ∧
      (∀ xUnder : EuclideanSpace ℝ (Fin (glowDim halfC spatial)),
        IsMinOn (tikhonovMapObj F (G.regularizer hact) lamUnder (F xStar + η)) Set.univ xUnder →
        0 < G.regularizer hact xUnder ∧ G.regularizer hact xUnder < G.regularizer hact xStar) ∧
      (∃ xOver : EuclideanSpace ℝ (Fin (glowDim halfC spatial)),
        IsMinOn (tikhonovMapObj F (G.regularizer hact) lamOver (F xStar + η)) Set.univ xOver ∧
        G.regularizer hact xStar < G.regularizer hact xOver) ∧
      (∀ xOver : EuclideanSpace ℝ (Fin (glowDim halfC spatial)),
        IsMinOn (tikhonovMapObj F (G.regularizer hact) lamOver (F xStar + η)) Set.univ xOver →
        G.regularizer hact xStar < G.regularizer hact xOver) :=
  Papers.arxiv_2409_16564.cor_exist_rx
    (G.continuous_regularizer hact) hCoerc xStar η hNoise hx₀ hLS

/-- Unconditional upper hemicontinuity of compact argmin sets wrt `lam` for any `GlowFlow` with
continuous scalar activation `act`. -/
theorem thm_continuous_lambda_upper_hemicont {halfC spatial : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (G : GlowFlow halfC spatial) {act : ℝ → ℝ}
    (hact : Continuous act) {F : EuclideanSpace ℝ (Fin (glowDim halfC spatial)) →L[ℝ] Y}
    {Ω : Set (EuclideanSpace ℝ (Fin (glowDim halfC spatial)))} (hΩ : IsCompact Ω)
    (hΩne : Ω.Nonempty) (lam : ℝ) (y : Y) :
    ∀ ε > 0, ∃ δ > 0, ∀ lamBar : ℝ, |lamBar - lam| < δ → ∀ xBar ∈ Ω,
      IsMinOn (tikhonovMapObj F (G.regularizer hact) lamBar y) Ω xBar →
        ∃ xLam ∈ Ω,
          IsMinOn (tikhonovMapObj F (G.regularizer hact) lam y) Ω xLam ∧ ‖xBar - xLam‖ < ε :=
  Papers.arxiv_2409_16564.thm_continuous_lambda_upper_hemicont
    (G.continuous_regularizer hact) hΩ hΩne lam y

/-- Unconditional continuity at a unique compact minimizer wrt `lam` for any `GlowFlow` with
continuous scalar activation `act`. -/
theorem thm_continuous_lambda_of_unique {halfC spatial : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (G : GlowFlow halfC spatial) {act : ℝ → ℝ} (hact : Continuous act)
    {F : EuclideanSpace ℝ (Fin (glowDim halfC spatial)) →L[ℝ] Y}
    {Ω : Set (EuclideanSpace ℝ (Fin (glowDim halfC spatial)))} (hΩ : IsCompact Ω)
    (lam : ℝ) (y : Y) {xLam : EuclideanSpace ℝ (Fin (glowDim halfC spatial))}
    (hxLamMem : xLam ∈ Ω)
    (hxLamMin : IsMinOn (tikhonovMapObj F (G.regularizer hact) lam y) Ω xLam)
    (hxLamUniq : ∀ x' ∈ Ω,
      IsMinOn (tikhonovMapObj F (G.regularizer hact) lam y) Ω x' → x' = xLam) :
    ∀ ε > 0, ∃ δ > 0, ∀ lamBar : ℝ, |lamBar - lam| < δ → ∀ xBar ∈ Ω,
      IsMinOn (tikhonovMapObj F (G.regularizer hact) lamBar y) Ω xBar → ‖xBar - xLam‖ < ε :=
  Papers.arxiv_2409_16564.thm_continuous_lambda_of_unique
    (G.continuous_regularizer hact) hΩ lam y hxLamMem hxLamMin hxLamUniq

/-- Existence of regularizer-consistent parameters on a compact domain `Ω` containing `xBar` and
`xUnder` for any `GlowFlow` with continuous activation `act`. -/
theorem thm_exist_rx_lambda {halfC spatial : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (G : GlowFlow halfC spatial) {act : ℝ → ℝ} (hact : Continuous act)
    {F : EuclideanSpace ℝ (Fin (glowDim halfC spatial)) →L[ℝ] Y}
    {Ω : Set (EuclideanSpace ℝ (Fin (glowDim halfC spatial)))} (hΩ : IsCompact Ω)
    (xStar : EuclideanSpace ℝ (Fin (glowDim halfC spatial))) (η : Y)
    (hNoise : NoiseAssumptions F (G.regularizer hact) xStar η)
    {xBar xUnder : EuclideanSpace ℝ (Fin (glowDim halfC spatial))}
    (hxBarMem : xBar ∈ Ω) (hxBarMin : IsMinOn (G.regularizer hact) Set.univ xBar)
    (hxUnderMem : xUnder ∈ Ω)
    (hxUnderMin : IsMinOn (fun z ↦ ‖F z - (F xStar + η)‖ ^ 2) Set.univ xUnder)
    (hx₀ : ∃ x₀ : EuclideanSpace ℝ (Fin (glowDim halfC spatial)),
      G.regularizer hact x₀ < G.regularizer hact xStar)
    (hLS : ∀ xEta : EuclideanSpace ℝ (Fin (glowDim halfC spatial)),
      IsMinOn (fun x ↦ ‖F x - (F xStar + η)‖ ^ 2) Set.univ xEta →
        G.regularizer hact xStar < G.regularizer hact xEta) :
    let yEta := F xStar + η
    let l := sSup {lam : ℝ | 0 < lam ∧ ∀ x ∈ Ω,
      IsMinOn (tikhonovMapObj F (G.regularizer hact) lam yEta) Ω x →
        G.regularizer hact xStar < G.regularizer hact x}
    let u := sInf {lam : ℝ | 0 < lam ∧ ∀ x ∈ Ω,
      IsMinOn (tikhonovMapObj F (G.regularizer hact) lam yEta) Ω x →
        G.regularizer hact x < G.regularizer hact xStar}
    0 < l ∧ l ≤ u ∧
      (l < u → ∀ lam ∈ Set.Ioo l u, ∀ xLam ∈ Ω,
        IsMinOn (tikhonovMapObj F (G.regularizer hact) lam yEta) Ω xLam →
          G.regularizer hact xLam = G.regularizer hact xStar ∧ 0 < G.regularizer hact xLam) ∧
      (l = u →
        (∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, IsMinOn (tikhonovMapObj F (G.regularizer hact) l yEta) Ω x₁ →
          IsMinOn (tikhonovMapObj F (G.regularizer hact) l yEta) Ω x₂ →
          G.regularizer hact x₁ = G.regularizer hact x₂) →
        ∀ xLam ∈ Ω, IsMinOn (tikhonovMapObj F (G.regularizer hact) l yEta) Ω xLam →
          G.regularizer hact xLam = G.regularizer hact xStar ∧ 0 < G.regularizer hact xLam) ∧
      ((l = u → ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, IsMinOn (tikhonovMapObj F (G.regularizer hact) l yEta) Ω x₁ →
          IsMinOn (tikhonovMapObj F (G.regularizer hact) l yEta) Ω x₂ →
          G.regularizer hact x₁ = G.regularizer hact x₂) →
        ∃ lam > 0,
          (∃ xLam ∈ Ω, IsMinOn (tikhonovMapObj F (G.regularizer hact) lam yEta) Ω xLam ∧
            G.regularizer hact xLam = G.regularizer hact xStar ∧ 0 < G.regularizer hact xLam) ∧
          ∀ xLam ∈ Ω, IsMinOn (tikhonovMapObj F (G.regularizer hact) lam yEta) Ω xLam →
            G.regularizer hact xLam = G.regularizer hact xStar) :=
  Papers.arxiv_2409_16564.thm_exist_rx_lambda (G.continuous_regularizer hact) hΩ xStar η hNoise
    hxBarMem hxBarMin hxUnderMem hxUnderMin hx₀ hLS

/-- Unique-minimizer corollary of `GlowFlow.thm_exist_rx_lambda` on compact `Ω`. -/
theorem thm_exist_rx_lambda_of_unique {halfC spatial : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (G : GlowFlow halfC spatial) {act : ℝ → ℝ} (hact : Continuous act)
    {F : EuclideanSpace ℝ (Fin (glowDim halfC spatial)) →L[ℝ] Y}
    {Ω : Set (EuclideanSpace ℝ (Fin (glowDim halfC spatial)))} (hΩ : IsCompact Ω)
    (xStar : EuclideanSpace ℝ (Fin (glowDim halfC spatial))) (η : Y)
    (hNoise : NoiseAssumptions F (G.regularizer hact) xStar η)
    {xBar xUnder : EuclideanSpace ℝ (Fin (glowDim halfC spatial))}
    (hxBarMem : xBar ∈ Ω) (hxBarMin : IsMinOn (G.regularizer hact) Set.univ xBar)
    (hxUnderMem : xUnder ∈ Ω)
    (hxUnderMin : IsMinOn (fun z ↦ ‖F z - (F xStar + η)‖ ^ 2) Set.univ xUnder)
    (hx₀ : ∃ x₀ : EuclideanSpace ℝ (Fin (glowDim halfC spatial)),
      G.regularizer hact x₀ < G.regularizer hact xStar)
    (hLS : ∀ xEta : EuclideanSpace ℝ (Fin (glowDim halfC spatial)),
      IsMinOn (fun x ↦ ‖F x - (F xStar + η)‖ ^ 2) Set.univ xEta →
        G.regularizer hact xStar < G.regularizer hact xEta)
    (hUniq : ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω,
      IsMinOn (tikhonovMapObj F (G.regularizer hact)
        (sSup {lam : ℝ | 0 < lam ∧ ∀ x ∈ Ω,
          IsMinOn (tikhonovMapObj F (G.regularizer hact) lam (F xStar + η)) Ω x →
            G.regularizer hact xStar < G.regularizer hact x}) (F xStar + η)) Ω x₁ →
      IsMinOn (tikhonovMapObj F (G.regularizer hact)
        (sSup {lam : ℝ | 0 < lam ∧ ∀ x ∈ Ω,
          IsMinOn (tikhonovMapObj F (G.regularizer hact) lam (F xStar + η)) Ω x →
            G.regularizer hact xStar < G.regularizer hact x}) (F xStar + η)) Ω x₂ →
      x₁ = x₂) :
    ∃ lam > 0,
      (∃ xLam ∈ Ω, IsMinOn (tikhonovMapObj F (G.regularizer hact) lam (F xStar + η)) Ω xLam ∧
        G.regularizer hact xLam = G.regularizer hact xStar ∧ 0 < G.regularizer hact xLam) ∧
      ∀ xLam ∈ Ω, IsMinOn (tikhonovMapObj F (G.regularizer hact) lam (F xStar + η)) Ω xLam →
        G.regularizer hact xLam = G.regularizer hact xStar :=
  Papers.arxiv_2409_16564.thm_exist_rx_lambda_of_unique (G.continuous_regularizer hact) hΩ
    xStar η hNoise hxBarMem hxBarMin hxUnderMem hxUnderMin hx₀ hLS hUniq

/-- Closed-ball existence of regularizer-consistent parameters from coercivity and strict
`NoiseAssumptions` for a `GlowFlow` with continuous activation `act`. -/
theorem thm_exist_rx_lambda_of_strict_noiseAssumptions {halfC spatial : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (G : GlowFlow halfC spatial) {act : ℝ → ℝ}
    (hact : Continuous act) {F : EuclideanSpace ℝ (Fin (glowDim halfC spatial)) →L[ℝ] Y}
    (hCoerc : IsCoercive (G.regularizer hact))
    (xStar : EuclideanSpace ℝ (Fin (glowDim halfC spatial))) (η : Y)
    (hNoise : NoiseAssumptions F (G.regularizer hact) xStar η)
    (hx₀ : ∃ x₀ : EuclideanSpace ℝ (Fin (glowDim halfC spatial)),
      G.regularizer hact x₀ < G.regularizer hact xStar)
    (hLS : ∀ xEta : EuclideanSpace ℝ (Fin (glowDim halfC spatial)),
      IsMinOn (fun x ↦ ‖F x - (F xStar + η)‖ ^ 2) Set.univ xEta →
        G.regularizer hact xStar < G.regularizer hact xEta) :
    ∃ M > 0,
      let Ω := closedBall (0 : EuclideanSpace ℝ (Fin (glowDim halfC spatial))) M
      let yEta := F xStar + η
      let l := sSup {lam : ℝ | 0 < lam ∧ ∀ x ∈ Ω,
        IsMinOn (tikhonovMapObj F (G.regularizer hact) lam yEta) Ω x →
          G.regularizer hact xStar < G.regularizer hact x}
      let u := sInf {lam : ℝ | 0 < lam ∧ ∀ x ∈ Ω,
        IsMinOn (tikhonovMapObj F (G.regularizer hact) lam yEta) Ω x →
          G.regularizer hact x < G.regularizer hact xStar}
      IsCompact Ω ∧ Ω.Nonempty ∧ xStar ∈ Ω ∧
        (∃ xBar ∈ Ω, IsMinOn (G.regularizer hact) Set.univ xBar ∧ 0 < G.regularizer hact xBar) ∧
        (∃ xUnder ∈ Ω, IsMinOn (fun z ↦ ‖F z - yEta‖ ^ 2) Set.univ xUnder ∧
          IsMinOn (G.regularizer hact)
            {z : EuclideanSpace ℝ (Fin (glowDim halfC spatial)) |
              IsMinOn (fun w ↦ ‖F w - yEta‖ ^ 2) Set.univ z}
            xUnder) ∧
        0 < l ∧ l ≤ u ∧
        ((l = u → ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω,
            IsMinOn (tikhonovMapObj F (G.regularizer hact) l yEta) Ω x₁ →
            IsMinOn (tikhonovMapObj F (G.regularizer hact) l yEta) Ω x₂ →
            G.regularizer hact x₁ = G.regularizer hact x₂) →
          ∃ lam > 0,
            (∃ xLam ∈ Ω, IsMinOn (tikhonovMapObj F (G.regularizer hact) lam yEta) Ω xLam ∧
              G.regularizer hact xLam = G.regularizer hact xStar ∧ 0 < G.regularizer hact xLam) ∧
            ∀ xLam ∈ Ω, IsMinOn (tikhonovMapObj F (G.regularizer hact) lam yEta) Ω xLam →
              G.regularizer hact xLam = G.regularizer hact xStar) :=
  Papers.arxiv_2409_16564.thm_exist_rx_lambda_of_strict_noiseAssumptions
    (G.continuous_regularizer hact) hCoerc xStar η hNoise hx₀ hLS

end GlowFlow

end Papers.arxiv_2409_16564
