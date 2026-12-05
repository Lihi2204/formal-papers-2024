module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Hoi-To Wai, "Stochastic
   Optimization Schemes for Performative Prediction with Nonconvex Loss", arXiv:2405.17922,
   https://arxiv.org/abs/2405.17922. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Hellinger
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.Performative.Sensitivity
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.MeasureTheory.OptimalTransport.UnbalancedTransport
import PaperLib.Probability.Coupling.MaximalCoupling
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Performative Prediction with Nonconvex Loss: Definitions and Core Lemmas

Foundational definitions, standing assumptions, conditional-law disintegration helpers, and core
preparatory lemmas from Qiang Li and Hoi-To Wai, *"Stochastic Optimization Schemes for Performative
Prediction with Nonconvex Loss"* (`arXiv:2405.17922`).

## Main declarations

* `Papers.arxiv_2405_17922.decoupledRisk`, `Papers.arxiv_2405_17922.decoupledGrad`,
  `Papers.arxiv_2405_17922.performativeRisk`: decoupled performative risk $J(\theta_1; \theta_2)$,
  decoupled partial gradient $\nabla J(\theta_1; \theta_2)$, and performative risk $V(\theta)$.
* `Papers.arxiv_2405_17922.IsPerformativeStable`, `Papers.arxiv_2405_17922.IsDeltaSPS`,
  `Papers.arxiv_2405_17922.IsExactSPS`: performative stable (PS) and $\delta$-stationary
  performative stable ($\delta$-SPS) solutions, plus the strong-convexity SPS-to-PS equivalence.
* `Papers.arxiv_2405_17922.HasSmoothBoundedBelowLoss`,
  `Papers.arxiv_2405_17922.HasGradVarianceBound`,
  `Papers.arxiv_2405_17922.HasLipschitzLossInData`,
  `Papers.arxiv_2405_17922.IsTVSensitive`, `Papers.arxiv_2405_17922.HasBoundedLoss`,
  `Papers.arxiv_2405_17922.HasBoundedGrad`: Assumptions A1, A2, W2, C1, C2, and A3 (with W1
  represented directly via `Performative.IsEpsilonSensitive`).
* `Papers.arxiv_2405_17922.HasCondLaw`, `Papers.arxiv_2405_17922.condExp_disintegrate`,
  `Papers.arxiv_2405_17922.memLp_grad_of_condLaw`: filtration-conditional law predicate and
  Bochner/$L^2$ disintegration lemmas.
* `Papers.arxiv_2405_17922.condExp_one_step_descent` (Lemma 1),
  `Papers.arxiv_2405_17922.abs_decoupledRisk_sub_le_of_w1` (Lemma 2),
  `Papers.arxiv_2405_17922.abs_decoupledRisk_sub_le_of_tv` (Lemma 3),
  `Papers.arxiv_2405_17922.wassersteinEDist_le_diam_mul_tvDist`,
  `Papers.arxiv_2405_17922.diam_mul_tvDist_le_half_diam_mul_sqrt_chiSqDiv` (Remark L379).

## Source correspondence

Compiled source `main_noncvx.tex` (`arXiv:2405.17922`):
* Eq. `\eqref{p1}`, `\eqref{eq:def-decouple}`, `\eqref{eq:ps}`: `performativeRisk`,
  `decoupledRisk`, `decoupledGrad`, `IsPerformativeStable`.
* Definition `\label{def:sps}` (`\eqref{eq:deltasps}`) and Remark (L223): `IsDeltaSPS`,
  `IsExactSPS`, `isPerformativeStable_of_isExactSPS_of_strongConvex`.
* Assumptions A1, A2, W1,
  W2, C1, C2, A3.
* Lemma 1, Lemma 2, Lemma 3, and
  Remark (L358-383).

## Formalization Notes

None in the definitions or Lemmas 1–3; Theorem 2's erratum is addressed in `LazyDeployment.lean` and
`ErrataCounterexample.lean`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2405_17922

/-! ### Decoupled Risk, Performative Risk, and Stationary Performative Stability -/

section RiskAndSPS

variable {E Z : Type*} [MeasurableSpace Z]

/-- The **decoupled performative risk** $J(\theta_1; \theta_2) := \mathbb{E}_{Z \sim
\mathcal{D}(\theta_2)}[\ell(\theta_1; Z)]$. -/
@[expose] def decoupledRisk (D : E → Measure Z) (ℓ : E → Z → ℝ) (θ₁ θ₂ : E) : ℝ :=
  ∫ z, ℓ θ₁ z ∂(D θ₂)

/-- Definitional unfolding for `decoupledRisk`. -/
theorem decoupledRisk_def (D : E → Measure Z) (ℓ : E → Z → ℝ) (θ₁ θ₂ : E) :
    decoupledRisk D ℓ θ₁ θ₂ = ∫ z, ℓ θ₁ z ∂(D θ₂) := rfl

/-- The **performative risk** $V(\theta) := \mathbb{E}_{Z \sim \mathcal{D}(\theta)}
[\ell(\theta; Z)]$. -/
@[expose] def performativeRisk (D : E → Measure Z) (ℓ : E → Z → ℝ) (θ : E) : ℝ :=
  decoupledRisk D ℓ θ θ

/-- Definitional unfolding for `performativeRisk`. -/
theorem performativeRisk_def (D : E → Measure Z) (ℓ : E → Z → ℝ) (θ : E) :
    performativeRisk D ℓ θ = ∫ z, ℓ θ z ∂(D θ) := rfl

/-- Relation $V(\theta) = J(\theta; \theta)$. -/
@[simp, grind =]
theorem performativeRisk_eq_decoupledRisk (D : E → Measure Z) (ℓ : E → Z → ℝ) (θ : E) :
    performativeRisk D ℓ θ = decoupledRisk D ℓ θ θ := rfl

/-- A parameter $\theta_{\mathrm{PS}}$ is **performative stable (PS)** if it minimizes the
decoupled risk $J(\cdot; \theta_{\mathrm{PS}})$ over the parameter space. -/
@[expose] def IsPerformativeStable (D : E → Measure Z) (ℓ : E → Z → ℝ) (θ : E) : Prop :=
  IsMinOn (fun θ' ↦ decoupledRisk D ℓ θ' θ) univ θ

/-- Definitional unfolding for `IsPerformativeStable`. -/
theorem isPerformativeStable_def (D : E → Measure Z) (ℓ : E → Z → ℝ) (θ : E) :
    IsPerformativeStable D ℓ θ = IsMinOn (fun θ' ↦ decoupledRisk D ℓ θ' θ) univ θ := rfl

/-- Characterization of `IsPerformativeStable`. -/
@[simp, grind =]
theorem isPerformativeStable_iff {D : E → Measure Z} {ℓ : E → Z → ℝ} {θ : E} :
    IsPerformativeStable D ℓ θ ↔ IsMinOn (fun θ' ↦ decoupledRisk D ℓ θ' θ) univ θ :=
  Iff.rfl

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **decoupled partial gradient** $\nabla J(\theta_1; \theta_2) := \mathbb{E}_{Z \sim
\mathcal{D}(\theta_2)}[\nabla \ell(\theta_1; Z)]$. -/
@[expose] def decoupledGrad (D : E → Measure Z) (gradℓ : E → Z → E) (θ₁ θ₂ : E) : E :=
  ∫ z, gradℓ θ₁ z ∂(D θ₂)

/-- Definitional unfolding for `decoupledGrad`. -/
theorem decoupledGrad_def (D : E → Measure Z) (gradℓ : E → Z → E) (θ₁ θ₂ : E) :
    decoupledGrad D gradℓ θ₁ θ₂ = ∫ z, gradℓ θ₁ z ∂(D θ₂) := rfl

/-- **$\delta$-stationary performative stable ($\delta$-SPS) solution** (Definition 1): $\delta
\ge 0$ and $\|\nabla J(\theta^\star; \theta^\star)\|^2 \le \delta$. -/
@[expose] def IsDeltaSPS (D : E → Measure Z) (gradℓ : E → Z → E) (δ : ℝ) (θ : E) : Prop :=
  0 ≤ δ ∧ ‖decoupledGrad D gradℓ θ θ‖ ^ 2 ≤ δ

/-- Definitional unfolding for `IsDeltaSPS`. -/
theorem isDeltaSPS_def (D : E → Measure Z) (gradℓ : E → Z → E) (δ : ℝ) (θ : E) :
    IsDeltaSPS D gradℓ δ θ = (0 ≤ δ ∧ ‖decoupledGrad D gradℓ θ θ‖ ^ 2 ≤ δ) := rfl

/-- Characterization of `IsDeltaSPS`. -/
@[simp, grind =]
theorem isDeltaSPS_iff {D : E → Measure Z} {gradℓ : E → Z → E} {δ : ℝ} {θ : E} :
    IsDeltaSPS D gradℓ δ θ ↔ 0 ≤ δ ∧ ‖decoupledGrad D gradℓ θ θ‖ ^ 2 ≤ δ :=
  Iff.rfl

/-- An **exact SPS solution** corresponds to `IsDeltaSPS` with $\delta = 0$. -/
@[expose] def IsExactSPS (D : E → Measure Z) (gradℓ : E → Z → E) (θ : E) : Prop :=
  IsDeltaSPS D gradℓ 0 θ

/-- Definitional unfolding for `IsExactSPS`. -/
theorem isExactSPS_def (D : E → Measure Z) (gradℓ : E → Z → E) (θ : E) :
    IsExactSPS D gradℓ θ = IsDeltaSPS D gradℓ 0 θ := rfl

/-- An exact SPS solution satisfies $\nabla J(\theta; \theta) = 0$. -/
@[simp, grind =]
theorem isExactSPS_iff {D : E → Measure Z} {gradℓ : E → Z → E} {θ : E} :
    IsExactSPS D gradℓ θ ↔ decoupledGrad D gradℓ θ θ = 0 := by
  simp [IsExactSPS, IsDeltaSPS]

end RiskAndSPS

section StronglyConvexPS

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Z]

/-- **SPS implies PS under strong convexity** (Remark after Definition 1, L223): if $\ell(\cdot; z)$
is $\mu$-strongly convex ($\mu \ge 0$) for every $z$, $J(\cdot; \theta^\star)$ has Fréchet gradient
$\nabla J(\cdot; \theta^\star)$ at $\theta^\star$, and $\theta^\star$ is exact SPS, then
$\theta^\star$ is performative stable (and for $\mu > 0$ is the unique minimizer of
$J(\cdot; \theta^\star)$). -/
theorem isPerformativeStable_of_isExactSPS_of_strongConvex {D : E → Measure Z}
    [∀ θ, IsProbabilityMeasure (D θ)] {ℓ : E → Z → ℝ} {gradℓ : E → Z → E} {μ : ℝ} {θStar : E}
    (hμ : 0 ≤ μ) (hconv : ∀ z : Z, StrongConvexOn univ μ (fun θ ↦ ℓ θ z))
    (hint : ∀ θ : E, Integrable (ℓ θ) (D θStar))
    (hfderiv : HasFDerivAt (fun θ ↦ decoupledRisk D ℓ θ θStar)
      (innerSL ℝ (decoupledGrad D gradℓ θStar θStar)) θStar)
    (hsps : IsExactSPS D gradℓ θStar) :
    IsPerformativeStable D ℓ θStar ∧
      (0 < μ → ∀ θ' : E, IsMinOn (fun θ ↦ decoupledRisk D ℓ θ θStar) univ θ' → θ' = θStar) := by
  have hJconv : StrongConvexOn univ μ (fun θ ↦ decoupledRisk D ℓ θ θStar) :=
    Performative.strongConvexOn_integral convex_univ hconv (fun θ _ ↦ hint θ)
  have hsps0 : decoupledGrad D gradℓ θStar θStar = 0 := isExactSPS_iff.mp hsps
  have hopt : Performative.IsFirstOrderOptimalOn univ (fun _ ↦ decoupledGrad D gradℓ θStar θStar)
      θStar := by
    refine ⟨mem_univ _, fun y _ ↦ ?_⟩
    rw [hsps0, inner_zero_left]
  have hmin : IsMinOn (fun θ ↦ decoupledRisk D ℓ θ θStar) univ θStar :=
    Performative.isMinOn_of_isFirstOrderOptimalOn hμ hJconv hfderiv hopt
  refine ⟨isPerformativeStable_iff.mpr hmin, fun hμpos θ' hmin' ↦ ?_⟩
  exact Performative.eq_of_isMinOn_of_strongConvexOn hμpos hJconv (mem_univ θ') (mem_univ θStar)
    hmin' hmin

end StronglyConvexPS

/-! ### Problem Assumptions (A1, A2, W2, C1, C2, A3) -/

section Assumptions

/-- **Assumption A1**: for every $z \in \mathsf{Z}$, $\ell(\cdot; z)$
has $L$-Lipschitz Fréchet gradient $\nabla \ell(\cdot; z)$ ($L \ge 0$), and $\ell(\theta; z) \ge
\ell^\star$ uniformly in $(\theta, z)$. -/
@[expose] def HasSmoothBoundedBelowLoss {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ℓ : E → Z → ℝ) (gradℓ : E → Z → E) (L lStar : ℝ) : Prop :=
  (∀ z : Z, TauCeti.HasLipschitzGrad L (fun θ ↦ ℓ θ z) (fun θ ↦ gradℓ θ z)) ∧
    (∀ θ : E, ∀ z : Z, lStar ≤ ℓ θ z)

/-- Characterization of `HasSmoothBoundedBelowLoss`. -/
@[simp, grind =]
theorem hasSmoothBoundedBelowLoss_iff {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ℓ : E → Z → ℝ} {gradℓ : E → Z → E} {L lStar : ℝ} :
    HasSmoothBoundedBelowLoss ℓ gradℓ L lStar ↔
      (∀ z : Z, TauCeti.HasLipschitzGrad L (fun θ ↦ ℓ θ z) (fun θ ↦ gradℓ θ z)) ∧
        (∀ θ : E, ∀ z : Z, lStar ≤ ℓ θ z) :=
  Iff.rfl

/-- **Assumption A2**: $\sigma_0, \sigma_1 \ge 0$, and for every
$\theta_1, \theta_2$, $\nabla \ell(\theta_1; \cdot) \in L^2(\mathcal{D}(\theta_2))$ with
$\mathbb{E}_{Z \sim \mathcal{D}(\theta_2)}[\|\nabla \ell(\theta_1; Z) - \nabla J(\theta_1;
\theta_2)\|^2] \le \sigma_0^2 + \sigma_1^2 \|\nabla J(\theta_1; \theta_2)\|^2$. -/
@[expose] def HasGradVarianceBound {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Z] (D : E → Measure Z) (gradℓ : E → Z → E) (σ₀ σ₁ : ℝ) : Prop :=
  0 ≤ σ₀ ∧ 0 ≤ σ₁ ∧
    ∀ θ₁ θ₂ : E, MemLp (fun z ↦ gradℓ θ₁ z) 2 (D θ₂) ∧
      ∫ z, ‖gradℓ θ₁ z - decoupledGrad D gradℓ θ₁ θ₂‖ ^ 2 ∂(D θ₂) ≤
        σ₀ ^ 2 + σ₁ ^ 2 * ‖decoupledGrad D gradℓ θ₁ θ₂‖ ^ 2

/-- Characterization of `HasGradVarianceBound`. -/
@[simp, grind =]
theorem hasGradVarianceBound_iff {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Z] {D : E → Measure Z} {gradℓ : E → Z → E} {σ₀ σ₁ : ℝ} :
    HasGradVarianceBound D gradℓ σ₀ σ₁ ↔
      0 ≤ σ₀ ∧ 0 ≤ σ₁ ∧
        ∀ θ₁ θ₂ : E, MemLp (fun z ↦ gradℓ θ₁ z) 2 (D θ₂) ∧
          ∫ z, ‖gradℓ θ₁ z - decoupledGrad D gradℓ θ₁ θ₂‖ ^ 2 ∂(D θ₂) ≤
            σ₀ ^ 2 + σ₁ ^ 2 * ‖decoupledGrad D gradℓ θ₁ θ₂‖ ^ 2 :=
  Iff.rfl

/-- **Assumption W2**: $0 \le L_0$ and $|\ell(\theta; z) -
\ell(\theta; z')| \le L_0 \, \mathrm{dist}(z, z')$ for all $\theta, z, z'$. -/
@[expose] def HasLipschitzLossInData {E Z : Type*} [PseudoMetricSpace Z]
    (ℓ : E → Z → ℝ) (L₀ : ℝ) : Prop :=
  0 ≤ L₀ ∧ ∀ θ : E, ∀ z z' : Z, |ℓ θ z - ℓ θ z'| ≤ L₀ * dist z z'

/-- Characterization of `HasLipschitzLossInData`. -/
@[simp, grind =]
theorem hasLipschitzLossInData_iff {E Z : Type*} [PseudoMetricSpace Z] {ℓ : E → Z → ℝ}
    {L₀ : ℝ} :
    HasLipschitzLossInData ℓ L₀ ↔
      0 ≤ L₀ ∧ ∀ θ : E, ∀ z z' : Z, |ℓ θ z - ℓ θ z'| ≤ L₀ * dist z z' :=
  Iff.rfl

/-- **Assumption C1**: $\varepsilon$-sensitivity with respect to total
variation distance $\delta_{\mathrm{TV}}(\mu, \nu) = \frac{1}{2}\mathrm{tvDist}(\mu, \nu)$. -/
@[expose] def IsTVSensitive {E Z : Type*} [PseudoMetricSpace E] [MeasurableSpace Z]
    (D : E → Measure Z) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ θ₁ θ₂ : E, tvDist (D θ₁) (D θ₂) / 2 ≤ ε * dist θ₁ θ₂

/-- Characterization of `IsTVSensitive`. -/
@[simp, grind =]
theorem isTVSensitive_iff {E Z : Type*} [PseudoMetricSpace E] [MeasurableSpace Z]
    {D : E → Measure Z} {ε : ℝ} :
    IsTVSensitive D ε ↔ 0 ≤ ε ∧ ∀ θ₁ θ₂ : E, tvDist (D θ₁) (D θ₂) / 2 ≤ ε * dist θ₁ θ₂ :=
  Iff.rfl

/-- **Assumption C2**: uniform boundedness $|\ell(\theta; z)| \le
\ell_{\max}$ with $0 \le \ell_{\max}$. -/
@[expose] def HasBoundedLoss {E Z : Type*} (ℓ : E → Z → ℝ) (lMax : ℝ) : Prop :=
  0 ≤ lMax ∧ ∀ θ : E, ∀ z : Z, |ℓ θ z| ≤ lMax

/-- Characterization of `HasBoundedLoss`. -/
@[simp, grind =]
theorem hasBoundedLoss_iff {E Z : Type*} {ℓ : E → Z → ℝ} {lMax : ℝ} :
    HasBoundedLoss ℓ lMax ↔ 0 ≤ lMax ∧ ∀ θ : E, ∀ z : Z, |ℓ θ z| ≤ lMax :=
  Iff.rfl

/-- **Assumption A3**: uniform boundedness $\|\nabla \ell(\theta; z)\| \le
G$ with $0 \le G$. -/
@[expose] def HasBoundedGrad {E Z : Type*} [NormedAddCommGroup E]
    (gradℓ : E → Z → E) (G : ℝ) : Prop :=
  0 ≤ G ∧ ∀ θ : E, ∀ z : Z, ‖gradℓ θ z‖ ≤ G

/-- Characterization of `HasBoundedGrad`. -/
@[simp, grind =]
theorem hasBoundedGrad_iff {E Z : Type*} [NormedAddCommGroup E] {gradℓ : E → Z → E} {G : ℝ} :
    HasBoundedGrad gradℓ G ↔ 0 ≤ G ∧ ∀ θ : E, ∀ z : Z, ‖gradℓ θ z‖ ≤ G :=
  Iff.rfl

end Assumptions

/-! ### Basic Bounds Under A1 and A2 -/

section SmoothAndVarianceLemmas

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Z]

omit [MeasurableSpace Z] in
/-- Under A1, $\|\nabla \ell(\theta; z)\|^2 \le 2 L (\ell(\theta; z) - \ell^\star)$ holds for all
$L \ge 0$ (including $L = 0$, where boundedness from below forces $\nabla \ell(\theta; z) = 0$). -/
theorem norm_grad_sq_le_two_mul_sub_lStar {ℓ : E → Z → ℝ} {gradℓ : E → Z → E} {L lStar : ℝ}
    (hA1 : HasSmoothBoundedBelowLoss ℓ gradℓ L lStar) (θ : E) (z : Z) :
    ‖gradℓ θ z‖ ^ 2 ≤ 2 * L * (ℓ θ z - lStar) := by
  have hs := hA1.1 z
  rcases hs.nonneg.eq_or_lt with hL0 | hLpos
  · by_cases hg : gradℓ θ z = 0
    · simp [hg, ← hL0]
    · have hg_pos : 0 < ‖gradℓ θ z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
      let t : ℝ := (ℓ θ z - lStar + 1) / ‖gradℓ θ z‖ ^ 2
      have hdesc := hs.apply_le_add_inner_add_div_norm_sq θ (θ - t • gradℓ θ z)
      have hlstar : lStar ≤ ℓ (θ - t • gradℓ θ z) z := hA1.2 _ z
      rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        ← hL0, zero_div, zero_mul, add_zero] at hdesc
      have ht_eq : t * ‖gradℓ θ z‖ ^ 2 = ℓ θ z - lStar + 1 :=
        div_mul_cancel₀ _ hg_pos.ne'
      linarith
  · have hdesc := hs.apply_le_add_inner_add_div_norm_sq θ (θ - L⁻¹ • gradℓ θ z)
    have hlstar : lStar ≤ ℓ (θ - L⁻¹ • gradℓ θ z) z := hA1.2 _ z
    rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hLpos.le), mul_pow,
      show L / 2 * ((L⁻¹) ^ 2 * ‖gradℓ θ z‖ ^ 2) = (2 * L)⁻¹ * ‖gradℓ θ z‖ ^ 2 by
        field_simp [hLpos.ne']] at hdesc
    have hcomb : (2 * L)⁻¹ * ‖gradℓ θ z‖ ^ 2 ≤ ℓ θ z - lStar := by
      have hcoef : L⁻¹ - (2 * L)⁻¹ = (2 * L)⁻¹ := by field_simp [hLpos.ne']; ring
      have halg : -(L⁻¹ * ‖gradℓ θ z‖ ^ 2) + (2 * L)⁻¹ * ‖gradℓ θ z‖ ^ 2 =
          -((2 * L)⁻¹ * ‖gradℓ θ z‖ ^ 2) := by
        linear_combination -‖gradℓ θ z‖ ^ 2 * hcoef
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 2 * L)
    rwa [← mul_assoc, mul_inv_cancel₀ (mul_pos two_pos hLpos).ne', one_mul] at hmul

/-- Under A1 and A2, if $\ell(\theta_1; \cdot)$ is integrable against $\mathcal{D}(\theta_2)$,
then $\|\nabla J(\theta_1; \theta_2)\|^2 \le 2 L (J(\theta_1; \theta_2) - \ell^\star)$. -/
theorem norm_decoupledGrad_sq_le_two_mul_sub_lStar {D : E → Measure Z}
    [∀ θ, IsProbabilityMeasure (D θ)] {ℓ : E → Z → ℝ} {gradℓ : E → Z → E} {L lStar σ₀ σ₁ : ℝ}
    (hA1 : HasSmoothBoundedBelowLoss ℓ gradℓ L lStar)
    (hA2 : HasGradVarianceBound D gradℓ σ₀ σ₁) {θ₁ θ₂ : E}
    (hInt : Integrable (fun z ↦ ℓ θ₁ z) (D θ₂)) :
    ‖decoupledGrad D gradℓ θ₁ θ₂‖ ^ 2 ≤ 2 * L * (decoupledRisk D ℓ θ₁ θ₂ - lStar) := by
  have hg2 : MemLp (fun z ↦ gradℓ θ₁ z) 2 (D θ₂) := (hA2.2.2 θ₁ θ₂).1
  have hg_norm_int : Integrable (fun z ↦ ‖gradℓ θ₁ z‖) (D θ₂) :=
    hg2.norm.integrable one_le_two
  have hg_sq_int : Integrable (fun z ↦ ‖gradℓ θ₁ z‖ ^ 2) (D θ₂) :=
    hg2.integrable_norm_pow (by norm_num)
  have hnorm_le : ‖decoupledGrad D gradℓ θ₁ θ₂‖ ^ 2 ≤ ∫ z, ‖gradℓ θ₁ z‖ ^ 2 ∂(D θ₂) := by
    have h1 := norm_integral_le_integral_norm (μ := D θ₂) (fun z ↦ gradℓ θ₁ z)
    set c : ℝ := ∫ z, ‖gradℓ θ₁ z‖ ∂(D θ₂)
    have h2 : c ^ 2 ≤ ∫ z, ‖gradℓ θ₁ z‖ ^ 2 ∂(D θ₂) := by
      have hvar_nn : 0 ≤ ∫ z, (‖gradℓ θ₁ z‖ - c) ^ 2 ∂(D θ₂) :=
        integral_nonneg fun z ↦ sq_nonneg _
      have hexp : (fun z ↦ (‖gradℓ θ₁ z‖ - c) ^ 2) =
          fun z ↦ (‖gradℓ θ₁ z‖ ^ 2 - 2 * c * ‖gradℓ θ₁ z‖) + c ^ 2 := by
        ext z; ring
      have hsub_int : Integrable (fun z ↦ ‖gradℓ θ₁ z‖ ^ 2 - 2 * c * ‖gradℓ θ₁ z‖) (D θ₂) :=
        hg_sq_int.sub (hg_norm_int.const_mul (2 * c))
      rw [hexp, integral_add hsub_int (integrable_const (c ^ 2)),
        integral_sub hg_sq_int (hg_norm_int.const_mul (2 * c)), integral_const_mul,
        integral_const, probReal_univ, one_smul] at hvar_nn
      linarith
    have hc_nn : 0 ≤ c := integral_nonneg (f := fun z ↦ ‖gradℓ θ₁ z‖) fun z ↦ norm_nonneg _
    rw [decoupledGrad_def]
    refine (sq_le_sq' ?_ h1).trans h2
    linarith [norm_nonneg (∫ a, gradℓ θ₁ a ∂(D θ₂))]
  have hpt : ∫ z, ‖gradℓ θ₁ z‖ ^ 2 ∂(D θ₂) ≤ 2 * L * (decoupledRisk D ℓ θ₁ θ₂ - lStar) := by
    have hmono := integral_mono hg_sq_int ((hInt.sub (integrable_const lStar)).const_mul (2 * L))
      (fun z ↦ norm_grad_sq_le_two_mul_sub_lStar hA1 θ₁ z)
    simp only [Pi.sub_apply] at hmono
    refine hmono.trans_eq ?_
    rw [integral_const_mul, integral_sub hInt (integrable_const lStar), integral_const,
      probReal_univ, one_smul, decoupledRisk_def]
  exact hnorm_le.trans hpt

/-- Under A1, integrating $\nabla \ell(\cdot; z)$ preserves $L$-Lipschitzness of $\nabla J(\cdot;
\theta_2)$. -/
theorem norm_decoupledGrad_sub_le {D : E → Measure Z}
    [∀ θ, IsProbabilityMeasure (D θ)] {ℓ : E → Z → ℝ} {gradℓ : E → Z → E} {L lStar σ₀ σ₁ : ℝ}
    (hA1 : HasSmoothBoundedBelowLoss ℓ gradℓ L lStar)
    (hA2 : HasGradVarianceBound D gradℓ σ₀ σ₁) (θ₁ θ₁' θ₂ : E) :
    ‖decoupledGrad D gradℓ θ₁ θ₂ - decoupledGrad D gradℓ θ₁' θ₂‖ ≤ L * ‖θ₁ - θ₁'‖ := by
  have hi₁ : Integrable (fun z ↦ gradℓ θ₁ z) (D θ₂) :=
    (hA2.2.2 θ₁ θ₂).1.integrable one_le_two
  have hi₂ : Integrable (fun z ↦ gradℓ θ₁' z) (D θ₂) :=
    (hA2.2.2 θ₁' θ₂).1.integrable one_le_two
  exact Performative.norm_integral_sub_integral_le_of_pointwise
    (fun z ↦ (hA1.1 z).lipschitz θ₁ θ₁') hi₁ hi₂

/-- Under A2, the decoupled gradient second moment satisfies
$\mathbb{E}_{Z \sim \mathcal{D}(\theta_2)}[\|\nabla \ell(\theta_1; Z)\|^2] \le
\sigma_0^2 + (1 + \sigma_1^2)\|\nabla J(\theta_1; \theta_2)\|^2$. -/
theorem integral_norm_grad_sq_le [CompleteSpace E] {D : E → Measure Z}
    [∀ θ, IsProbabilityMeasure (D θ)] {gradℓ : E → Z → E} {σ₀ σ₁ : ℝ}
    (hA2 : HasGradVarianceBound D gradℓ σ₀ σ₁) (θ₁ θ₂ : E) :
    ∫ z, ‖gradℓ θ₁ z‖ ^ 2 ∂(D θ₂) ≤
      σ₀ ^ 2 + (1 + σ₁ ^ 2) * ‖decoupledGrad D gradℓ θ₁ θ₂‖ ^ 2 := by
  have hg2 : MemLp (fun z ↦ gradℓ θ₁ z) 2 (D θ₂) := (hA2.2.2 θ₁ θ₂).1
  have hg_int : Integrable (fun z ↦ gradℓ θ₁ z) (D θ₂) := hg2.integrable one_le_two
  have hg_sq : Integrable (fun z ↦ ‖gradℓ θ₁ z‖ ^ 2) (D θ₂) :=
    hg2.integrable_norm_pow (by norm_num)
  let m : E := decoupledGrad D gradℓ θ₁ θ₂
  have hm_eq : ∫ z, gradℓ θ₁ z - m ∂(D θ₂) = 0 := by
    rw [integral_sub hg_int (integrable_const m), integral_const, probReal_univ, one_smul,
      ← decoupledGrad_def, sub_self]
  have hdiff2 : MemLp (fun z ↦ gradℓ θ₁ z - m) 2 (D θ₂) := hg2.sub (memLp_const m)
  have hdiff_sq : Integrable (fun z ↦ ‖gradℓ θ₁ z - m‖ ^ 2) (D θ₂) :=
    hdiff2.integrable_norm_pow (by norm_num)
  have hcross_int : Integrable (fun z ↦ 2 * ⟪gradℓ θ₁ z - m, m⟫) (D θ₂) := by
    have hi : Integrable (fun z ↦ (innerSL ℝ m) (gradℓ θ₁ z - m)) (D θ₂) :=
      (innerSL ℝ m).integrable_comp (hg_int.sub (integrable_const m))
    simpa [real_inner_comm] using hi.const_mul 2
  have hcross : ∫ z, 2 * ⟪gradℓ θ₁ z - m, m⟫ ∂(D θ₂) = 0 := by
    rw [integral_const_mul]
    have hcomm : ∫ z, ⟪gradℓ θ₁ z - m, m⟫ ∂(D θ₂) = ⟪∫ z, gradℓ θ₁ z - m ∂(D θ₂), m⟫ := by
      have h1 : ∀ z, ⟪gradℓ θ₁ z - m, m⟫ = (innerSL ℝ m) (gradℓ θ₁ z - m) := fun z ↦ by
        rw [innerSL_apply_apply, real_inner_comm]
      simp_rw [h1]
      have hlin := (innerSL ℝ m).integral_comp_comm (hg_int.sub (integrable_const m))
      simpa [innerSL_apply_apply, real_inner_comm] using hlin
    rw [hcomm, hm_eq, inner_zero_left, mul_zero]
  have hid : (fun z ↦ ‖gradℓ θ₁ z‖ ^ 2) =
      fun z ↦ (‖gradℓ θ₁ z - m‖ ^ 2 + 2 * ⟪gradℓ θ₁ z - m, m⟫) + ‖m‖ ^ 2 := by
    ext z
    simpa only [sub_add_cancel] using norm_add_sq_real (gradℓ θ₁ z - m) m
  have hint1 := integral_add (hdiff_sq.add hcross_int) (integrable_const (‖m‖ ^ 2)) (μ := D θ₂)
  have hint2 := integral_add hdiff_sq hcross_int (μ := D θ₂)
  simp only [Pi.add_apply] at hint1 hint2
  rw [hid, hint1, hint2, hcross, add_zero, integral_const, probReal_univ, one_smul]
  linarith [(hA2.2.2 θ₁ θ₂).2]

end SmoothAndVarianceLemmas

/-! ### Conditional Law and Disintegration Helpers -/

section CondLawDisintegrate

/-- Filtration-conditional law: random variable `Z_rv : Ω → Z` has conditional distribution `κ ω`
given sub-σ-algebra `m₀` under `P` if for every measurable set `B ⊆ Z`,
`P[1_{Z_rv ∈ B} | m₀] =ᵐ[P] fun ω ↦ (κ ω).real B`. -/
@[expose] def HasCondLaw {Ω Z : Type*} (m₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Z] (P : Measure Ω) (κ : Ω → Measure Z) (Z_rv : Ω → Z) : Prop :=
  ∀ B : Set Z, MeasurableSet B →
    P[fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (Z_rv ω) | m₀] =ᵐ[P] fun ω ↦ (κ ω).real B

/-- Characterization of `HasCondLaw`. -/
@[simp, grind =]
theorem hasCondLaw_iff {Ω Z : Type*} {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Z] {P : Measure Ω} {κ : Ω → Measure Z} {Z_rv : Ω → Z} :
    HasCondLaw m₀ P κ Z_rv ↔
      ∀ B : Set Z, MeasurableSet B →
        P[fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (Z_rv ω) | m₀] =ᵐ[P] fun ω ↦ (κ ω).real B :=
  Iff.rfl

private noncomputable def condLawKernel {Ω E Z : Type*} {m₀ : MeasurableSpace Ω}
    [mE : MeasurableSpace E] [mZ : MeasurableSpace Z]
    {D : E → Measure Z} (hD_meas : @Measurable E (Measure Z) mE _ D)
    {θ : Ω → E} (hθ_meas : @Measurable Ω E m₀ mE θ) : @Kernel Ω Z m₀ mZ :=
  Kernel.comap (mγ := m₀) ({ toFun := D, measurable' := hD_meas } : @Kernel E Z mE mZ)
    θ hθ_meas

private lemma condLawKernel_isMarkov {Ω E Z : Type*} {m₀ : MeasurableSpace Ω}
    [mE : MeasurableSpace E] [mZ : MeasurableSpace Z]
    {D : E → Measure Z} (hD_prob : ∀ x, IsProbabilityMeasure (D x))
    (hD_meas : @Measurable E (Measure Z) mE _ D)
    {θ : Ω → E} (hθ_meas : @Measurable Ω E m₀ mE θ) :
    @IsMarkovKernel Ω Z m₀ mZ (condLawKernel hD_meas hθ_meas) := by
  let Dκ : @Kernel E Z mE mZ := { toFun := D, measurable' := hD_meas }
  have : @IsMarkovKernel E Z mE mZ Dκ := ⟨fun x ↦ hD_prob x⟩
  exact Kernel.IsMarkovKernel.comap (mγ := m₀) Dκ hθ_meas

private lemma trim_isProbabilityMeasure {Ω : Type*} {m₀ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (hm : m₀ ≤ mΩ) :
    @IsProbabilityMeasure Ω m₀ (P.trim hm) :=
  ⟨by rw [trim_measurableSet_eq hm .univ, measure_univ]⟩

private lemma compProd_trim_eq_map {Ω Z E : Type*} {m₀ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z] [mE : MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (hm : m₀ ≤ mΩ)
    {D : E → Measure Z} [∀ x, IsProbabilityMeasure (D x)]
    (hD_meas : Measurable D) {θ : Ω → E} (hθ_meas : Measurable[m₀] θ)
    {Z_rv : Ω → Z} (hZ_meas : Measurable Z_rv)
    (hZ_law : HasCondLaw m₀ P (fun ω ↦ D (θ ω)) Z_rv) :
    @Measure.compProd Ω Z m₀ mZ (P.trim hm) (condLawKernel hD_meas hθ_meas) =
      @Measure.map Ω (Ω × Z) mΩ (m₀.prod mZ) (fun ω ↦ (ω, Z_rv ω)) P := by
  let κ := condLawKernel hD_meas hθ_meas
  have hκ_markov := condLawKernel_isMarkov (fun x ↦ inferInstance) hD_meas hθ_meas
  have htrim_prob := trim_isProbabilityMeasure P hm
  have htrim_fin : @IsFiniteMeasure Ω m₀ (P.trim hm) := inferInstance
  have hlhs_fin : @IsFiniteMeasure (Ω × Z) (m₀.prod mZ)
      (@Measure.compProd Ω Z m₀ mZ (P.trim hm) κ) := inferInstance
  have hmap_meas : Measurable[_, m₀.prod mZ] (fun ω ↦ (ω, Z_rv ω)) :=
    (measurable_id'' hm).prodMk hZ_meas
  have hrhs_fin : @IsFiniteMeasure (Ω × Z) (m₀.prod mZ)
      (@Measure.map Ω (Ω × Z) mΩ (m₀.prod mZ) (fun ω ↦ (ω, Z_rv ω)) P) :=
    Measure.isFiniteMeasure_map (mβ := m₀.prod mZ) P (fun ω ↦ (ω, Z_rv ω))
  refine Measure.ext_prod fun {A} {B} hA hB ↦ ?_
  have hL :
      ((@Measure.compProd Ω Z m₀ mZ (P.trim hm) κ) (A ×ˢ B)).toReal =
        ∫ ω in A, (D (θ ω)).real B ∂P := by
    rw [@Measure.compProd_apply_prod Ω Z m₀ mZ (P.trim hm) κ inferInstance inferInstance A B hA hB]
    have hκ_meas : Measurable[m₀] (fun ω ↦ κ ω B) := @Kernel.measurable_coe Ω Z m₀ mZ κ B hB
    have h_toReal :
        (∫⁻ ω in A, κ ω B ∂(P.trim hm)).toReal =
          ∫ ω in A, (κ ω B).toReal ∂(P.trim hm) :=
      (@integral_toReal Ω m₀ ((P.trim hm).restrict A)
        (fun ω ↦ κ ω B) hκ_meas.aemeasurable
        (Eventually.of_forall fun ω ↦ measure_lt_top (κ ω) B)).symm
    rw [h_toReal]
    have h_trim := setIntegral_trim (μ := P) hm (hκ_meas.ennreal_toReal.stronglyMeasurable) hA
    rw [h_trim.symm]
    refine setIntegral_congr_fun (hm A hA) fun ω _ ↦ ?_
    simp [κ, condLawKernel, measureReal_def, Kernel.coe_comap]
  have hR :
      ((@Measure.map Ω (Ω × Z) mΩ (m₀.prod mZ) (fun ω ↦ (ω, Z_rv ω)) P) (A ×ˢ B)).toReal =
        ∫ ω in A, (D (θ ω)).real B ∂P := by
    rw [Measure.map_apply (mβ := m₀.prod mZ) hmap_meas (hA.prod hB), Set.mk_preimage_prod]
    change P.real (A ∩ Z_rv ⁻¹' B) = ∫ ω in A, (D (θ ω)).real B ∂P
    have h_ind :
        P.real (A ∩ Z_rv ⁻¹' B) = ∫ ω in A, B.indicator (fun _ ↦ (1 : ℝ)) (Z_rv ω) ∂P := by
      have heq_fn : (fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (Z_rv ω)) =
          (Z_rv ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; by_cases h : Z_rv ω ∈ B <;> simp [h]
      rw [heq_fn, setIntegral_indicator (hZ_meas hB), setIntegral_const, smul_eq_mul, mul_one,
        Set.inter_comm, measureReal_def]
    rw [h_ind]
    have hint : Integrable (fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (Z_rv ω)) P :=
      (integrable_const (1 : ℝ)).indicator (hZ_meas hB)
    have hce := setIntegral_condExp hm hint hA
    rw [← hce]
    exact setIntegral_congr_ae (hm A hA) ((hZ_law B hB).mono fun ω hω _ ↦ hω)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (hL.trans hR.symm)

/-- **Conditional expectation disintegration**: if $Z_{\mathrm{rv}}$ has conditional law
$\mathcal{D}(\theta)$ given $m_0 \le m_\Omega$, then for any jointly strongly measurable map
$f : E \times Z \to F$ with integrable $f(\theta, Z_{\mathrm{rv}})$,
$P[f(\theta, Z_{\mathrm{rv}}) \mid m_0] = \int f(\theta, z) \, \mathrm{d}\mathcal{D}(\theta)(z)$
almost surely. -/
theorem condExp_disintegrate {Ω Z E F : Type*} {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [mZ : MeasurableSpace Z] [mE : MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m₀ ≤ mΩ)
    {D : E → Measure Z} [∀ x, IsProbabilityMeasure (D x)] (hD_meas : Measurable D)
    {θ : Ω → E} (hθ_meas : Measurable[m₀] θ)
    {Z_rv : Ω → Z} (hZ_meas : Measurable Z_rv)
    (hZ_law : HasCondLaw m₀ P (fun ω ↦ D (θ ω)) Z_rv)
    {f : E → Z → F} (hf_sm : StronglyMeasurable (Function.uncurry f))
    (hf_int : Integrable (fun ω ↦ f (θ ω) (Z_rv ω)) P) :
    P[fun ω ↦ f (θ ω) (Z_rv ω) | m₀] =ᵐ[P] fun ω ↦ ∫ z, f (θ ω) z ∂(D (θ ω)) := by
  let κ := condLawKernel hD_meas hθ_meas
  have hκ_markov := condLawKernel_isMarkov (fun x ↦ inferInstance) hD_meas hθ_meas
  have htrim_prob := trim_isProbabilityMeasure P hm
  have hcomp_eq := compProd_trim_eq_map P hm hD_meas hθ_meas hZ_meas hZ_law
  let _ : MeasurableSpace (Ω × Z) := m₀.prod mZ
  let g : Ω × Z → F := fun p ↦ f (θ p.1) p.2
  have hg_sm : StronglyMeasurable g := by
    have hpair : Measurable[m₀.prod mZ, mE.prod mZ] (fun p : Ω × Z ↦ (θ p.1, p.2)) :=
      (hθ_meas.comp (@measurable_fst Ω Z m₀ mZ)).prodMk (@measurable_snd Ω Z m₀ mZ)
    exact hf_sm.comp_measurable hpair
  have hmap_meas : Measurable (fun ω ↦ (ω, Z_rv ω)) :=
    (measurable_id'' hm).prodMk hZ_meas
  have hg_int_map : Integrable g (Measure.map (fun ω ↦ (ω, Z_rv ω)) P) :=
    (integrable_map_measure hg_sm.aestronglyMeasurable hmap_meas.aemeasurable).mpr hf_int
  have hg_int_comp : Integrable g ((P.trim hm) ⊗ₘ κ) := by
    rwa [hcomp_eq]
  have hκ_eq_D : ∀ ω, κ ω = D (θ ω) := fun _ ↦ rfl
  have hrhs_sm : StronglyMeasurable[m₀] (fun ω ↦ ∫ z, f (θ ω) z ∂(D (θ ω))) := by
    have hsm_k := StronglyMeasurable.integral_kernel_prod_right' (mα := m₀) (mβ := mZ)
      (κ := κ) hg_sm
    simpa [g, hκ_eq_D] using hsm_k
  have hrhs_int_trim : Integrable (fun ω ↦ ∫ z, f (θ ω) z ∂(D (θ ω))) (P.trim hm) := by
    have hnorm_int := (Measure.integrable_compProd_iff hg_int_comp.aestronglyMeasurable).mp
      hg_int_comp
    refine hnorm_int.2.mono' hrhs_sm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    simpa [g, hκ_eq_D] using norm_integral_le_integral_norm (μ := κ ω) (fun z ↦ g (ω, z))
  have hrhs_int : Integrable (fun ω ↦ ∫ z, f (θ ω) z ∂(D (θ ω))) P :=
    integrable_of_integrable_trim hm hrhs_int_trim
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hf_int (fun s _ _ ↦ hrhs_int.integrableOn)
    (fun A hA _ ↦ ?_) hrhs_sm.aestronglyMeasurable).symm
  let gA : Ω × Z → F := (A ×ˢ (univ : Set Z)).indicator g
  have hA_prod : MeasurableSet (A ×ˢ (univ : Set Z)) := hA.prod .univ
  have hgA_int_comp : Integrable gA ((P.trim hm) ⊗ₘ κ) :=
    hg_int_comp.indicator hA_prod
  have hL : ∫ ω in A, (∫ z, f (θ ω) z ∂(D (θ ω))) ∂P = ∫ p, gA p ∂((P.trim hm) ⊗ₘ κ) := by
    rw [setIntegral_trim (μ := P) hm hrhs_sm hA]
    rw [Measure.integral_compProd hgA_int_comp]
    have hind_slice : (fun ω ↦ ∫ z, gA (ω, z) ∂(κ ω)) =
        A.indicator (fun ω ↦ ∫ z, f (θ ω) z ∂(D (θ ω))) := by
      ext ω
      by_cases hω : ω ∈ A
      · simp [gA, g, hω, hκ_eq_D]
      · simp [gA, hω]
    rw [hind_slice, integral_indicator (μ := P.trim hm) hA]
  have hR : ∫ ω in A, f (θ ω) (Z_rv ω) ∂P =
      ∫ p, gA p ∂(Measure.map (fun ω ↦ (ω, Z_rv ω)) P) := by
    rw [show (P.trim hm) ⊗ₘ κ = Measure.map (fun ω ↦ (ω, Z_rv ω)) P from hcomp_eq]
      at hgA_int_comp
    rw [integral_map hmap_meas.aemeasurable (hg_sm.indicator hA_prod).aestronglyMeasurable]
    have hind_map : (fun ω ↦ gA (ω, Z_rv ω)) = A.indicator (fun ω ↦ f (θ ω) (Z_rv ω)) := by
      ext ω; by_cases hω : ω ∈ A <;> simp [gA, g, hω]
    rw [hind_map, integral_indicator (hm A hA)]
  rw [hL, hR, hcomp_eq]

/-- **Automatic $L^2$ integrability under conditional law**: if $Z_{\mathrm{rv}}$ has conditional
law $\mathcal{D}(\theta)$ given $m_0 \le m_\Omega$, $f(x, \cdot) \in L^2(\mathcal{D}(x))$, and
$\int \|f(\theta, z)\|^2 \, \mathrm{d}\mathcal{D}(\theta)(z)$ is dominated by an integrable random
variable, then $f(\theta, Z_{\mathrm{rv}}) \in L^2(P)$. -/
theorem memLp_grad_of_condLaw {Ω Z E F : Type*} {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [mZ : MeasurableSpace Z] [mE : MeasurableSpace E] [NormedAddCommGroup F]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m₀ ≤ mΩ)
    {D : E → Measure Z} [∀ x, IsProbabilityMeasure (D x)] (hD_meas : Measurable D)
    {θ : Ω → E} (hθ_meas : Measurable[m₀] θ)
    {Z_rv : Ω → Z} (hZ_meas : Measurable Z_rv)
    (hZ_law : HasCondLaw m₀ P (fun ω ↦ D (θ ω)) Z_rv)
    {f : E → Z → F} (hf_sm : StronglyMeasurable (Function.uncurry f))
    (hf_mem : ∀ x, MemLp (f x) 2 (D x))
    {bound : Ω → ℝ} (hbound_int : Integrable bound P)
    (hbound_le : ∀ᵐ ω ∂P, ∫ z, ‖f (θ ω) z‖ ^ 2 ∂(D (θ ω)) ≤ bound ω) :
    MemLp (fun ω ↦ f (θ ω) (Z_rv ω)) 2 P := by
  let κ := condLawKernel hD_meas hθ_meas
  have hκ_markov := condLawKernel_isMarkov (fun x ↦ inferInstance) hD_meas hθ_meas
  have htrim_prob := trim_isProbabilityMeasure P hm
  have hcomp_eq := compProd_trim_eq_map P hm hD_meas hθ_meas hZ_meas hZ_law
  let _ : MeasurableSpace (Ω × Z) := m₀.prod mZ
  let g : Ω × Z → F := fun p ↦ f (θ p.1) p.2
  have hg_sm : StronglyMeasurable g := by
    have hpair : Measurable[m₀.prod mZ, mE.prod mZ] (fun p : Ω × Z ↦ (θ p.1, p.2)) :=
      (hθ_meas.comp (@measurable_fst Ω Z m₀ mZ)).prodMk (@measurable_snd Ω Z m₀ mZ)
    exact hf_sm.comp_measurable hpair
  have hmap_meas : Measurable (fun ω ↦ (ω, Z_rv ω)) :=
    (measurable_id'' hm).prodMk hZ_meas
  have hgZ_sm : AEStronglyMeasurable (fun ω ↦ f (θ ω) (Z_rv ω)) P :=
    (hg_sm.comp_measurable hmap_meas).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hgZ_sm).mpr ?_
  refine ⟨hgZ_sm.norm.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  have hlint_eq :
      ∫⁻ ω, ENNReal.ofReal (‖f (θ ω) (Z_rv ω)‖ ^ 2) ∂P =
        ∫⁻ ω, ∫⁻ z, ENNReal.ofReal (‖f (θ ω) z‖ ^ 2) ∂(D (θ ω)) ∂(P.trim hm) := by
    have hm_en : Measurable (fun p ↦ ENNReal.ofReal (‖g p‖ ^ 2)) :=
      (hg_sm.norm.pow 2).measurable.ennreal_ofReal
    have hl1 : ∫⁻ ω, ENNReal.ofReal (‖f (θ ω) (Z_rv ω)‖ ^ 2) ∂P =
        ∫⁻ p, ENNReal.ofReal (‖g p‖ ^ 2) ∂(Measure.map (fun ω ↦ (ω, Z_rv ω)) P) := by
      rw [lintegral_map hm_en hmap_meas]
    rw [hl1, ← hcomp_eq]
    exact MeasureTheory.Measure.lintegral_compProd hm_en
  have hlint_le :
      ∫⁻ ω, ∫⁻ z, ENNReal.ofReal (‖f (θ ω) z‖ ^ 2) ∂(D (θ ω)) ∂(P.trim hm) ≤
        ∫⁻ ω, ENNReal.ofReal (bound ω) ∂P := by
    have hsec : ∀ ω, ∫⁻ z, ENNReal.ofReal (‖f (θ ω) z‖ ^ 2) ∂(D (θ ω)) =
        ENNReal.ofReal (∫ z, ‖f (θ ω) z‖ ^ 2 ∂(D (θ ω))) := fun ω ↦ by
      have hint_sq : Integrable (fun z ↦ ‖f (θ ω) z‖ ^ 2) (D (θ ω)) :=
        (hf_mem (θ ω)).integrable_norm_pow (by norm_num)
      exact (ofReal_integral_eq_lintegral_ofReal hint_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
    simp_rw [hsec]
    have hκ_eq_D : ∀ ω, κ ω = D (θ ω) := fun _ ↦ rfl
    have hmeas_int : Measurable[m₀] (fun ω ↦ ENNReal.ofReal (∫ z, ‖f (θ ω) z‖ ^ 2 ∂(D (θ ω)))) := by
      have hm1 : Measurable[m₀] (fun ω ↦ ∫ z, ‖f (θ ω) z‖ ^ 2 ∂(D (θ ω))) := by
        have hsm_k := StronglyMeasurable.integral_kernel_prod_right' (mα := m₀) (mβ := mZ)
          (κ := κ) (hg_sm.norm.pow 2)
        simpa [g, hκ_eq_D] using hsm_k.measurable
      exact hm1.ennreal_ofReal
    rw [lintegral_trim (μ := P) hm hmeas_int]
    exact lintegral_mono_ae (hbound_le.mono fun ω hω ↦ ENNReal.ofReal_le_ofReal hω)
  calc
    ∫⁻ ω, ENNReal.ofReal (‖f (θ ω) (Z_rv ω)‖ ^ 2) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (bound ω) ∂P := hlint_eq.trans_le hlint_le
    _ ≤ ∫⁻ ω, ENNReal.ofReal ‖bound ω‖ ∂P :=
        lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ = ∫⁻ ω, ‖bound ω‖ₑ ∂P := lintegral_congr fun ω ↦ ofReal_norm (bound ω)
    _ < ⊤ := hbound_int.hasFiniteIntegral

/-- Disintegration of the $L^2(\mathcal{D}(\theta))$ second moment into conditional expectation. -/
theorem condExp_norm_sq_disintegrate {Ω Z E F : Type*} {m₀ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z] [mE : MeasurableSpace E]
    [NormedAddCommGroup F]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m₀ ≤ mΩ)
    {D : E → Measure Z} [∀ x, IsProbabilityMeasure (D x)] (hD_meas : Measurable D)
    {θ : Ω → E} (hθ_meas : Measurable[m₀] θ)
    {Z_rv : Ω → Z} (hZ_meas : Measurable Z_rv)
    (hZ_law : HasCondLaw m₀ P (fun ω ↦ D (θ ω)) Z_rv)
    {f : E → Z → F} (hf_sm : StronglyMeasurable (Function.uncurry f))
    (hf_mem : ∀ x, MemLp (f x) 2 (D x))
    {bound : Ω → ℝ} (hbound_int : Integrable bound P)
    (hbound_le : ∀ᵐ ω ∂P, ∫ z, ‖f (θ ω) z‖ ^ 2 ∂(D (θ ω)) ≤ bound ω) :
    P[fun ω ↦ ‖f (θ ω) (Z_rv ω)‖ ^ 2 | m₀] =ᵐ[P]
      fun ω ↦ ∫ z, ‖f (θ ω) z‖ ^ 2 ∂(D (θ ω)) := by
  have hmem := memLp_grad_of_condLaw hm hD_meas hθ_meas hZ_meas hZ_law hf_sm hf_mem hbound_int
    hbound_le
  have hint_sq : Integrable (fun ω ↦ ‖f (θ ω) (Z_rv ω)‖ ^ 2) P :=
    hmem.integrable_norm_pow (by norm_num)
  have hf_sq_sm : StronglyMeasurable (Function.uncurry fun x z ↦ ‖f x z‖ ^ 2) :=
    hf_sm.norm.pow 2
  exact condExp_disintegrate hm hD_meas hθ_meas hZ_meas hZ_law hf_sq_sm hint_sq

end CondLawDisintegrate

/-! ### Lemma 1, Lemma 2, Lemma 3, and Divergence Comparison Remark -/

section CoreLemmas

/-- **Lemma 1**: under Assumptions A1 and A2, if $0 \le \gamma$ and
$L(1 + \sigma_1^2)\gamma \le 1$ (handling $L = 0$ without dividing by $0$), then any iterate
$\theta_t$ updated via $\theta_{t+1} = \theta_t - \gamma \nabla\ell(\theta_t; Z_{t+1})$ with
$Z_{t+1} \mid \mathcal{F}_t \sim \mathcal{D}(\theta_t)$ satisfies
$\frac{\gamma}{2}\|\nabla J(\theta_t; \theta_t)\|^2 \le J(\theta_t; \theta_t) -
\mathbb{E}[J(\theta_{t+1}; \theta_t) \mid \mathcal{F}_t] + \frac{L}{2}\sigma_0^2\gamma^2$ a.s. -/
theorem condExp_one_step_descent {Ω E Z : Type*} {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m₀ ≤ mΩ)
    {D : E → Measure Z} [∀ θ, IsProbabilityMeasure (D θ)] (hD_meas : Measurable D)
    {ℓ : E → Z → ℝ} {gradℓ : E → Z → E} {L lStar σ₀ σ₁ γ : ℝ}
    (hA1 : HasSmoothBoundedBelowLoss ℓ gradℓ L lStar)
    (hA2 : HasGradVarianceBound D gradℓ σ₀ σ₁)
    (hℓ_sm : StronglyMeasurable (Function.uncurry ℓ))
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradℓ))
    (hℓ_int : ∀ θ : E, Integrable (ℓ θ) (D θ))
    (hγ_nn : 0 ≤ γ) (hγ_le : L * (1 + σ₁ ^ 2) * γ ≤ 1)
    {θ_t θ_next : Ω → E} {Z_next : Ω → Z}
    (hθ_meas : StronglyMeasurable[m₀] θ_t) (hZ_meas : Measurable Z_next)
    (hZ_law : HasCondLaw m₀ P (fun ω ↦ D (θ_t ω)) Z_next)
    (hstep : ∀ ω, θ_next ω = θ_t ω - γ • gradℓ (θ_t ω) (Z_next ω))
    (hJ_int : Integrable (fun ω ↦ decoupledRisk D ℓ (θ_t ω) (θ_t ω)) P)
    (hJnext_int : Integrable (fun ω ↦ decoupledRisk D ℓ (θ_next ω) (θ_t ω)) P) :
    (fun ω ↦ (γ / 2) * ‖decoupledGrad D gradℓ (θ_t ω) (θ_t ω)‖ ^ 2) ≤ᵐ[P]
      (fun ω ↦ decoupledRisk D ℓ (θ_t ω) (θ_t ω)) -
        P[fun ω ↦ decoupledRisk D ℓ (θ_next ω) (θ_t ω) | m₀] +
        fun _ ↦ (L / 2) * σ₀ ^ 2 * γ ^ 2 := by
  let Dκ : Kernel E Z := ⟨D, hD_meas⟩
  have hDκ_markov : IsMarkovKernel Dκ := ⟨fun x ↦ inferInstance⟩
  have hDκ_sfin : IsSFiniteKernel Dκ := inferInstance
  have hgradJ_sm : StronglyMeasurable[m₀] (fun ω ↦ decoupledGrad D gradℓ (θ_t ω) (θ_t ω)) :=
    (hgrad_sm.integral_kernel_prod_right (κ := Dκ)).comp_measurable hθ_meas.measurable
  have hgradJ_sq_int : Integrable (fun ω ↦ ‖decoupledGrad D gradℓ (θ_t ω) (θ_t ω)‖ ^ 2) P := by
    have hsm_ω : StronglyMeasurable[m₀] (fun ω ↦ ‖decoupledGrad D gradℓ (θ_t ω) (θ_t ω)‖ ^ 2) :=
      hgradJ_sm.norm.pow 2
    refine ((hJ_int.sub (integrable_const lStar)).const_mul (2 * L)).mono'
      (hsm_ω.mono hm).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_decoupledGrad_sq_le_two_mul_sub_lStar hA1 hA2 (hℓ_int (θ_t ω))
  have hbound_le : ∀ᵐ ω ∂P,
      ∫ z, ‖gradℓ (θ_t ω) z‖ ^ 2 ∂(D (θ_t ω)) ≤
        σ₀ ^ 2 + (1 + σ₁ ^ 2) * ‖decoupledGrad D gradℓ (θ_t ω) (θ_t ω)‖ ^ 2 :=
    Eventually.of_forall fun ω ↦ integral_norm_grad_sq_le hA2 (θ_t ω) (θ_t ω)
  have hbound_int :
      Integrable (fun ω ↦ σ₀ ^ 2 + (1 + σ₁ ^ 2) * ‖decoupledGrad D gradℓ (θ_t ω) (θ_t ω)‖ ^ 2)
        P :=
    (integrable_const _).add (hgradJ_sq_int.const_mul _)
  have hg_mem : MemLp (fun ω ↦ gradℓ (θ_t ω) (Z_next ω)) 2 P :=
    memLp_grad_of_condLaw hm hD_meas hθ_meas.measurable hZ_meas hZ_law hgrad_sm
      (fun x ↦ (hA2.2.2 x x).1) hbound_int hbound_le
  have hg_sq_int : Integrable (fun ω ↦ ‖gradℓ (θ_t ω) (Z_next ω)‖ ^ 2) P :=
    hg_mem.integrable_norm_pow (by norm_num)
  have hg_int : Integrable (fun ω ↦ gradℓ (θ_t ω) (Z_next ω)) P := hg_mem.integrable one_le_two
  have hgradJ_mem : MemLp (fun ω ↦ decoupledGrad D gradℓ (θ_t ω) (θ_t ω)) 2 P :=
    (memLp_two_iff_integrable_sq_norm (hgradJ_sm.mono hm).aestronglyMeasurable).mpr hgradJ_sq_int
  have hinner_int :
      Integrable (fun ω ↦ ⟪decoupledGrad D gradℓ (θ_t ω) (θ_t ω),
        gradℓ (θ_t ω) (Z_next ω)⟫) P := by
    have hprod_int : Integrable (fun ω ↦ ‖decoupledGrad D gradℓ (θ_t ω) (θ_t ω)‖ *
        ‖gradℓ (θ_t ω) (Z_next ω)‖) P :=
      memLp_one_iff_integrable.mp (hgradJ_mem.norm.mul hg_mem.norm)
    have hsm_in : AEStronglyMeasurable
        (fun ω ↦ ⟪decoupledGrad D gradℓ (θ_t ω) (θ_t ω), gradℓ (θ_t ω) (Z_next ω)⟫) P :=
      ((hgradJ_sm.mono hm).aestronglyMeasurable).inner hg_mem.aestronglyMeasurable
    exact hprod_int.mono' hsm_in (Eventually.of_forall fun ω ↦ abs_real_inner_le_norm _ _)
  have hrhs_int :
      Integrable (fun ω ↦ decoupledRisk D ℓ (θ_t ω) (θ_t ω) -
        γ * ⟪decoupledGrad D gradℓ (θ_t ω) (θ_t ω), gradℓ (θ_t ω) (Z_next ω)⟫ +
        (L / 2) * γ ^ 2 * ‖gradℓ (θ_t ω) (Z_next ω)‖ ^ 2) P :=
    (hJ_int.sub (hinner_int.const_mul γ)).add (hg_sq_int.const_mul _)
  have hpw_le : ∀ ω, decoupledRisk D ℓ (θ_next ω) (θ_t ω) ≤
      decoupledRisk D ℓ (θ_t ω) (θ_t ω) -
        γ * ⟪decoupledGrad D gradℓ (θ_t ω) (θ_t ω), gradℓ (θ_t ω) (Z_next ω)⟫ +
        (L / 2) * γ ^ 2 * ‖gradℓ (θ_t ω) (Z_next ω)‖ ^ 2 := by
    intro ω
    let g_vec : E := gradℓ (θ_t ω) (Z_next ω)
    have hdesc : ∀ z : Z, ℓ (θ_next ω) z ≤
        ℓ (θ_t ω) z - γ * ⟪gradℓ (θ_t ω) z, g_vec⟫ + (L / 2) * γ ^ 2 * ‖g_vec‖ ^ 2 := by
      intro z
      have h1 := (hA1.1 z).apply_le_add_inner_add_div_norm_sq (θ_t ω) (θ_next ω)
      rw [hstep ω, sub_sub_cancel_left, inner_neg_right, real_inner_smul_right,
        norm_neg, norm_smul, Real.norm_of_nonneg hγ_nn, mul_pow] at h1
      rw [hstep ω]
      dsimp only [g_vec]
      linarith
    have hgrad_z_mem : MemLp (fun z ↦ gradℓ (θ_t ω) z) 2 (D (θ_t ω)) :=
      (hA2.2.2 (θ_t ω) (θ_t ω)).1
    have hgrad_z_int : Integrable (fun z ↦ gradℓ (θ_t ω) z) (D (θ_t ω)) :=
      hgrad_z_mem.integrable one_le_two
    have hinner_z_int : Integrable (fun z ↦ ⟪gradℓ (θ_t ω) z, g_vec⟫) (D (θ_t ω)) := by
      have hi : Integrable (fun z ↦ (innerSL ℝ g_vec) (gradℓ (θ_t ω) z)) (D (θ_t ω)) :=
        (innerSL ℝ g_vec).integrable_comp hgrad_z_int
      simpa [real_inner_comm] using hi
    have hℓ_next_int : Integrable (fun z ↦ ℓ (θ_next ω) z) (D (θ_t ω)) := by
      have hsm_next : StronglyMeasurable (fun z ↦ ℓ (θ_next ω) z) :=
        hℓ_sm.comp_measurable (measurable_const.prodMk measurable_id)
      refine ((integrable_const (2 * |lStar|)).add
        ((hℓ_int (θ_t ω)).sub (hinner_z_int.const_mul γ) |>.add
          (integrable_const ((L / 2) * γ ^ 2 * ‖g_vec‖ ^ 2)))).mono' hsm_next.aestronglyMeasurable
          (Eventually.of_forall fun z ↦ ?_)
      simp only [Real.norm_eq_abs, abs_le, Pi.add_apply, Pi.sub_apply]
      refine ⟨?_, ?_⟩
      · have h_nn : 0 ≤ ℓ (θ_t ω) z - γ * ⟪gradℓ (θ_t ω) z, g_vec⟫ +
            (L / 2) * γ ^ 2 * ‖g_vec‖ ^ 2 - lStar := sub_nonneg.mpr ((hA1.2 _ z).trans (hdesc z))
        linarith [neg_abs_le lStar, hA1.2 (θ_next ω) z]
      · have h_nn : 0 ≤ |lStar| := abs_nonneg lStar
        linarith [hdesc z]
    have hint_mono := integral_mono hℓ_next_int
      (by exact ((hℓ_int (θ_t ω)).sub (hinner_z_int.const_mul γ)).add (integrable_const _)) hdesc
    refine hint_mono.trans_eq ?_
    have h_int_add := integral_add ((hℓ_int (θ_t ω)).sub (hinner_z_int.const_mul γ))
      (integrable_const ((L / 2) * γ ^ 2 * ‖g_vec‖ ^ 2)) (μ := D (θ_t ω))
    have h_int_sub := integral_sub (hℓ_int (θ_t ω)) (hinner_z_int.const_mul γ) (μ := D (θ_t ω))
    simp only [Pi.sub_apply] at h_int_add h_int_sub
    rw [h_int_add, h_int_sub, integral_const_mul, integral_const, probReal_univ, one_smul,
      decoupledRisk_def]
    have hcomm : ∫ z, ⟪gradℓ (θ_t ω) z, g_vec⟫ ∂(D (θ_t ω)) =
        ⟪decoupledGrad D gradℓ (θ_t ω) (θ_t ω), g_vec⟫ := by
      have h1 : ∀ z, ⟪gradℓ (θ_t ω) z, g_vec⟫ = (innerSL ℝ g_vec) (gradℓ (θ_t ω) z) := fun z ↦ by
        rw [innerSL_apply_apply, real_inner_comm]
      simp_rw [h1]
      rw [(innerSL ℝ g_vec).integral_comp_comm hgrad_z_int, innerSL_apply_apply,
        real_inner_comm, decoupledGrad_def]
    rw [hcomm]
  have hcond_mono := condExp_mono hJnext_int hrhs_int (Eventually.of_forall hpw_le) (m := m₀)
  have hcond_J : P[fun ω ↦ decoupledRisk D ℓ (θ_t ω) (θ_t ω) | m₀] =
      fun ω ↦ decoupledRisk D ℓ (θ_t ω) (θ_t ω) := by
    have hJ_sm : StronglyMeasurable[m₀] (fun ω ↦ decoupledRisk D ℓ (θ_t ω) (θ_t ω)) :=
      (hℓ_sm.integral_kernel_prod_right (κ := Dκ)).comp_measurable hθ_meas.measurable
    exact condExp_of_stronglyMeasurable hm hJ_sm hJ_int
  have hcond_grad :
      P[fun ω ↦ gradℓ (θ_t ω) (Z_next ω) | m₀] =ᵐ[P]
        fun ω ↦ decoupledGrad D gradℓ (θ_t ω) (θ_t ω) :=
    condExp_disintegrate hm hD_meas hθ_meas.measurable hZ_meas hZ_law hgrad_sm hg_int
  have hcond_inner :
      P[fun ω ↦ γ * ⟪decoupledGrad D gradℓ (θ_t ω) (θ_t ω), gradℓ (θ_t ω) (Z_next ω)⟫ | m₀] =ᵐ[P]
        fun ω ↦ γ * ‖decoupledGrad D gradℓ (θ_t ω) (θ_t ω)‖ ^ 2 := by
    have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hgradJ_sm
      hinner_int hg_int (m := m₀)
    filter_upwards [condExp_smul γ (fun ω ↦ ⟪decoupledGrad D gradℓ (θ_t ω) (θ_t ω),
      gradℓ (θ_t ω) (Z_next ω)⟫) m₀, hpull, hcond_grad] with ω hs hp hgω
    change P[γ • fun ω ↦ ⟪decoupledGrad D gradℓ (θ_t ω) (θ_t ω),
      gradℓ (θ_t ω) (Z_next ω)⟫ | m₀] ω = _
    rw [hs, Pi.smul_apply, smul_eq_mul]
    rw [innerSL_apply_apply] at hp
    have hp' : P[fun ω ↦ ⟪decoupledGrad D gradℓ (θ_t ω) (θ_t ω), gradℓ (θ_t ω) (Z_next ω)⟫ | m₀] ω =
        ⟪decoupledGrad D gradℓ (θ_t ω) (θ_t ω), P[fun ω ↦ gradℓ (θ_t ω) (Z_next ω) | m₀] ω⟫ := hp
    rw [hp', hgω, real_inner_self_eq_norm_sq]
  have hcond_sq :
      P[fun ω ↦ (L / 2) * γ ^ 2 * ‖gradℓ (θ_t ω) (Z_next ω)‖ ^ 2 | m₀] =ᵐ[P]
        fun ω ↦ (L / 2) * γ ^ 2 * ∫ z, ‖gradℓ (θ_t ω) z‖ ^ 2 ∂(D (θ_t ω)) := by
    have hdis := condExp_norm_sq_disintegrate hm hD_meas hθ_meas.measurable hZ_meas hZ_law hgrad_sm
      (fun x ↦ (hA2.2.2 x x).1) hbound_int hbound_le
    filter_upwards [condExp_smul ((L / 2) * γ ^ 2)
      (fun ω ↦ ‖gradℓ (θ_t ω) (Z_next ω)‖ ^ 2) m₀, hdis] with ω hs hd
    change P[((L / 2) * γ ^ 2) • fun ω ↦ ‖gradℓ (θ_t ω) (Z_next ω)‖ ^ 2 | m₀] ω = _
    rw [hs, Pi.smul_apply, smul_eq_mul, hd]
  have hadd_ce :
      P[fun ω ↦ decoupledRisk D ℓ (θ_t ω) (θ_t ω) -
          γ * ⟪decoupledGrad D gradℓ (θ_t ω) (θ_t ω), gradℓ (θ_t ω) (Z_next ω)⟫ +
          (L / 2) * γ ^ 2 * ‖gradℓ (θ_t ω) (Z_next ω)‖ ^ 2 | m₀] =ᵐ[P]
        P[fun ω ↦ decoupledRisk D ℓ (θ_t ω) (θ_t ω) -
          γ * ⟪decoupledGrad D gradℓ (θ_t ω) (θ_t ω), gradℓ (θ_t ω) (Z_next ω)⟫ | m₀] +
        P[fun ω ↦ (L / 2) * γ ^ 2 * ‖gradℓ (θ_t ω) (Z_next ω)‖ ^ 2 | m₀] :=
    condExp_add (hJ_int.sub (hinner_int.const_mul γ)) (hg_sq_int.const_mul _) m₀
  have hsub_ce :
      P[fun ω ↦ decoupledRisk D ℓ (θ_t ω) (θ_t ω) -
          γ * ⟪decoupledGrad D gradℓ (θ_t ω) (θ_t ω), gradℓ (θ_t ω) (Z_next ω)⟫ | m₀] =ᵐ[P]
        P[fun ω ↦ decoupledRisk D ℓ (θ_t ω) (θ_t ω) | m₀] -
        P[fun ω ↦ γ * ⟪decoupledGrad D gradℓ (θ_t ω) (θ_t ω), gradℓ (θ_t ω) (Z_next ω)⟫ | m₀] :=
    condExp_sub hJ_int (hinner_int.const_mul γ) m₀
  filter_upwards [hcond_mono, hadd_ce, hsub_ce, hcond_inner, hcond_sq, hbound_le] with
    ω hmω ha hs hin hsq hb
  simp only [Pi.add_apply, Pi.sub_apply] at hmω ha hs ⊢
  rw [ha, hs, hcond_J, hin, hsq] at hmω
  have hL_nn : 0 ≤ L := (hA1.1 (Z_next ω)).nonneg
  have hc_nn : 0 ≤ (L / 2) * γ ^ 2 := by positivity
  have hmul_b : (L / 2) * γ ^ 2 * ∫ z, ‖gradℓ (θ_t ω) z‖ ^ 2 ∂(D (θ_t ω)) ≤
      (L / 2) * γ ^ 2 * (σ₀ ^ 2 + (1 + σ₁ ^ 2) * ‖decoupledGrad D gradℓ (θ_t ω) (θ_t ω)‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hb hc_nn
  have hcoef : (γ / 2) * ‖decoupledGrad D gradℓ (θ_t ω) (θ_t ω)‖ ^ 2 ≤
      (γ - (L / 2) * γ ^ 2 * (1 + σ₁ ^ 2)) * ‖decoupledGrad D gradℓ (θ_t ω) (θ_t ω)‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hstep_b : (L / 2) * γ ^ 2 * (1 + σ₁ ^ 2) = (L * (1 + σ₁ ^ 2) * γ) * (γ / 2) := by ring
    rw [hstep_b]
    nlinarith [mul_le_mul_of_nonneg_right hγ_le (div_nonneg hγ_nn zero_le_two)]
  linarith

/-- **Lemma 2**: under W1 (`Performative.IsEpsilonSensitive D ε`) and W2
(`HasLipschitzLossInData ℓ L₀`), $|J(\theta; \theta_1) - J(\theta; \theta_2)| \le
L_0 \varepsilon \|\theta_1 - \theta_2\|$. -/
theorem abs_decoupledRisk_sub_le_of_w1 {E Z : Type*} [NormedAddCommGroup E]
    [MeasurableSpace Z] [PseudoMetricSpace Z] [OpensMeasurableSpace Z]
    {D : E → Measure Z} [∀ θ, IsProbabilityMeasure (D θ)] {ℓ : E → Z → ℝ} {ε L₀ : ℝ}
    (hW1 : Performative.IsEpsilonSensitive D ε) (hW2 : HasLipschitzLossInData ℓ L₀)
    (hMom : ∀ θ, TauCeti.HasFiniteMoment 1 (D θ))
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    (θ θ₁ θ₂ : E) :
    |decoupledRisk D ℓ θ θ₁ - decoupledRisk D ℓ θ θ₂| ≤ L₀ * ε * ‖θ₁ - θ₂‖ := by
  let K : ℝ≥0 := ⟨L₀, hW2.1⟩
  have hLip : LipschitzWith K (ℓ θ) := LipschitzWith.of_dist_le_mul fun z z' ↦ by
    dsimp only [K]
    rw [Real.dist_eq]
    exact hW2.2 θ z z'
  have hi₁ : Integrable (ℓ θ) (D θ₁) := (hMom θ₁).integrable_of_lipschitzWith hLip
  have hi₂ : Integrable (ℓ θ) (D θ₂) := (hMom θ₂).integrable_of_lipschitzWith hLip
  simpa only [decoupledRisk_def, dist_eq_norm] using
    Performative.abs_integral_sub_integral_le_of_isEpsilonSensitive hW1 hW2.1 (hW2.2 θ) hd hi₁ hi₂

/-- **$\ell_2$-to-$\ell_1$ Lipschitz bridge on $\mathbb{R}^p$**: if $\ell(\theta; \cdot)$ is
$L_0$-Lipschitz in the Euclidean norm (`EuclideanSpace ℝ (Fin p)`), it is also $L_0$-Lipschitz in
the $\ell_1$ norm (`PiLp 1 (fun _ : Fin p ↦ ℝ)`), matching W1's $\ell_1$ metric and W2's
Euclidean norm. -/
theorem lipschitz_l1_of_lipschitz_l2 {p : ℕ} {f : (Fin p → ℝ) → ℝ} {L₀ : ℝ}
    (hL₀ : 0 ≤ L₀)
    (hf : ∀ z z' : EuclideanSpace ℝ (Fin p), |f z.ofLp - f z'.ofLp| ≤ L₀ * dist z z')
    (z z' : PiLp 1 (fun _ : Fin p ↦ ℝ)) :
    |f z.ofLp - f z'.ofLp| ≤ L₀ * dist z z' := by
  let z2 : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 z.ofLp
  let z2' : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 z'.ofLp
  have hnorm : dist z2 z2' ≤ dist z z' := by
    rw [PiLp.dist_eq_of_L2, PiLp.dist_eq_of_L1]
    have hsq : ∑ i : Fin p, dist (z2 i) (z2' i) ^ 2 ≤ (∑ i : Fin p, dist (z i) (z' i)) ^ 2 := by
      have h_el : ∀ i : Fin p, 0 ≤ dist (z i) (z' i) := fun _ ↦ dist_nonneg
      have hsum := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
        (f := fun i : Fin p ↦ dist (z i) (z' i)) (fun i _ ↦ h_el i)
      simpa [z2, z2'] using hsum
    exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ dist_nonneg, hsq⟩
  exact (hf z2 z2').trans (mul_le_mul_of_nonneg_left hnorm hL₀)

/-- **Lemma 3**: under C1 (`IsTVSensitive D ε`) and C2 (`HasBoundedLoss ℓ lMax`),
if $z \mapsto \ell(\theta; z)$ is measurable, then $|J(\theta; \theta_1) - J(\theta; \theta_2)| \le
2 \ell_{\max} \varepsilon \|\theta_1 - \theta_2\|$. -/
theorem abs_decoupledRisk_sub_le_of_tv {E Z : Type*} [NormedAddCommGroup E] [MeasurableSpace Z]
    {D : E → Measure Z} [∀ θ, IsProbabilityMeasure (D θ)] {ℓ : E → Z → ℝ} {ε lMax : ℝ}
    (hC1 : IsTVSensitive D ε) (hC2 : HasBoundedLoss ℓ lMax)
    {θ : E} (hℓ_meas : Measurable (ℓ θ)) (θ₁ θ₂ : E) :
    |decoupledRisk D ℓ θ θ₁ - decoupledRisk D ℓ θ θ₂| ≤ 2 * lMax * ε * ‖θ₁ - θ₂‖ := by
  have hint : ∀ (m : Measure Z) [IsFiniteMeasure m], Integrable (ℓ θ) m := fun _ _ ↦
    Integrable.of_bound hℓ_meas.aestronglyMeasurable lMax
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hC2.2 θ z)
  have hbd : ∀ (m : Measure Z) [IsFiniteMeasure m], |∫ z, ℓ θ z ∂m| ≤ lMax * m.real univ :=
    fun m _ ↦ by
      simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := m) (f := ℓ θ)
        (C := lMax) (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hC2.2 θ z)
  have : IsFiniteMeasure (D θ₁ ⊓ D θ₂) := isFiniteMeasure_of_le (D θ₁) inf_le_left
  have hdec : ∀ {a b : Measure Z} [IsFiniteMeasure a] [IsFiniteMeasure b], b ≤ a →
      ∫ z, ℓ θ z ∂a = (∫ z, ℓ θ z ∂(a - b)) + ∫ z, ℓ θ z ∂b := fun {a b} _ _ hle ↦ by
    conv_lhs => rw [← Measure.sub_add_cancel_of_le hle]
    exact integral_add_measure (hint _) (hint _)
  have htv_eq : tvDist (D θ₁) (D θ₂) =
      (D θ₁ - D θ₁ ⊓ D θ₂).real univ + (D θ₂ - D θ₁ ⊓ D θ₂).real univ :=
    ProbabilityTheory.tvDist_eq_sub_inf_real_univ_add
  have hle_tv : |decoupledRisk D ℓ θ θ₁ - decoupledRisk D ℓ θ θ₂| ≤
      lMax * tvDist (D θ₁) (D θ₂) := by
    rw [decoupledRisk_def, decoupledRisk_def,
      hdec (inf_le_left (a := D θ₁) (b := D θ₂)),
      hdec (inf_le_right (a := D θ₁) (b := D θ₂)),
      add_sub_add_right_eq_sub, htv_eq, mul_add]
    exact (abs_sub _ _).trans (add_le_add (hbd _) (hbd _))
  have hC1_le : tvDist (D θ₁) (D θ₂) ≤ 2 * ε * ‖θ₁ - θ₂‖ := by
    have h := hC1.2 θ₁ θ₂
    rw [dist_eq_norm] at h
    linarith
  calc
    |decoupledRisk D ℓ θ θ₁ - decoupledRisk D ℓ θ θ₂|
        ≤ lMax * tvDist (D θ₁) (D θ₂) := hle_tv
    _ ≤ lMax * (2 * ε * ‖θ₁ - θ₂‖) := mul_le_mul_of_nonneg_left hC1_le hC2.1
    _ = 2 * lMax * ε * ‖θ₁ - θ₂‖ := by ring

/-- **Remark (L379, first inequality)**: on a space of diameter at most `diamZ`,
$W_1(\mu, \nu) \le \mathrm{diam}(\mathsf{Z}) \cdot \delta_{\mathrm{TV}}(\mu, \nu)$. -/
theorem wassersteinEDist_le_diam_mul_tvDist {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    [MeasurableEq Z] (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    {diamZ : ℝ} (hdiam_nn : 0 ≤ diamZ) (hdiam : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ diamZ)
    (μ ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (TauCeti.wassersteinEDist 1 μ ν).toReal ≤ diamZ * (tvDist μ ν / 2) := by
  have hD : ∀ x y : Z, edist x y ≤ ENNReal.ofReal diamZ := fun x y ↦ by
    rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hdiam x y)
  have h2 := MeasureTheory.two_mul_wassersteinEDist_one_le_mul_etvDist (μ := μ) (ν := ν)
    hd hD ENNReal.ofReal_ne_top (by rw [measure_univ (μ := μ), measure_univ (μ := ν)])
  have h2r := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (etvDist_ne_top μ ν)) h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hdiam_nn] at h2r
  change 2 * (TauCeti.wassersteinEDist 1 μ ν).toReal ≤ diamZ * tvDist μ ν at h2r
  linarith

/-- **Remark (L379, second inequality)**: $\mathrm{diam}(\mathsf{Z}) \cdot \delta_{\mathrm{TV}}
(\mu, \nu) \le \frac{\mathrm{diam}(\mathsf{Z})}{2} \sqrt{\chi^2(\mu \Vert \nu)}$ whenever
$\chi^2(\mu \Vert \nu) < \infty$. -/
theorem diam_mul_tvDist_le_half_diam_mul_sqrt_chiSqDiv {Z : Type*} [MeasurableSpace Z]
    {diamZ : ℝ} (hdiam_nn : 0 ≤ diamZ)
    {μ ν : Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hchi : InformationTheory.chiSqDiv μ ν ≠ ∞) :
    diamZ * (tvDist μ ν / 2) ≤ (diamZ / 2) * Real.sqrt (InformationTheory.chiSqDiv μ ν).toReal := by
  have hsq := InformationTheory.etvDist_sq_le_chiSqDiv (μ := μ) (ν := ν)
  have hsq_r := ENNReal.toReal_mono hchi hsq
  rw [ENNReal.toReal_pow] at hsq_r
  change (tvDist μ ν) ^ 2 ≤ (InformationTheory.chiSqDiv μ ν).toReal at hsq_r
  have htv_le : tvDist μ ν ≤ Real.sqrt (InformationTheory.chiSqDiv μ ν).toReal :=
    Real.le_sqrt_of_sq_le hsq_r
  nlinarith [div_nonneg hdiam_nn zero_le_two]

end CoreLemmas

end Papers.arxiv_2405_17922

end
