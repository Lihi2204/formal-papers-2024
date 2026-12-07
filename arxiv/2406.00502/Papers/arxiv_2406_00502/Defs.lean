module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Phuc Hau Luu, Hanlin Yu, Bernardo
   Williams, Petrus Mikkola, Marcelo Hartmann, Kai Puolamäki, Arto Klami,
   "Non-geodesically-convex optimization in the Wasserstein space", arXiv:2406.00502v3,
   https://arxiv.org/abs/2406.00502. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import TauCeti.Analysis.Convex.Subdifferential
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Brenier
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Subdifferential
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.TangentSpace
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Core Definitions for Difference-of-Convex Optimization in the Wasserstein Space

This module formalizes the ambient Wasserstein geometry, Brenier optimal transport map interface,
subdifferential calculus, difference-of-convex (DC) objective functionals, semi Forward-Backward
Euler discretization, stationarity measures, and standing assumptions for optimization in the
quadratic Wasserstein space over $\mathbb{R}^d$.

## Main declarations

* `Papers.«arxiv-2406.00502».EucSpace`, `Papers.«arxiv-2406.00502».WSpace`,
  `Papers.«arxiv-2406.00502».wMeasure`, `Papers.«arxiv-2406.00502».IsAbsCont`: Euclidean ground
  space $\mathbb{R}^d$, quadratic Wasserstein space $\mathcal{P}_2(\mathbb{R}^d)$, underlying Borel
  probability measure, and Lebesgue-absolutely-continuous laws $\mathcal{P}_{2,\mathrm{abs}}$.
* `Papers.«arxiv-2406.00502».secondMoment`, `Papers.«arxiv-2406.00502».wSecondMoment`,
  `Papers.«arxiv-2406.00502».HasQuadraticGrowth`, `Papers.«arxiv-2406.00502».pushforwardWSpace`:
  second moments $\mathfrak{m}_2(\mu)$, quadratic growth of potentials, and $L^2$ pushforwards.
* `Papers.«arxiv-2406.00502».optimalTransportMap`, `Papers.«arxiv-2406.00502».ConvergesNarrowly`:
  Brenier optimal transport map $T_\mu^\nu$ and narrow convergence in $\mathcal{P}_2(\mathbb{R}^d)$.
* `Papers.«arxiv-2406.00502».wassersteinTangentSpace`, `Papers.«arxiv-2406.00502».frechetSubdiff`,
  `Papers.«arxiv-2406.00502».strongFrechetSubdiff`, `Papers.«arxiv-2406.00502».frechetSuperdiff`,
  `Papers.«arxiv-2406.00502».IsConvexAlongGeneralizedGeodesics`: Wasserstein tangent space,
  subdifferentials, Wasserstein differentiability, and convexity along generalized geodesics.
* `Papers.«arxiv-2406.00502».potentialFunctional`, `Papers.«arxiv-2406.00502».dcObjective`,
  `Papers.«arxiv-2406.00502».jko`, `Papers.«arxiv-2406.00502».MainProblemAssumptions`,
  `Papers.«arxiv-2406.00502».IsCriticalPoint`, `Papers.«arxiv-2406.00502».IsSemiFBEulerSeq`,
  `Papers.«arxiv-2406.00502».wassersteinGradMapping`,
  `Papers.«arxiv-2406.00502».frechetSubdiffDistZero`,
  `Papers.«arxiv-2406.00502».HasUniformlyBoundedHessian`,
  `Papers.«arxiv-2406.00502».SatisfiesWassersteinLojasiewicz`: DC problem setting, semi
  Forward-Backward Euler scheme, gradient mapping, and Wasserstein Łojasiewicz inequality.

## Source correspondence

* `arXiv:2406.00502v3` (`plain.tex`, Sections 1–4): `\label{eq:mainoptproblem}`,
  `\label{subsect:optimaltransport}`, `\label{subsect:subdiffcalwass}`,
  `\label{subsect:optiminwassspace}`, `\label{def:generalgeo}`, `\label{eq:jkoscheme}`,
  `\label{eq:semiFBEuler}`, `\label{assum_main}`, `\label{subsect:optcharac}`,
  `\label{assump:measurable}`, `\label{assmption:HHessian}`, `\label{assump:lojaciewicz}`.
-/

public section

namespace Papers.arxiv_2406_00502

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction Gradient RealInnerProductSpace

/-! ### Section 1: Ambient Euclidean and Wasserstein carriers -/

/-- Ambient $d$-dimensional Euclidean space $\mathbb{R}^d$ equipped with the $L^2$ norm. -/
abbrev EucSpace (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The quadratic Wasserstein space $\mathcal{P}_2(\mathbb{R}^d)$ of Borel probability measures
with finite second moment. -/
abbrev WSpace (d : ℕ) : Type := TauCeti.WassersteinSpace 2 (EucSpace d)

/-- Underlying Borel measure on $\mathbb{R}^d$ associated with
$\mu \in \mathcal{P}_2(\mathbb{R}^d)$. -/
noncomputable def wMeasure {d : ℕ} (μ : WSpace d) : Measure (EucSpace d) :=
  ((μ : ProbabilityMeasure (EucSpace d)) : Measure (EucSpace d))

theorem wMeasure_def {d : ℕ} (μ : WSpace d) :
    wMeasure μ = ((μ : ProbabilityMeasure (EucSpace d)) : Measure (EucSpace d)) := by rfl

/-- Every law in $\mathcal{P}_2(\mathbb{R}^d)$ is a Borel probability measure. -/
instance instIsProbabilityMeasure_wMeasure {d : ℕ} (μ : WSpace d) :
    IsProbabilityMeasure (wMeasure μ) := by
  rw [wMeasure_def]
  infer_instance

@[simp]
theorem wMeasure_mk {d : ℕ} (μ : ProbabilityMeasure (EucSpace d))
    (hμ : TauCeti.HasFiniteMoment 2 (μ : Measure (EucSpace d))) :
    wMeasure (TauCeti.WassersteinSpace.mk μ hμ) = (μ : Measure (EucSpace d)) := by
  rw [wMeasure_def, TauCeti.WassersteinSpace.coe_mk]

/-- Two points of $\mathcal{P}_2(\mathbb{R}^d)$ with the same underlying Borel measure coincide. -/
theorem wMeasure_injective {d : ℕ} : Function.Injective (wMeasure (d := d)) := fun _ _ h ↦
  TauCeti.WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective h)

@[simp]
theorem wMeasure_eq_iff {d : ℕ} {μ ν : WSpace d} : wMeasure μ = wMeasure ν ↔ μ = ν :=
  wMeasure_injective.eq_iff

/-- Dirac law $\delta_x \in \mathcal{P}_2(\mathbb{R}^d)$ concentrated at $x \in \mathbb{R}^d$. -/
noncomputable def diracWSpace {d : ℕ} (x : EucSpace d) : WSpace d :=
  TauCeti.WassersteinSpace.mk (MeasureTheory.diracProba x) <| by
    simp only [MeasureTheory.diracProba, ProbabilityMeasure.coe_mk]
    rw [TauCeti.hasFiniteMoment_iff_wassersteinEDist_dirac_ne_top measurable_edist x]
    simp [TauCeti.wassersteinEDist_self]

@[simp]
theorem wMeasure_diracWSpace {d : ℕ} (x : EucSpace d) :
    wMeasure (diracWSpace x) = Measure.dirac x := by
  unfold diracWSpace
  rw [wMeasure_mk]
  rfl

/-- The identity map belongs to $L^2(\mathbb{R}^d, \mu)$ for every
$\mu \in \mathcal{P}_2(\mathbb{R}^d)$. -/
theorem memLp_id_wMeasure {d : ℕ} (μ : WSpace d) : MemLp id 2 (wMeasure μ) := by
  rw [wMeasure_def]
  exact μ.hasFiniteMoment.memLp_id

/-- The squared Euclidean norm is $\mu$-integrable for every
$\mu \in \mathcal{P}_2(\mathbb{R}^d)$. -/
theorem integrable_norm_sq_wMeasure {d : ℕ} (μ : WSpace d) :
    Integrable (fun x : EucSpace d ↦ ‖x‖ ^ 2) (wMeasure μ) :=
  (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 (memLp_id_wMeasure μ)

/-- Absolute continuity $\mu \ll \mathscr{L}^d$ defining
$\mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$. -/
def IsAbsCont {d : ℕ} (μ : WSpace d) : Prop :=
  wMeasure μ ≪ (volume : Measure (EucSpace d))

theorem isAbsCont_def {d : ℕ} (μ : WSpace d) :
    IsAbsCont μ = (wMeasure μ ≪ (volume : Measure (EucSpace d))) := by rfl

@[simp]
theorem isAbsCont_iff {d : ℕ} {μ : WSpace d} :
    IsAbsCont μ ↔ wMeasure μ ≪ (volume : Measure (EucSpace d)) := by rfl

/-- Extended-nonnegative second moment $\mathfrak{m}_2(\mu) := \int \|x\|^2\,d\mu(x)$ of a Borel
probability measure on $\mathbb{R}^d$. -/
noncomputable def secondMoment {d : ℕ} (μ : ProbabilityMeasure (EucSpace d)) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(μ : Measure (EucSpace d))

theorem secondMoment_def {d : ℕ} (μ : ProbabilityMeasure (EucSpace d)) :
    secondMoment μ = ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(μ : Measure (EucSpace d)) := by rfl

/-- Finite real-valued second moment $\mathfrak{m}_2(\mu) := \int \|x\|^2\,d\mu(x)$ on
$\mathcal{P}_2(\mathbb{R}^d)$. -/
noncomputable def wSecondMoment {d : ℕ} (μ : WSpace d) : ℝ :=
  ∫ x, ‖x‖ ^ 2 ∂(wMeasure μ)

theorem wSecondMoment_def {d : ℕ} (μ : WSpace d) :
    wSecondMoment μ = ∫ x, ‖x‖ ^ 2 ∂(wMeasure μ) := by rfl

/-- Nonnegativity of the second moment $\mathfrak{m}_2(\mu)$. -/
theorem wSecondMoment_nonneg {d : ℕ} (μ : WSpace d) : 0 ≤ wSecondMoment μ := by
  rw [wSecondMoment_def]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Identity between `secondMoment` and `ENNReal.ofReal (wSecondMoment μ)` on
$\mathcal{P}_2(\mathbb{R}^d)$. -/
theorem secondMoment_coe_eq_ofReal_wSecondMoment {d : ℕ} (μ : WSpace d) :
    secondMoment (μ : ProbabilityMeasure (EucSpace d)) = ENNReal.ofReal (wSecondMoment μ) := by
  rw [secondMoment_def, wSecondMoment_def, ← wMeasure_def,
    ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_wMeasure μ)
      (.of_forall fun _ ↦ sq_nonneg _)]

/-- Finiteness of `secondMoment` for every law in $\mathcal{P}_2(\mathbb{R}^d)$. -/
theorem secondMoment_coe_ne_top {d : ℕ} (μ : WSpace d) :
    secondMoment (μ : ProbabilityMeasure (EucSpace d)) ≠ ∞ := by
  rw [secondMoment_coe_eq_ofReal_wSecondMoment]
  exact ENNReal.ofReal_ne_top

/-- The real value of `secondMoment` on $\mathcal{P}_2(\mathbb{R}^d)$ equals `wSecondMoment`. -/
@[simp]
theorem toReal_secondMoment_coe {d : ℕ} (μ : WSpace d) :
    (secondMoment (μ : ProbabilityMeasure (EucSpace d))).toReal = wSecondMoment μ := by
  rw [secondMoment_coe_eq_ofReal_wSecondMoment, ENNReal.toReal_ofReal (wSecondMoment_nonneg μ)]

/-- Continuity of the second moment $\mu \mapsto \mathfrak{m}_2(\mu)$ with respect to the
Wasserstein metric on $\mathcal{P}_2(\mathbb{R}^d)$. -/
theorem continuous_wSecondMoment {d : ℕ} : Continuous (wSecondMoment (d := d)) := by
  have h := TauCeti.WassersteinSpace.continuous_integral_dist_rpow (p := 2) (0 : EucSpace d)
  convert h using 1
  ext μ
  rw [wSecondMoment_def, wMeasure_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [dist_zero_right]

/-- Quadratic growth condition $|f(x)| \le a(\|x\|^2 + 1)$ for $f : \mathbb{R}^d \to \mathbb{R}$. -/
def HasQuadraticGrowth {d : ℕ} (f : EucSpace d → ℝ) : Prop :=
  ∃ a > (0 : ℝ), ∀ x : EucSpace d, |f x| ≤ a * (‖x‖ ^ 2 + 1)

theorem hasQuadraticGrowth_def {d : ℕ} (f : EucSpace d → ℝ) :
    HasQuadraticGrowth f = (∃ a > (0 : ℝ), ∀ x : EucSpace d, |f x| ≤ a * (‖x‖ ^ 2 + 1)) := by rfl

@[simp]
theorem hasQuadraticGrowth_iff {d : ℕ} {f : EucSpace d → ℝ} :
    HasQuadraticGrowth f ↔ ∃ a > (0 : ℝ), ∀ x : EucSpace d, |f x| ≤ a * (‖x‖ ^ 2 + 1) := by rfl

/-- Every $\mu$-a.e. strongly measurable function with quadratic growth is $\mu$-integrable for
$\mu \in \mathcal{P}_2(\mathbb{R}^d)$. -/
theorem HasQuadraticGrowth.integrable {d : ℕ} {f : EucSpace d → ℝ} (hf : HasQuadraticGrowth f)
    (μ : WSpace d) (hmeas : AEStronglyMeasurable f (wMeasure μ)) :
    Integrable f (wMeasure μ) := by
  obtain ⟨a, _, ha⟩ := hf
  have hdom : Integrable (fun x : EucSpace d ↦ a * (‖x‖ ^ 2 + 1)) (wMeasure μ) :=
    ((integrable_norm_sq_wMeasure μ).add (integrable_const 1)).const_mul a
  exact hdom.mono' hmeas (.of_forall fun x ↦ (Real.norm_eq_abs (f x)).trans_le (ha x))

/-- Closure of quadratic growth under pointwise subtraction. -/
theorem HasQuadraticGrowth.sub {d : ℕ} {f g : EucSpace d → ℝ}
    (hf : HasQuadraticGrowth f) (hg : HasQuadraticGrowth g) :
    HasQuadraticGrowth (fun x ↦ f x - g x) := by
  obtain ⟨a, ha, hfa⟩ := hf
  obtain ⟨b, hb, hgb⟩ := hg
  refine ⟨a + b, add_pos ha hb, fun x ↦ ?_⟩
  calc |f x - g x| ≤ |f x| + |g x| := abs_sub (f x) (g x)
    _ ≤ a * (‖x‖ ^ 2 + 1) + b * (‖x‖ ^ 2 + 1) := add_le_add (hfa x) (hgb x)
    _ = (a + b) * (‖x‖ ^ 2 + 1) := by ring

/-- Pushforward $T_\# \mu \in \mathcal{P}_2(\mathbb{R}^d)$ of $\mu \in \mathcal{P}_2(\mathbb{R}^d)$
along a map $T \in L^2(\mathbb{R}^d, \mathbb{R}^d, \mu)$. -/
noncomputable def pushforwardWSpace {d : ℕ} (μ : WSpace d) (T : EucSpace d → EucSpace d)
    (hT : AEMeasurable T (wMeasure μ)) (hL2 : MemLp T 2 (wMeasure μ)) : WSpace d :=
  TauCeti.WassersteinSpace.mk ⟨(wMeasure μ).map T, inferInstance⟩ <| by
    change TauCeti.HasFiniteMoment 2 ((wMeasure μ).map T)
    rw [TauCeti.hasFiniteMoment_map_iff_memLp_edist hT 0]
    exact (memLp_congr_eNorm hL2.aestronglyMeasurable
      (measurable_edist_left.comp_aemeasurable hT).aestronglyMeasurable
      (.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub])).1 hL2

@[simp]
theorem wMeasure_pushforwardWSpace {d : ℕ} (μ : WSpace d) (T : EucSpace d → EucSpace d)
    (hT : AEMeasurable T (wMeasure μ)) (hL2 : MemLp T 2 (wMeasure μ)) :
    wMeasure (pushforwardWSpace μ T hT hL2) = (wMeasure μ).map T := by
  exact wMeasure_mk ⟨(wMeasure μ).map T, inferInstance⟩ _

/-- Almost-everywhere equal $L^2(\mu)$ transport maps induce the same pushforward in
$\mathcal{P}_2(\mathbb{R}^d)$. -/
theorem pushforwardWSpace_congr_ae {d : ℕ} {μ : WSpace d} {T₁ T₂ : EucSpace d → EucSpace d}
    {hT₁ : AEMeasurable T₁ (wMeasure μ)} {hL2₁ : MemLp T₁ 2 (wMeasure μ)}
    {hT₂ : AEMeasurable T₂ (wMeasure μ)} {hL2₂ : MemLp T₂ 2 (wMeasure μ)}
    (h : T₁ =ᵐ[wMeasure μ] T₂) :
    pushforwardWSpace μ T₁ hT₁ hL2₁ = pushforwardWSpace μ T₂ hT₂ hL2₂ := by
  apply wMeasure_injective
  simp only [wMeasure_pushforwardWSpace]
  exact Measure.map_congr h

/-! ### Section 2: Brenier optimal transport map and narrow convergence -/

private lemma brenier_exists {d : ℕ} {μ : WSpace d} (hμ : IsAbsCont μ) (ν : WSpace d) :
    ∃ u : EucSpace d → EReal, Convex ℝ {p : EucSpace d × ℝ | u p.1 ≤ p.2} ∧
      LowerSemicontinuous u ∧ (∀ x, u x ≠ ⊥) ∧
      (∀ᵐ x ∂(wMeasure μ), (∀ᶠ x' in 𝓝 x, u x' ≠ ⊤) ∧
        DifferentiableAt ℝ (fun x' ↦ (u x').toReal) x) ∧
      TauCeti.IsKantorovichOptimalTransportMap
        (fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        (wMeasure μ) (wMeasure ν) (gradient fun x ↦ (u x).toReal) ∧
      (∀ π, TauCeti.IsOptimalCoupling (fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        π (wMeasure μ) (wMeasure ν) ↔
        π = TauCeti.graphPlan (gradient fun x ↦ (u x).toReal) (wMeasure μ)) ∧
      ∀ S : EucSpace d → EucSpace d,
        TauCeti.IsKantorovichOptimalTransportMap
          (fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) (wMeasure μ) (wMeasure ν) S →
          S =ᵐ[wMeasure μ] gradient fun x ↦ (u x).toReal :=
  TauCeti.exists_isKantorovichOptimalTransportMap_gradient (ρ := (volume : Measure (EucSpace d)))
    hμ (by simpa only [← wMeasure_def] using TauCeti.transportCost_norm_sub_sq_div_two_ne_top μ ν)

/-- Brenier optimal Monge map $T_\mu^\nu : \mathbb{R}^d \to \mathbb{R}^d$ transporting $\mu$ to
$\nu$ for $\mu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$ and
$\nu \in \mathcal{P}_2(\mathbb{R}^d)$, defined as the gradient of a convex lower semicontinuous
potential when $\mu \ll \mathscr{L}^d$ and $0$ otherwise. -/
noncomputable def optimalTransportMap {d : ℕ} (μ ν : WSpace d) : EucSpace d → EucSpace d :=
  @dite _ (IsAbsCont μ) (Classical.dec _)
    (fun hμ ↦ gradient fun x : EucSpace d ↦ ((brenier_exists hμ ν).choose x).toReal)
    (fun _ ↦ 0)

private lemma optimalTransportMap_of_isAbsCont {d : ℕ} {μ : WSpace d} (hμ : IsAbsCont μ)
    (ν : WSpace d) :
    optimalTransportMap μ ν =
      gradient fun x : EucSpace d ↦ ((brenier_exists hμ ν).choose x).toReal := by
  unfold optimalTransportMap
  split_ifs
  rfl

/-- The Brenier optimal transport map $T_\mu^\nu$ is Borel measurable. -/
theorem measurable_optimalTransportMap {d : ℕ} (μ ν : WSpace d) :
    Measurable (optimalTransportMap μ ν) := by
  classical
  unfold optimalTransportMap
  split_ifs with hμ
  · exact TauCeti.measurable_gradient _
  · exact measurable_const

/-- For $\mu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$, $T_\mu^\nu$ attains the Kantorovich
optimal transport cost for $\frac{1}{2}\|x - y\|^2$. -/
theorem IsAbsCont.isKantorovichOptimalTransportMap {d : ℕ} {μ : WSpace d} (hμ : IsAbsCont μ)
    (ν : WSpace d) :
    TauCeti.IsKantorovichOptimalTransportMap
      (fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      (wMeasure μ) (wMeasure ν) (optimalTransportMap μ ν) := by
  rw [optimalTransportMap_of_isAbsCont hμ ν]
  exact (brenier_exists hμ ν).choose_spec.2.2.2.2.1

/-- For $\mu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$, $T_\mu^\nu$ pushes $\mu$ to $\nu$. -/
theorem IsAbsCont.hasLaw_optimalTransportMap {d : ℕ} {μ : WSpace d} (hμ : IsAbsCont μ)
    (ν : WSpace d) :
    ProbabilityTheory.HasLaw (optimalTransportMap μ ν) (wMeasure ν) (wMeasure μ) :=
  (hμ.isKantorovichOptimalTransportMap ν).toHasLaw

/-- Pushforward identity $(T_\mu^\nu)_\# \mu = \nu$ for
$\mu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$. -/
theorem IsAbsCont.map_optimalTransportMap {d : ℕ} {μ : WSpace d} (hμ : IsAbsCont μ)
    (ν : WSpace d) :
    (wMeasure μ).map (optimalTransportMap μ ν) = wMeasure ν :=
  (hμ.hasLaw_optimalTransportMap ν).map_eq

/-- For $\mu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$,
$T_\mu^\nu \in L^2(\mathbb{R}^d, \mathbb{R}^d, \mu)$. -/
theorem IsAbsCont.memLp_optimalTransportMap {d : ℕ} {μ : WSpace d} (hμ : IsAbsCont μ)
    (ν : WSpace d) :
    MemLp (optimalTransportMap μ ν) 2 (wMeasure μ) :=
  TauCeti.memLp_of_hasFiniteMoment_map (measurable_optimalTransportMap μ ν).aemeasurable <| by
    rw [hμ.map_optimalTransportMap ν, wMeasure_def]
    exact ν.hasFiniteMoment

/-- Bundled pushforward identity $(T_\mu^\nu)_\# \mu = \nu$ in $\mathcal{P}_2(\mathbb{R}^d)$ for
$\mu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$. -/
theorem IsAbsCont.pushforwardWSpace_optimalTransportMap {d : ℕ} {μ : WSpace d} (hμ : IsAbsCont μ)
    (ν : WSpace d) (hT : AEMeasurable (optimalTransportMap μ ν) (wMeasure μ))
    (hL2 : MemLp (optimalTransportMap μ ν) 2 (wMeasure μ)) :
    pushforwardWSpace μ (optimalTransportMap μ ν) hT hL2 = ν :=
  wMeasure_injective <| (wMeasure_pushforwardWSpace μ _ hT hL2).trans (hμ.map_optimalTransportMap ν)

/-- Uniqueness of the optimal quadratic coupling out of
$\mu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$: the unique optimal coupling is the
deterministic graph plan $(I, T_\mu^\nu)_\# \mu$. -/
theorem IsAbsCont.isOptimalCoupling_iff_eq_graphPlan {d : ℕ} {μ : WSpace d} (hμ : IsAbsCont μ)
    (ν : WSpace d) {π : Measure (EucSpace d × EucSpace d)} :
    TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2 ^ (2 : ℝ)) π (wMeasure μ) (wMeasure ν) ↔
      π = TauCeti.graphPlan (optimalTransportMap μ ν) (wMeasure μ) := by
  have hiff :
      TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2 ^ (2 : ℝ)) π (wMeasure μ) (wMeasure ν) ↔
        TauCeti.IsOptimalCoupling (fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) π
          (wMeasure μ) (wMeasure ν) :=
    ⟨TauCeti.isOptimalCoupling_norm_sub_sq_div_two_of_edist_rpow_two,
      TauCeti.isOptimalCoupling_edist_rpow_two_of_norm_sub_sq_div_two⟩
  rw [hiff, optimalTransportMap_of_isAbsCont hμ ν]
  exact (brenier_exists hμ ν).choose_spec.2.2.2.2.2.1 π

/-- Monge representation of the squared Wasserstein distance:
$W_2^2(\mu, \nu) = \int \|x - T_\mu^\nu(x)\|^2\,d\mu(x)$ when $\mu \ll \mathscr{L}^d$. -/
theorem IsAbsCont.dist_sq_eq_integral_optimalTransportMap {d : ℕ} {μ : WSpace d} (hμ : IsAbsCont μ)
    (ν : WSpace d) :
    dist μ ν ^ 2 = ∫ x, ‖x - optimalTransportMap μ ν x‖ ^ 2 ∂(wMeasure μ) := by
  have hopt : TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2 ^ (2 : ℝ))
      (TauCeti.graphPlan (optimalTransportMap μ ν) (wMeasure μ)) (wMeasure μ) (wMeasure ν) :=
    (hμ.isOptimalCoupling_iff_eq_graphPlan ν).2 rfl
  rw [wMeasure_def, wMeasure_def] at hopt
  rw [TauCeti.WassersteinSpace.dist_sq_eq_integral hopt, ← wMeasure_def,
    TauCeti.integral_graphPlan (measurable_optimalTransportMap μ ν).aemeasurable (by fun_prop)]

/-- Brenier identification of optimal Monge maps: any transport map $T$ from $\mu \ll \mathscr{L}^d$
to $\nu$ selecting $\mu$-a.e. subgradients of an extended-real potential agrees $\mu$-a.e. with
$T_\mu^\nu$. -/
theorem IsAbsCont.optimalTransportMap_ae_eq_of_ae_mem_subdifferential {d : ℕ} {μ ν : WSpace d}
    (hμ : IsAbsCont μ) {T : EucSpace d → EucSpace d}
    (hT : ProbabilityTheory.HasLaw T (wMeasure ν) (wMeasure μ))
    (hsub : ∃ u : EucSpace d → EReal,
      ∀ᵐ x ∂(wMeasure μ), T x ∈ TauCeti.subdifferential (innerₗ (EucSpace d)) u x) :
    T =ᵐ[wMeasure μ] optimalTransportMap μ ν := by
  obtain ⟨u, hu⟩ := hsub
  have hK := TauCeti.isKantorovichOptimalTransportMap_of_ae_mem_subdifferential
    (memLp_id_wMeasure μ) (memLp_id_wMeasure ν) hT hu
  rw [optimalTransportMap_of_isAbsCont hμ ν]
  exact (brenier_exists hμ ν).choose_spec.2.2.2.2.2.2 T hK

/-- For $\mu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$, the self-transport map $T_\mu^\mu$
coincides $\mu$-almost everywhere with the identity. -/
theorem IsAbsCont.optimalTransportMap_self_ae_eq_id {d : ℕ} {μ : WSpace d} (hμ : IsAbsCont μ) :
    optimalTransportMap μ μ =ᵐ[wMeasure μ] id := by
  symm
  refine hμ.optimalTransportMap_ae_eq_of_ae_mem_subdifferential
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
    ⟨fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal), .of_forall fun x ↦ ?_⟩
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro y
  have hsq : 0 ≤ ‖y - x‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at hsq
  simp only [innerₗ_apply_apply, id_eq]
  linarith [inner_sub_left (𝕜 := ℝ) y x x, real_inner_self_eq_norm_sq x, real_inner_comm x y]

/-- Between two absolutely continuous laws
$\mu, \nu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$, the Brenier maps satisfy
$T_\mu^\nu \circ T_\nu^\mu = I$ $\nu$-almost everywhere. -/
theorem IsAbsCont.optimalTransportMap_comp_ae_eq_id {d : ℕ} {μ ν : WSpace d}
    (hμ : IsAbsCont μ) (hν : IsAbsCont ν) :
    optimalTransportMap μ ν ∘ optimalTransportMap ν μ =ᵐ[wMeasure ν] id := by
  obtain ⟨u, _, _, _, _, _, hT₁, hT₂, -, hinv⟩ :=
    TauCeti.exists_isKantorovichOptimalTransportMap_gradient_and_gradient_fenchelConjugate
      (ρ := (volume : Measure (EucSpace d))) hμ hν
      (by simpa only [← wMeasure_def] using TauCeti.transportCost_norm_sub_sq_div_two_ne_top μ ν)
  have h1 : (gradient fun x ↦ (u x).toReal) =ᵐ[wMeasure μ] optimalTransportMap μ ν := by
    rw [optimalTransportMap_of_isAbsCont hμ ν]
    exact (brenier_exists hμ ν).choose_spec.2.2.2.2.2.2 _ hT₁
  have h2 : (gradient fun y ↦ (TauCeti.fenchelConjugate (innerₗ (EucSpace d)) u y).toReal)
      =ᵐ[wMeasure ν] optimalTransportMap ν μ := by
    rw [optimalTransportMap_of_isAbsCont hν μ]
    exact (brenier_exists hν μ).choose_spec.2.2.2.2.2.2 _ hT₂
  have hmp : MeasurePreserving (optimalTransportMap ν μ) (wMeasure ν) (wMeasure μ) :=
    ⟨measurable_optimalTransportMap ν μ, hν.map_optimalTransportMap μ⟩
  filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp h1, h2, hinv] with y hy₁ hy₂ hy₃
  simp only [Function.comp_apply] at hy₁ hy₃ ⊢
  rw [← hy₁, ← hy₂, hy₃]

/-- Narrow convergence $\mu_n \xrightarrow{\mathrm{n}} \mu$ in $\mathcal{P}_2(\mathbb{R}^d)$,
tested against all bounded continuous functions $\varphi \in C_b(\mathbb{R}^d)$. -/
def ConvergesNarrowly {d : ℕ} (μs : ℕ → WSpace d) (μ : WSpace d) : Prop :=
  ∀ φ : EucSpace d →ᵇ ℝ,
    Filter.Tendsto (fun n ↦ ∫ x, φ x ∂(wMeasure (μs n))) Filter.atTop (𝓝 (∫ x, φ x ∂(wMeasure μ)))

theorem convergesNarrowly_def {d : ℕ} (μs : ℕ → WSpace d) (μ : WSpace d) :
    ConvergesNarrowly μs μ = ∀ φ : EucSpace d →ᵇ ℝ,
      Filter.Tendsto (fun n ↦ ∫ x, φ x ∂(wMeasure (μs n))) Filter.atTop
        (𝓝 (∫ x, φ x ∂(wMeasure μ))) := by rfl

@[simp]
theorem convergesNarrowly_iff {d : ℕ} {μs : ℕ → WSpace d} {μ : WSpace d} :
    ConvergesNarrowly μs μ ↔ ∀ φ : EucSpace d →ᵇ ℝ,
      Filter.Tendsto (fun n ↦ ∫ x, φ x ∂(wMeasure (μs n))) Filter.atTop
        (𝓝 (∫ x, φ x ∂(wMeasure μ))) := by rfl

/-- Narrow convergence in $\mathcal{P}_2(\mathbb{R}^d)$ coincides with weak convergence in
`ProbabilityMeasure (EucSpace d)`. -/
theorem convergesNarrowly_iff_tendsto_probabilityMeasure {d : ℕ} {μs : ℕ → WSpace d}
    {μ : WSpace d} :
    ConvergesNarrowly μs μ ↔
      Filter.Tendsto (fun n ↦ (μs n : ProbabilityMeasure (EucSpace d))) Filter.atTop
        (𝓝 (μ : ProbabilityMeasure (EucSpace d))) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto, convergesNarrowly_iff]
  simp_rw [wMeasure_def]

/-- Convergence in the Wasserstein metric implies narrow convergence. -/
theorem Tendsto.convergesNarrowly {d : ℕ} {μs : ℕ → WSpace d} {μ : WSpace d}
    (h : Filter.Tendsto μs Filter.atTop (𝓝 μ)) :
    ConvergesNarrowly μs μ :=
  convergesNarrowly_iff_tendsto_probabilityMeasure.2
    ((TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.tendsto μ).comp h)

private lemma lintegral_edist_zero_sq_eq_secondMoment {d : ℕ} (ν : WSpace d) :
    ∫⁻ y, edist (0 : EucSpace d) y ^ (2 : ℝ≥0∞).toReal
        ∂((ν : ProbabilityMeasure (EucSpace d)) : Measure (EucSpace d)) =
      ENNReal.ofReal (wSecondMoment ν) := by
  rw [← secondMoment_coe_eq_ofReal_wSecondMoment, secondMoment_def]
  refine lintegral_congr fun y ↦ ?_
  rw [ENNReal.toReal_ofNat, edist_dist, dist_zero_left,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg y) zero_le_two, Real.rpow_two]

/-- Characterization of Wasserstein convergence by narrow convergence together with convergence
of second moments $\mathfrak{m}_2(\mu_n) \to \mathfrak{m}_2(\mu)$. -/
theorem tendsto_wSpace_iff_convergesNarrowly_and_wSecondMoment {d : ℕ} {μs : ℕ → WSpace d}
    {μ : WSpace d} :
    Filter.Tendsto μs Filter.atTop (𝓝 μ) ↔
      ConvergesNarrowly μs μ ∧
        Filter.Tendsto (fun n ↦ wSecondMoment (μs n)) Filter.atTop (𝓝 (wSecondMoment μ)) := by
  rw [TauCeti.WassersteinSpace.tendsto_iff_tendsto_toProbabilityMeasure_and_lintegral
    (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top (0 : EucSpace d),
    ← convergesNarrowly_iff_tendsto_probabilityMeasure]
  simp_rw [lintegral_edist_zero_sq_eq_secondMoment]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, ENNReal.tendsto_ofReal⟩
  have h2 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h
  simpa only [Function.comp_def, ENNReal.toReal_ofReal (wSecondMoment_nonneg _)] using h2

/-! ### Section 3: Subdifferentials, tangent space, geodesic convexity and optimality -/

/-- Effective domain $\mathrm{dom}(\varphi) := \{\mu \in \mathcal{P}_2(\mathbb{R}^d) :
\varphi(\mu) < +\infty\}$. -/
def effDom {d : ℕ} (φ : WSpace d → EReal) : Set (WSpace d) :=
  {μ | φ μ < ⊤}

theorem effDom_def {d : ℕ} (φ : WSpace d → EReal) :
    effDom φ = {μ | φ μ < ⊤} := by rfl

@[simp]
theorem mem_effDom_iff {d : ℕ} {φ : WSpace d → EReal} {μ : WSpace d} :
    μ ∈ effDom φ ↔ φ μ < ⊤ := by rfl

/-- Properness of a functional $\varphi : \mathcal{P}_2(\mathbb{R}^d) \to (-\infty, +\infty]$:
never taking the value $-\infty$ and having nonempty effective domain. -/
def IsProperFunctional {d : ℕ} (φ : WSpace d → EReal) : Prop :=
  (∀ μ, φ μ ≠ ⊥) ∧ (effDom φ).Nonempty

theorem isProperFunctional_def {d : ℕ} (φ : WSpace d → EReal) :
    IsProperFunctional φ = ((∀ μ, φ μ ≠ ⊥) ∧ (effDom φ).Nonempty) := by rfl

@[simp]
theorem isProperFunctional_iff {d : ℕ} {φ : WSpace d → EReal} :
    IsProperFunctional φ ↔ (∀ μ, φ μ ≠ ⊥) ∧ (effDom φ).Nonempty := by rfl

private noncomputable def smoothCompactGradSubmodule {d : ℕ} (μ : WSpace d) :
    Submodule ℝ (Lp (EucSpace d) 2 (wMeasure μ)) where
  carrier := {ξ | ∃ ψ : EucSpace d → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ ∀ᵐ x ∂(wMeasure μ), ξ x = gradient ψ x}
  zero_mem' := ⟨0, contDiff_const, HasCompactSupport.zero, by
    filter_upwards [Lp.coeFn_zero (EucSpace d) 2 (wMeasure μ)] with x hx
    rw [hx]
    simp [gradient]⟩
  add_mem' := by
    rintro ξ₁ ξ₂ ⟨ψ₁, hψ₁, hc₁, hae₁⟩ ⟨ψ₂, hψ₂, hc₂, hae₂⟩
    refine ⟨ψ₁ + ψ₂, hψ₁.add hψ₂, hc₁.add hc₂, ?_⟩
    have hd₁ := hψ₁.differentiable (by simp)
    have hd₂ := hψ₂.differentiable (by simp)
    filter_upwards [Lp.coeFn_add ξ₁ ξ₂, hae₁, hae₂] with x hx h₁ h₂
    rw [Pi.add_apply] at hx
    rw [hx, h₁, h₂, ← TauCeti.gradient_add (hd₁ x) (hd₂ x)]
  smul_mem' := by
    rintro c ξ ⟨ψ, hψ, hc, hae⟩
    refine ⟨c • ψ, hψ.const_smul c, hc.smul_left, ?_⟩
    filter_upwards [Lp.coeFn_smul c ξ, hae] with x hx h
    rw [Pi.smul_apply] at hx
    rw [hx, h, TauCeti.gradient_const_smul c, RCLike.conj_to_real]

/-- The Wasserstein tangent space $\mathrm{Tan}_\mu \mathcal{P}_2(\mathbb{R}^d) :=
\overline{\{\nabla \psi : \psi \in C_c^\infty(\mathbb{R}^d)\}}^{L^2(\mathbb{R}^d,\mathbb{R}^d,\mu)}$
at $\mu \in \mathcal{P}_2(\mathbb{R}^d)$, bundled as a closed $\mathbb{R}$-submodule of
$L^2(\mathbb{R}^d, \mathbb{R}^d, \mu)$. -/
noncomputable def wassersteinTangentSpace {d : ℕ} (μ : WSpace d) :
    Submodule ℝ (Lp (EucSpace d) 2 (wMeasure μ)) :=
  TauCeti.wassersteinTangentSpace (wMeasure μ)

theorem wassersteinTangentSpace_def {d : ℕ} (μ : WSpace d) :
    wassersteinTangentSpace μ = TauCeti.wassersteinTangentSpace (wMeasure μ) := by rfl

private lemma wassersteinTangentSpace_eq_topologicalClosure {d : ℕ} (μ : WSpace d) :
    wassersteinTangentSpace μ = (smoothCompactGradSubmodule μ).topologicalClosure := by
  apply le_antisymm
  · rw [wassersteinTangentSpace_def,
      TauCeti.wassersteinTangentSpace_le_iff (Submodule.isClosed_topologicalClosure _)]
    intro ψ hψ hc ξ hξ
    exact Submodule.le_topologicalClosure _ ⟨ψ, hψ, hc, hξ⟩
  · refine Submodule.topologicalClosure_minimal _ ?_
      (TauCeti.isClosed_wassersteinTangentSpace (wMeasure μ))
    rintro ξ ⟨ψ, hψ, hc, hξ⟩
    exact TauCeti.mem_wassersteinTangentSpace_of_ae_eq_gradient hψ hc hξ

/-- Explicit closure description of the Wasserstein tangent space in $L^2(\mu)$. -/
theorem coe_wassersteinTangentSpace {d : ℕ} (μ : WSpace d) :
    (wassersteinTangentSpace μ : Set (Lp (EucSpace d) 2 (wMeasure μ))) =
      closure {ξ | ∃ ψ : EucSpace d → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
          ∀ᵐ x ∂(wMeasure μ), ξ x = gradient ψ x} := by
  rw [wassersteinTangentSpace_eq_topologicalClosure]
  exact Submodule.topologicalClosure_coe _

@[simp]
theorem mem_wassersteinTangentSpace_iff {d : ℕ} {μ : WSpace d}
    {ξ : Lp (EucSpace d) 2 (wMeasure μ)} :
    ξ ∈ wassersteinTangentSpace μ ↔
      ξ ∈ closure {ζ : Lp (EucSpace d) 2 (wMeasure μ) | ∃ ψ : EucSpace d → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
          ∀ᵐ x ∂(wMeasure μ), ζ x = gradient ψ x} := by
  rw [← SetLike.mem_coe, coe_wassersteinTangentSpace]

/-- The Wasserstein tangent space is a closed subset of $L^2(\mathbb{R}^d, \mathbb{R}^d, \mu)$. -/
theorem isClosed_wassersteinTangentSpace {d : ℕ} (μ : WSpace d) :
    IsClosed (wassersteinTangentSpace μ : Set (Lp (EucSpace d) 2 (wMeasure μ))) :=
  TauCeti.isClosed_wassersteinTangentSpace (wMeasure μ)

/-- Completeness of the Wasserstein tangent space, providing its orthogonal projection. -/
instance instCompleteSpaceWassersteinTangentSpace {d : ℕ} (μ : WSpace d) :
    CompleteSpace (wassersteinTangentSpace μ) :=
  (isClosed_wassersteinTangentSpace μ).completeSpace_coe

/-- Fréchet subdifferential $\partial_F^- \varphi(\mu) \subseteq
L^2(\mathbb{R}^d, \mathbb{R}^d, \mu)$ of $\varphi : \mathcal{P}_2(\mathbb{R}^d) \to
[-\infty, +\infty]$ at $\mu$. -/
noncomputable def frechetSubdiff {d : ℕ} (φ : WSpace d → EReal) (μ : WSpace d) :
    Set (Lp (EucSpace d) 2 (wMeasure μ)) :=
  TauCeti.wassersteinSubdifferential φ μ

/-- Coupling-based characterization of membership in the Fréchet subdifferential
$\partial_F^- \varphi(\mu)$. -/
theorem mem_frechetSubdiff_iff {d : ℕ} {φ : WSpace d → EReal} {μ : WSpace d}
    {ξ : Lp (EucSpace d) 2 (wMeasure μ)} :
    ξ ∈ frechetSubdiff φ μ ↔
      φ μ ≠ ⊥ ∧ φ μ ≠ ⊤ ∧ ∀ ε > 0, ∀ᶠ ν : WSpace d in 𝓝 μ,
        ∀ γ : Measure (EucSpace d × EucSpace d),
          TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2 ^ (2 : ℝ)) γ (wMeasure μ) (wMeasure ν) →
          φ μ + ((∫ z, ⟪ξ z.1, z.2 - z.1⟫ ∂γ - ε * dist μ ν : ℝ) : EReal) ≤ φ ν := by
  exact TauCeti.mem_wassersteinSubdifferential_iff

/-- At an absolutely continuous law $\mu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$, membership
in $\partial_F^- \varphi(\mu)$ reduces to the Brenier map pairing
$\int \langle \xi(x), T_\mu^\nu(x) - x \rangle\,d\mu(x)$. -/
theorem IsAbsCont.mem_frechetSubdiff_iff {d : ℕ} {φ : WSpace d → EReal} {μ : WSpace d}
    (hμ : IsAbsCont μ) {ξ : Lp (EucSpace d) 2 (wMeasure μ)} :
    ξ ∈ frechetSubdiff φ μ ↔
      φ μ ≠ ⊥ ∧ φ μ ≠ ⊤ ∧ ∀ ε > 0, ∀ᶠ ν : WSpace d in 𝓝 μ,
        φ μ + ((∫ x, ⟪ξ x, optimalTransportMap μ ν x - x⟫ ∂(wMeasure μ) -
          ε * dist μ ν : ℝ) : EReal) ≤ φ ν := by
  rw [Papers.arxiv_2406_00502.mem_frechetSubdiff_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun ε _ ↦
    Filter.eventually_congr (.of_forall fun ν ↦ ?_)
  simp_rw [hμ.isOptimalCoupling_iff_eq_graphPlan ν, forall_eq]
  have hm : AEStronglyMeasurable (fun z : EucSpace d × EucSpace d ↦ ⟪ξ z.1, z.2 - z.1⟫)
      (TauCeti.graphPlan (optimalTransportMap μ ν) (wMeasure μ)) := by
    have hfst : MeasurePreserving Prod.fst
        (TauCeti.graphPlan (optimalTransportMap μ ν) (wMeasure μ)) (wMeasure μ) :=
      (TauCeti.isCoupling_graphPlan (hμ.hasLaw_optimalTransportMap ν)).measurePreserving_fst
    exact ((Lp.aestronglyMeasurable ξ).comp_measurePreserving hfst).inner (by fun_prop)
  rw [TauCeti.integral_graphPlan (measurable_optimalTransportMap μ ν).aemeasurable hm]

/-- Strong Fréchet subdifferential $\partial_S \varphi(\mu)$ (Ambrosio–Gigli–Savaré
Definition 10.1.1(b)), testing all couplings $\gamma \in \Gamma(\mu, \sigma)$ in
$\mathcal{P}_2(\mathbb{R}^d \times \mathbb{R}^d)$ with small $L^2(\gamma)$ displacement. -/
def strongFrechetSubdiff {d : ℕ} (φ : WSpace d → EReal) (μ : WSpace d) :
    Set (Lp (EucSpace d) 2 (wMeasure μ)) :=
  {ξ | φ μ ≠ ⊥ ∧ φ μ ≠ ⊤ ∧ ∀ ε > 0, ∃ δ > 0,
    ∀ (σ : WSpace d) (γ : Measure (EucSpace d × EucSpace d)),
      TauCeti.IsCoupling γ (wMeasure μ) (wMeasure σ) →
      Real.sqrt (∫ z, ‖z.2 - z.1‖ ^ 2 ∂γ) < δ →
      φ μ + ((∫ z, ⟪ξ z.1, z.2 - z.1⟫ ∂γ -
        ε * Real.sqrt (∫ z, ‖z.2 - z.1‖ ^ 2 ∂γ) : ℝ) : EReal) ≤ φ σ}

theorem strongFrechetSubdiff_def {d : ℕ} (φ : WSpace d → EReal) (μ : WSpace d) :
    strongFrechetSubdiff φ μ = {ξ | φ μ ≠ ⊥ ∧ φ μ ≠ ⊤ ∧ ∀ ε > 0, ∃ δ > 0,
      ∀ (σ : WSpace d) (γ : Measure (EucSpace d × EucSpace d)),
        TauCeti.IsCoupling γ (wMeasure μ) (wMeasure σ) →
        Real.sqrt (∫ z, ‖z.2 - z.1‖ ^ 2 ∂γ) < δ →
        φ μ + ((∫ z, ⟪ξ z.1, z.2 - z.1⟫ ∂γ -
          ε * Real.sqrt (∫ z, ‖z.2 - z.1‖ ^ 2 ∂γ) : ℝ) : EReal) ≤ φ σ} := by
  rfl

@[simp]
theorem mem_strongFrechetSubdiff_iff {d : ℕ} {φ : WSpace d → EReal} {μ : WSpace d}
    {ξ : Lp (EucSpace d) 2 (wMeasure μ)} :
    ξ ∈ strongFrechetSubdiff φ μ ↔
      φ μ ≠ ⊥ ∧ φ μ ≠ ⊤ ∧ ∀ ε > 0, ∃ δ > 0,
        ∀ (σ : WSpace d) (γ : Measure (EucSpace d × EucSpace d)),
          TauCeti.IsCoupling γ (wMeasure μ) (wMeasure σ) →
          Real.sqrt (∫ z, ‖z.2 - z.1‖ ^ 2 ∂γ) < δ →
          φ μ + ((∫ z, ⟪ξ z.1, z.2 - z.1⟫ ∂γ -
            ε * Real.sqrt (∫ z, ‖z.2 - z.1‖ ^ 2 ∂γ) : ℝ) : EReal) ≤ φ σ := by
  rfl

/-- Every strong Fréchet subgradient at $\mu \in \mathcal{P}_2(\mathbb{R}^d)$ is a Fréchet
subgradient: $\partial_S \varphi(\mu) \subseteq \partial_F^- \varphi(\mu)$. -/
theorem strongFrechetSubdiff_subset_frechetSubdiff {d : ℕ} {φ : WSpace d → EReal}
    {μ : WSpace d} :
    strongFrechetSubdiff φ μ ⊆ frechetSubdiff φ μ := by
  intro ξ hξ
  rw [mem_strongFrechetSubdiff_iff] at hξ
  rw [mem_frechetSubdiff_iff]
  refine ⟨hξ.1, hξ.2.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hstep⟩ := hξ.2.2 ε hε
  filter_upwards [Metric.ball_mem_nhds μ hδ] with ν hν γ hγ
  rw [Metric.mem_ball, dist_comm] at hν
  have hγ' : TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2 ^ (2 : ℝ)) γ
      ((μ : ProbabilityMeasure (EucSpace d)) : Measure (EucSpace d))
      ((ν : ProbabilityMeasure (EucSpace d)) : Measure (EucSpace d)) := by
    simpa only [← wMeasure_def] using hγ
  have hsq : ∫ z, ‖z.2 - z.1‖ ^ 2 ∂γ = dist μ ν ^ 2 := by
    rw [TauCeti.WassersteinSpace.dist_sq_eq_integral hγ']
    exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [norm_sub_rev])
  have hsqrt : Real.sqrt (∫ z, ‖z.2 - z.1‖ ^ 2 ∂γ) = dist μ ν := by
    rw [hsq, Real.sqrt_sq dist_nonneg]
  have h := hstep ν γ hγ.toIsCoupling (hsqrt.trans_lt hν)
  rwa [hsqrt] at h

/-- Fréchet superdifferential $\partial_F^+ \varphi(\mu) := -\partial_F^-(-\varphi)(\mu)$. -/
def frechetSuperdiff {d : ℕ} (φ : WSpace d → EReal) (μ : WSpace d) :
    Set (Lp (EucSpace d) 2 (wMeasure μ)) :=
  {ξ | -ξ ∈ frechetSubdiff (fun ν ↦ -φ ν) μ}

theorem frechetSuperdiff_def {d : ℕ} (φ : WSpace d → EReal) (μ : WSpace d) :
    frechetSuperdiff φ μ = {ξ | -ξ ∈ frechetSubdiff (fun ν ↦ -φ ν) μ} := by
  rfl

@[simp]
theorem mem_frechetSuperdiff_iff {d : ℕ} {φ : WSpace d → EReal} {μ : WSpace d}
    {ξ : Lp (EucSpace d) 2 (wMeasure μ)} :
    ξ ∈ frechetSuperdiff φ μ ↔ -ξ ∈ frechetSubdiff (fun ν ↦ -φ ν) μ := by
  rfl

/-- Wasserstein differentiability at $\mu$: nonemptiness of
$\partial_F^- \varphi(\mu) \cap \partial_F^+ \varphi(\mu)$. -/
def IsWassersteinDifferentiableAt {d : ℕ} (φ : WSpace d → EReal) (μ : WSpace d) : Prop :=
  (frechetSubdiff φ μ ∩ frechetSuperdiff φ μ).Nonempty

theorem isWassersteinDifferentiableAt_def {d : ℕ} (φ : WSpace d → EReal) (μ : WSpace d) :
    IsWassersteinDifferentiableAt φ μ = (frechetSubdiff φ μ ∩ frechetSuperdiff φ μ).Nonempty := by
  rfl

@[simp]
theorem isWassersteinDifferentiableAt_iff {d : ℕ} {φ : WSpace d → EReal} {μ : WSpace d} :
    IsWassersteinDifferentiableAt φ μ ↔ (frechetSubdiff φ μ ∩ frechetSuperdiff φ μ).Nonempty := by
  rfl

/-- Membership of $\xi \in L^2(\mathbb{R}^d, \mathbb{R}^d, \mu)$ in
$\partial_F^- \varphi(\mu) \cap \partial_F^+ \varphi(\mu)$ as a Wasserstein gradient of $\varphi$
at $\mu$. -/
def IsWassersteinGradient {d : ℕ} (φ : WSpace d → EReal) (μ : WSpace d)
    (ξ : Lp (EucSpace d) 2 (wMeasure μ)) : Prop :=
  ξ ∈ frechetSubdiff φ μ ∩ frechetSuperdiff φ μ

theorem isWassersteinGradient_def {d : ℕ} (φ : WSpace d → EReal) (μ : WSpace d)
    (ξ : Lp (EucSpace d) 2 (wMeasure μ)) :
    IsWassersteinGradient φ μ ξ = (ξ ∈ frechetSubdiff φ μ ∩ frechetSuperdiff φ μ) := by
  rfl

@[simp]
theorem isWassersteinGradient_iff {d : ℕ} {φ : WSpace d → EReal} {μ : WSpace d}
    {ξ : Lp (EucSpace d) 2 (wMeasure μ)} :
    IsWassersteinGradient φ μ ξ ↔ ξ ∈ frechetSubdiff φ μ ∩ frechetSuperdiff φ μ := by
  rfl

/-- Borel measurability of the convex combination $t T_\nu^\mu + (1 - t) T_\nu^\pi$. -/
theorem measurable_smul_optimalTransportMap_add {d : ℕ} (ν μ π : WSpace d) (t : ℝ) :
    Measurable fun x ↦ t • optimalTransportMap ν μ x + (1 - t) • optimalTransportMap ν π x :=
  ((measurable_optimalTransportMap ν μ).const_smul t).add
    ((measurable_optimalTransportMap ν π).const_smul (1 - t))

/-- Square-integrability of $t T_\nu^\mu + (1 - t) T_\nu^\pi$ under
$\nu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$. -/
theorem IsAbsCont.memLp_smul_optimalTransportMap_add {d : ℕ} {ν : WSpace d} (hν : IsAbsCont ν)
    (μ π : WSpace d) (t : ℝ) :
    MemLp (fun x ↦ t • optimalTransportMap ν μ x + (1 - t) • optimalTransportMap ν π x)
      2 (wMeasure ν) :=
  ((hν.memLp_optimalTransportMap μ).const_smul t).add
    ((hν.memLp_optimalTransportMap π).const_smul (1 - t))

/-- Convexity of $\varphi : \mathcal{P}_2(\mathbb{R}^d) \to (-\infty, +\infty]$ along generalized
geodesics anchored at any $\nu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$:
$\varphi((t T_\nu^\mu + (1-t) T_\nu^\pi)_\# \nu) \le t \varphi(\mu) + (1-t) \varphi(\pi)$ for all
$t \in [0, 1]$. -/
def IsConvexAlongGeneralizedGeodesics {d : ℕ} (φ : WSpace d → EReal) : Prop :=
  ∀ (μ π ν : WSpace d) (hν : IsAbsCont ν) (t : ℝ), t ∈ Set.Icc 0 1 →
    φ (pushforwardWSpace ν
      (fun x ↦ t • optimalTransportMap ν μ x + (1 - t) • optimalTransportMap ν π x)
      (measurable_smul_optimalTransportMap_add ν μ π t).aemeasurable
      (hν.memLp_smul_optimalTransportMap_add μ π t)) ≤
      (t : EReal) * φ μ + ((1 - t : ℝ) : EReal) * φ π

theorem isConvexAlongGeneralizedGeodesics_def {d : ℕ} (φ : WSpace d → EReal) :
    IsConvexAlongGeneralizedGeodesics φ =
      ∀ (μ π ν : WSpace d) (hν : IsAbsCont ν) (t : ℝ), t ∈ Set.Icc 0 1 →
        φ (pushforwardWSpace ν
          (fun x ↦ t • optimalTransportMap ν μ x + (1 - t) • optimalTransportMap ν π x)
          (measurable_smul_optimalTransportMap_add ν μ π t).aemeasurable
          (hν.memLp_smul_optimalTransportMap_add μ π t)) ≤
          (t : EReal) * φ μ + ((1 - t : ℝ) : EReal) * φ π := by
  rfl

private lemma generalizedGeodesic_eq_map_optimalTransportMap {d : ℕ} {ν π μ : WSpace d}
    (hν : IsAbsCont ν) {γ : Measure (EucSpace d × EucSpace d × EucSpace d)}
    (hγ : TauCeti.IsGeneralizedGeodesicPlan 2 γ (wMeasure ν) (wMeasure π) (wMeasure μ)) (t : ℝ) :
    TauCeti.generalizedGeodesic γ t =
      (wMeasure ν).map fun x ↦
        t • optimalTransportMap ν μ x + (1 - t) • optimalTransportMap ν π x := by
  have hleft_opt : TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2 ^ (2 : ℝ))
      (γ.map (Prod.map id Prod.fst)) (wMeasure ν) (wMeasure π) := by
    simpa only [ENNReal.toReal_ofNat] using
      (TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist two_ne_zero
        ENNReal.ofNat_ne_top).2 ⟨hγ.isCoupling_left, hγ.eLpNorm_left⟩
  have hright_opt : TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2 ^ (2 : ℝ))
      (γ.map (Prod.map id Prod.snd)) (wMeasure ν) (wMeasure μ) := by
    simpa only [ENNReal.toReal_ofNat] using
      (TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist two_ne_zero
        ENNReal.ofNat_ne_top).2 ⟨hγ.isCoupling_right, hγ.eLpNorm_right⟩
  have hleft_eq := (hν.isOptimalCoupling_iff_eq_graphPlan π).1 hleft_opt
  have hright_eq := (hν.isOptimalCoupling_iff_eq_graphPlan μ).1 hright_opt
  have hae₁ : ∀ᵐ w ∂γ, w.2.1 = optimalTransportMap ν π w.1 :=
    ae_of_ae_map (measurable_id.prodMap measurable_fst).aemeasurable
      (hleft_eq ▸ TauCeti.ae_snd_eq_graphPlan (measurable_optimalTransportMap ν π).aemeasurable)
  have hae₂ : ∀ᵐ w ∂γ, w.2.2 = optimalTransportMap ν μ w.1 :=
    ae_of_ae_map (measurable_id.prodMap measurable_snd).aemeasurable
      (hright_eq ▸ TauCeti.ae_snd_eq_graphPlan (measurable_optimalTransportMap ν μ).aemeasurable)
  rw [TauCeti.generalizedGeodesic_def, ← hγ.fst_eq, Measure.fst,
    Measure.map_map (measurable_smul_optimalTransportMap_add ν μ π t) measurable_fst]
  refine Measure.map_congr ?_
  filter_upwards [hae₁, hae₂] with w hw₁ hw₂
  simp only [Function.comp_apply, hw₁, hw₂, add_comm]

/-- Equivalence between Brenier-map generalized geodesic convexity and plan-based generalized
geodesic convexity anchored at all $\nu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$, for any
functional never taking the value $-\infty$. -/
theorem isConvexAlongGeneralizedGeodesics_iff_forall_tauCeti {d : ℕ} {φ : WSpace d → EReal}
    (hbot : ∀ σ, φ σ ≠ ⊥) :
    IsConvexAlongGeneralizedGeodesics φ ↔
      ∀ ν : WSpace d, IsAbsCont ν → TauCeti.ConvexAlongGeneralizedGeodesics 0 φ ν := by
  constructor
  · intro h ν hν
    rw [TauCeti.convexAlongGeneralizedGeodesics_def]
    intro π μ _ _ γ hγ
    rw [TauCeti.convexAlongGeneralizedGeodesicPlan_def]
    intro t ht σ hσ
    rw [← wMeasure_def, ← wMeasure_def, ← wMeasure_def] at hγ
    have hσ_eq : σ = pushforwardWSpace ν
        (fun x ↦ t • optimalTransportMap ν μ x + (1 - t) • optimalTransportMap ν π x)
        (measurable_smul_optimalTransportMap_add ν μ π t).aemeasurable
        (hν.memLp_smul_optimalTransportMap_add μ π t) := by
      apply wMeasure_injective
      rw [wMeasure_def, hσ, generalizedGeodesic_eq_map_optimalTransportMap hν hγ t,
        wMeasure_pushforwardWSpace]
    rw [hσ_eq]
    simpa [zero_div, zero_mul, sub_zero, add_comm] using h μ π ν hν t ht
  · intro h μ π ν hν t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · have hpush : pushforwardWSpace ν
          (fun x ↦ (0 : ℝ) • optimalTransportMap ν μ x + (1 - 0) • optimalTransportMap ν π x)
          (measurable_smul_optimalTransportMap_add ν μ π 0).aemeasurable
          (hν.memLp_smul_optimalTransportMap_add μ π 0) = π := by
        apply wMeasure_injective
        simp [wMeasure_pushforwardWSpace, hν.map_optimalTransportMap π]
      rw [hpush]
      simp
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · have hpush : pushforwardWSpace ν
          (fun x ↦ (1 : ℝ) • optimalTransportMap ν μ x + (1 - 1) • optimalTransportMap ν π x)
          (measurable_smul_optimalTransportMap_add ν μ π 1).aemeasurable
          (hν.memLp_smul_optimalTransportMap_add μ π 1) = μ := by
        apply wMeasure_injective
        simp [wMeasure_pushforwardWSpace, hν.map_optimalTransportMap μ]
      rw [hpush]
      simp
    rcases eq_or_ne (φ μ) ⊤ with hμ_top | hμ_top
    · rw [hμ_top, EReal.coe_mul_top_of_pos ht0]
      have hnb : ((1 - t : ℝ) : EReal) * φ π ≠ ⊥ := by
        intro hbot'
        rcases (EReal.mul_eq_bot _ _).1 hbot' with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact EReal.coe_ne_bot _ h1
        · exact hbot π h2
        · exact EReal.coe_ne_top _ h1
        · linarith [EReal.coe_lt_coe_iff.1 (show ((1 - t : ℝ) : EReal) < ((0 : ℝ) : EReal) from h1)]
      rw [EReal.top_add_of_ne_bot hnb]
      exact le_top
    rcases eq_or_ne (φ π) ⊤ with hπ_top | hπ_top
    · rw [hπ_top, EReal.coe_mul_top_of_pos (sub_pos.2 ht1)]
      have hnb : (t : EReal) * φ μ ≠ ⊥ := by
        intro hbot'
        rcases (EReal.mul_eq_bot _ _).1 hbot' with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact EReal.coe_ne_bot _ h1
        · exact hbot μ h2
        · exact EReal.coe_ne_top _ h1
        · linarith [EReal.coe_lt_coe_iff.1 (show (t : EReal) < ((0 : ℝ) : EReal) from h1)]
      rw [EReal.add_top_of_ne_bot hnb]
      exact le_top
    obtain ⟨γ, hγ⟩ := TauCeti.exists_isGeneralizedGeodesicPlan (p := 2) two_ne_zero
      (wMeasure ν) (wMeasure π) (wMeasure μ)
      ⟨_, TauCeti.isCoupling_prod _ _⟩ ⟨_, TauCeti.isCoupling_prod _ _⟩
    have hγ' := hγ
    rw [wMeasure_def, wMeasure_def, wMeasure_def] at hγ'
    have hν' := h ν hν
    rw [TauCeti.convexAlongGeneralizedGeodesics_def] at hν'
    have hplan := hν' hπ_top hμ_top hγ'
    rw [TauCeti.convexAlongGeneralizedGeodesicPlan_def] at hplan
    have hmeas : ((pushforwardWSpace ν
        (fun x ↦ t • optimalTransportMap ν μ x + (1 - t) • optimalTransportMap ν π x)
        (measurable_smul_optimalTransportMap_add ν μ π t).aemeasurable
        (hν.memLp_smul_optimalTransportMap_add μ π t) :
        ProbabilityMeasure (EucSpace d)) : Measure (EucSpace d)) =
        TauCeti.generalizedGeodesic γ t := by
      rw [← wMeasure_def, wMeasure_pushforwardWSpace,
        generalizedGeodesic_eq_map_optimalTransportMap hν hγ t]
    simpa [zero_div, zero_mul, sub_zero, add_comm] using hplan t ht _ hmeas

/-- Convexity of $\varphi$ along every Wasserstein geodesic segment in
$\mathcal{P}_2(\mathbb{R}^d)$. -/
def IsConvexAlongGeodesics {d : ℕ} (φ : WSpace d → EReal) : Prop :=
  TauCeti.ConvexAlongGeodesics 0 φ

theorem isConvexAlongGeodesics_def {d : ℕ} (φ : WSpace d → EReal) :
    IsConvexAlongGeodesics φ = TauCeti.ConvexAlongGeodesics 0 φ := by rfl

/-- Global coupling characterization of $\partial_F^- \varphi(\mu)$ for geodesically convex
functionals on $\mathcal{P}_2(\mathbb{R}^d)$. -/
theorem IsConvexAlongGeodesics.mem_frechetSubdiff_iff {d : ℕ} {φ : WSpace d → EReal}
    (hφ : IsConvexAlongGeodesics φ) {μ : WSpace d} {ξ : Lp (EucSpace d) 2 (wMeasure μ)}
    (hbot : φ μ ≠ ⊥) (htop : φ μ ≠ ⊤) :
    ξ ∈ frechetSubdiff φ μ ↔ ∀ (ν : WSpace d) (γ : Measure (EucSpace d × EucSpace d)),
      TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2 ^ (2 : ℝ)) γ (wMeasure μ) (wMeasure ν) →
      φ μ + ((∫ z, ⟪ξ z.1, z.2 - z.1⟫ ∂γ : ℝ) : EReal) ≤ φ ν := by
  have h := hφ.mem_wassersteinSubdifferential_iff (ξ := ξ) hbot htop
  simp only [zero_div, zero_mul, add_zero] at h
  exact h

/-- Convexity of $\varphi$ along Wasserstein geodesic segments starting at an absolutely continuous
law $\mu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$. -/
def IsConvexAlongAbsContGeodesics {d : ℕ} (φ : WSpace d → EReal) : Prop :=
  ∀ ⦃μ π : WSpace d⦄, IsAbsCont μ → φ μ ≠ ⊤ → φ π ≠ ⊤ →
    ∀ ⦃γ : ℝ → WSpace d⦄, TauCeti.IsGeodesicSegment γ μ π → TauCeti.ConvexAlong 0 φ γ

theorem isConvexAlongAbsContGeodesics_def {d : ℕ} (φ : WSpace d → EReal) :
    IsConvexAlongAbsContGeodesics φ =
      (∀ ⦃μ π : WSpace d⦄, IsAbsCont μ → φ μ ≠ ⊤ → φ π ≠ ⊤ →
        ∀ ⦃γ : ℝ → WSpace d⦄, TauCeti.IsGeodesicSegment γ μ π → TauCeti.ConvexAlong 0 φ γ) := by
  rfl

/-- Geodesic convexity on all of $\mathcal{P}_2(\mathbb{R}^d)$ implies geodesic convexity starting
at absolutely continuous laws. -/
theorem IsConvexAlongGeodesics.isConvexAlongAbsContGeodesics {d : ℕ} {φ : WSpace d → EReal}
    (h : IsConvexAlongGeodesics φ) :
    IsConvexAlongAbsContGeodesics φ := by
  rw [isConvexAlongGeodesics_def, TauCeti.convexAlongGeodesics_def] at h
  exact fun _ _ _ hμ hπ _ hγ ↦ h hμ hπ hγ

/-- Convexity along generalized geodesics implies convexity along all Wasserstein geodesics
starting at $\mu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$ (by setting $\nu = \mu$). -/
theorem IsConvexAlongGeneralizedGeodesics.isConvexAlongAbsContGeodesics {d : ℕ}
    {φ : WSpace d → EReal} (h : IsConvexAlongGeneralizedGeodesics φ) :
    IsConvexAlongAbsContGeodesics φ := by
  intro μ π hμ _ _ γ hγ
  rw [hγ.convexAlong_iff]
  obtain ⟨σ, hσ, hγ_eq⟩ := (TauCeti.WassersteinSpace.isGeodesicSegment_iff_exists_isOptimalCoupling
    (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top).1 hγ
  simp only [ENNReal.toReal_ofNat, ← wMeasure_def] at hσ
  have hσ_eq := (hμ.isOptimalCoupling_iff_eq_graphPlan π).1 hσ
  intro t ht
  have hγt : γ t = pushforwardWSpace μ
      (fun x ↦ t • optimalTransportMap μ π x + (1 - t) • optimalTransportMap μ μ x)
      (measurable_smul_optimalTransportMap_add μ π μ t).aemeasurable
      (hμ.memLp_smul_optimalTransportMap_add π μ t) := by
    apply wMeasure_injective
    rw [wMeasure_def, hγ_eq t ht, hσ_eq, wMeasure_pushforwardWSpace,
      TauCeti.map_graphPlan (measurable_optimalTransportMap μ π).aemeasurable (by fun_prop)]
    refine Measure.map_congr ?_
    filter_upwards [hμ.optimalTransportMap_self_ae_eq_id] with x hx
    simp only [id_eq] at hx
    rw [hx, add_comm]
  rw [hγt]
  simpa [zero_div, zero_mul, sub_zero, add_comm] using h π μ μ hμ t ht

/-- When $\mathrm{dom}(\varphi) \subseteq \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$, convexity
along geodesics out of $\mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$ upgrades to full convexity
along all geodesics between points of $\mathrm{dom}(\varphi)$. -/
theorem IsConvexAlongAbsContGeodesics.isConvexAlongGeodesics_of_effDom_subset {d : ℕ}
    {φ : WSpace d → EReal} (h : IsConvexAlongAbsContGeodesics φ)
    (hdom : effDom φ ⊆ {μ | IsAbsCont μ}) :
    IsConvexAlongGeodesics φ := by
  rw [isConvexAlongGeodesics_def, TauCeti.convexAlongGeodesics_def]
  exact fun _ _ hμ hπ _ hγ ↦ h (hdom (mem_effDom_iff.2 (lt_top_iff_ne_top.2 hμ))) hμ hπ hγ

/-- Global minimizer $\mu^*$ of $\varphi : \mathcal{P}_2(\mathbb{R}^d) \to [-\infty, +\infty]$. -/
def IsGlobalMinimizer {d : ℕ} (φ : WSpace d → EReal) (μ_star : WSpace d) : Prop :=
  ∀ μ : WSpace d, φ μ_star ≤ φ μ

theorem isGlobalMinimizer_def {d : ℕ} (φ : WSpace d → EReal) (μ_star : WSpace d) :
    IsGlobalMinimizer φ μ_star = ∀ μ : WSpace d, φ μ_star ≤ φ μ := by rfl

@[simp]
theorem isGlobalMinimizer_iff {d : ℕ} {φ : WSpace d → EReal} {μ_star : WSpace d} :
    IsGlobalMinimizer φ μ_star ↔ ∀ μ : WSpace d, φ μ_star ≤ φ μ := by rfl

/-- Local minimizer $\mu^*$ of $\varphi$ with respect to the Wasserstein metric $W_2$. -/
def IsLocalMinimizer {d : ℕ} (φ : WSpace d → EReal) (μ_star : WSpace d) : Prop :=
  ∃ r > (0 : ℝ), ∀ μ : WSpace d, dist μ μ_star < r → φ μ_star ≤ φ μ

theorem isLocalMinimizer_def {d : ℕ} (φ : WSpace d → EReal) (μ_star : WSpace d) :
    IsLocalMinimizer φ μ_star =
      ∃ r > (0 : ℝ), ∀ μ : WSpace d, dist μ μ_star < r → φ μ_star ≤ φ μ := by rfl

@[simp]
theorem isLocalMinimizer_iff {d : ℕ} {φ : WSpace d → EReal} {μ_star : WSpace d} :
    IsLocalMinimizer φ μ_star ↔
      ∃ r > (0 : ℝ), ∀ μ : WSpace d, dist μ μ_star < r → φ μ_star ≤ φ μ := by rfl

/-- Fréchet stationary point $\mu^*$ satisfying $0 \in \partial_F^- \varphi(\mu^*)$. -/
def IsFrechetStationaryPoint {d : ℕ} (φ : WSpace d → EReal) (μ_star : WSpace d) : Prop :=
  (0 : Lp (EucSpace d) 2 (wMeasure μ_star)) ∈ frechetSubdiff φ μ_star

theorem isFrechetStationaryPoint_def {d : ℕ} (φ : WSpace d → EReal) (μ_star : WSpace d) :
    IsFrechetStationaryPoint φ μ_star =
      ((0 : Lp (EucSpace d) 2 (wMeasure μ_star)) ∈ frechetSubdiff φ μ_star) := by rfl

@[simp]
theorem isFrechetStationaryPoint_iff {d : ℕ} {φ : WSpace d → EReal} {μ_star : WSpace d} :
    IsFrechetStationaryPoint φ μ_star ↔
      (0 : Lp (EucSpace d) 2 (wMeasure μ_star)) ∈ frechetSubdiff φ μ_star := by rfl

/-! ### Section 4: DC objective, semi FB Euler, stationarity measures and assumptions -/

/-- Potential energy functional $\mathcal{E}_V(\mu) := \int V(x)\,d\mu(x)$ on
$\mathcal{P}_2(\mathbb{R}^d)$, valued in `EReal`. -/
noncomputable def potentialFunctional {d : ℕ} (V : EucSpace d → ℝ) (μ : WSpace d) : EReal :=
  TauCeti.potentialEnergy V (wMeasure μ)

theorem potentialFunctional_def {d : ℕ} (V : EucSpace d → ℝ) (μ : WSpace d) :
    potentialFunctional V μ = TauCeti.potentialEnergy V (wMeasure μ) := by rfl

/-- When $V$ is $\mu$-integrable, $\mathcal{E}_V(\mu)$ equals the finite Bochner integral
$\int V\,d\mu$. -/
theorem potentialFunctional_of_integrable {d : ℕ} {V : EucSpace d → ℝ} {μ : WSpace d}
    (hV : Integrable V (wMeasure μ)) :
    potentialFunctional V μ = ((∫ x, V x ∂(wMeasure μ) : ℝ) : EReal) :=
  TauCeti.potentialEnergy_of_integrable hV

/-- Difference-of-convex composite objective $\mathcal{F}(\mu) := \mathcal{E}_{G - H}(\mu) +
\mathscr{H}(\mu)$ over $\mathcal{P}_2(\mathbb{R}^d)$. -/
noncomputable def dcObjective {d : ℕ} (G H : EucSpace d → ℝ) (ℋ : WSpace d → EReal)
    (μ : WSpace d) : EReal :=
  potentialFunctional (fun x ↦ G x - H x) μ + ℋ μ

theorem dcObjective_def {d : ℕ} (G H : EucSpace d → ℝ) (ℋ : WSpace d → EReal) (μ : WSpace d) :
    dcObjective G H ℋ μ = potentialFunctional (fun x ↦ G x - H x) μ + ℋ μ := by rfl

/-- Jordan–Kinderlehrer–Otto proximal operator
$\mathrm{JKO}_{\eta \varphi}(\mu) := \arg\min_{\nu \in \mathcal{P}_2(\mathbb{R}^d)}
\varphi(\nu) + \frac{1}{2\eta} W_2^2(\mu, \nu)$. -/
noncomputable def jko {d : ℕ} (φ : WSpace d → EReal) (η : ℝ) (μ : WSpace d) : Set (WSpace d) :=
  TauCeti.moreauYosidaResolvent φ η.toNNReal μ

theorem jko_def {d : ℕ} (φ : WSpace d → EReal) (η : ℝ) (μ : WSpace d) :
    jko φ η μ = TauCeti.moreauYosidaResolvent φ η.toNNReal μ := by rfl

/-- Variational optimality characterization of $\nu \in \mathrm{JKO}_{\eta \varphi}(\mu)$ for
$\eta > 0$. -/
theorem mem_jko_iff_forall_le {d : ℕ} {φ : WSpace d → EReal} {η : ℝ} (hη : 0 < η)
    {μ ν : WSpace d} :
    ν ∈ jko φ η μ ↔
      ∀ σ : WSpace d, φ ν + ((dist μ ν ^ 2 / (2 * η) : ℝ) : EReal) ≤
        φ σ + ((dist μ σ ^ 2 / (2 * η) : ℝ) : EReal) := by
  have hτ : 0 < η.toNNReal := Real.toNNReal_pos.2 hη
  rw [jko_def, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  refine forall_congr' fun σ ↦ ?_
  simp only [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, Real.coe_toNNReal η hη.le]

/-- Standing structural assumptions on the DC components $G, H$, regularizer $\mathscr{H}$, and
maximal JKO step size $\eta_0 > 0$. -/
structure MainProblemAssumptions {d : ℕ} (G H : EucSpace d → ℝ) (ℋ : WSpace d → EReal)
    (η₀ : ℝ) : Prop where
  /-- Uniform real lower bound on the composite objective $\mathcal{F}$. -/
  bddBelow_objective : ∃ m : ℝ, ∀ μ : WSpace d, (m : EReal) ≤ dcObjective G H ℋ μ
  /-- Convexity of the first DC component $G : \mathbb{R}^d \to \mathbb{R}$. -/
  convex_G : ConvexOn ℝ Set.univ G
  /-- Convexity of the second DC component $H : \mathbb{R}^d \to \mathbb{R}$. -/
  convex_H : ConvexOn ℝ Set.univ H
  /-- Quadratic growth of $G$. -/
  quadGrowth_G : HasQuadraticGrowth G
  /-- Quadratic growth of $H$. -/
  quadGrowth_H : HasQuadraticGrowth H
  /-- Properness of the regularizer $\mathscr{H}$. -/
  proper_reg : IsProperFunctional ℋ
  /-- Lower semicontinuity of $\mathscr{H}$ in the Wasserstein topology. -/
  lsc_reg : LowerSemicontinuous ℋ
  /-- Convexity of $\mathscr{H}$ along generalized geodesics. -/
  genGeoConvex_reg : IsConvexAlongGeneralizedGeodesics ℋ
  /-- Inclusion $\mathrm{dom}(\mathscr{H}) \subseteq \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$. -/
  dom_subset_absCont : effDom ℋ ⊆ {μ | IsAbsCont μ}
  /-- Positivity of the maximal stepsize threshold $\eta_0 > 0$. -/
  eta0_pos : 0 < η₀
  /-- Nonemptiness of $\mathrm{JKO}_{\eta(\mathcal{E}_G + \mathscr{H})}(\mu)$ on $(0, \eta_0)$. -/
  jko_nonempty : ∀ η ∈ Set.Ioo 0 η₀, ∀ μ : WSpace d,
    (jko (fun ν ↦ potentialFunctional G ν + ℋ ν) η μ).Nonempty

namespace MainProblemAssumptions

variable {d : ℕ} {G H : EucSpace d → ℝ} {ℋ : WSpace d → EReal} {η₀ : ℝ}

/-- Every finite-valued convex function on $\mathbb{R}^d$ is continuous; in particular $G$ is
continuous. -/
theorem continuous_G (h : MainProblemAssumptions G H ℋ η₀) : Continuous G :=
  continuousOn_univ.1 (by simpa using h.convex_G.continuousOn_interior)

/-- Continuity of the convex potential $H$ on $\mathbb{R}^d$. -/
theorem continuous_H (h : MainProblemAssumptions G H ℋ η₀) : Continuous H :=
  continuousOn_univ.1 (by simpa using h.convex_H.continuousOn_interior)

/-- Integrability of $G$ against every $\mu \in \mathcal{P}_2(\mathbb{R}^d)$. -/
theorem integrable_G (h : MainProblemAssumptions G H ℋ η₀) (μ : WSpace d) :
    Integrable G (wMeasure μ) :=
  h.quadGrowth_G.integrable μ h.continuous_G.aestronglyMeasurable

/-- Integrability of $H$ against every $\mu \in \mathcal{P}_2(\mathbb{R}^d)$. -/
theorem integrable_H (h : MainProblemAssumptions G H ℋ η₀) (μ : WSpace d) :
    Integrable H (wMeasure μ) :=
  h.quadGrowth_H.integrable μ h.continuous_H.aestronglyMeasurable

/-- Under `MainProblemAssumptions`, $\mathcal{E}_G(\mu)$ is the finite Bochner integral
$\int G\,d\mu$. -/
theorem potentialFunctional_G_eq (h : MainProblemAssumptions G H ℋ η₀) (μ : WSpace d) :
    potentialFunctional G μ = ((∫ x, G x ∂(wMeasure μ) : ℝ) : EReal) :=
  potentialFunctional_of_integrable (h.integrable_G μ)

/-- Under `MainProblemAssumptions`, $\mathcal{E}_H(\mu)$ is the finite Bochner integral
$\int H\,d\mu$. -/
theorem potentialFunctional_H_eq (h : MainProblemAssumptions G H ℋ η₀) (μ : WSpace d) :
    potentialFunctional H μ = ((∫ x, H x ∂(wMeasure μ) : ℝ) : EReal) :=
  potentialFunctional_of_integrable (h.integrable_H μ)

/-- Bochner-integral decomposition of $\mathcal{F}(\mu) = \int (G - H)\,d\mu + \mathscr{H}(\mu)$. -/
theorem dcObjective_eq (h : MainProblemAssumptions G H ℋ η₀) (μ : WSpace d) :
    dcObjective G H ℋ μ =
      ((∫ x, G x ∂(wMeasure μ) - ∫ x, H x ∂(wMeasure μ) : ℝ) : EReal) + ℋ μ := by
  have hint : Integrable (fun x ↦ G x - H x) (wMeasure μ) :=
    (h.integrable_G μ).sub (h.integrable_H μ)
  rw [dcObjective_def, potentialFunctional_of_integrable hint,
    integral_sub (h.integrable_G μ) (h.integrable_H μ)]

/-- The composite objective $\mathcal{F}$ never takes the value $-\infty$. -/
theorem dcObjective_ne_bot (h : MainProblemAssumptions G H ℋ η₀) (μ : WSpace d) :
    dcObjective G H ℋ μ ≠ ⊥ := by
  rw [h.dcObjective_eq]
  intro hbot
  rcases EReal.add_eq_bot_iff.1 hbot with h1 | h2
  · exact EReal.coe_ne_bot _ h1
  · exact (isProperFunctional_iff.1 h.proper_reg).1 μ h2

/-- Because $\mathcal{E}_{G-H}$ is real-valued on $\mathcal{P}_2(\mathbb{R}^d)$,
$\mathrm{dom}(\mathcal{F}) = \mathrm{dom}(\mathscr{H})$. -/
theorem effDom_dcObjective_eq (h : MainProblemAssumptions G H ℋ η₀) :
    effDom (dcObjective G H ℋ) = effDom ℋ := by
  ext μ
  simp only [mem_effDom_iff, h.dcObjective_eq, lt_top_iff_ne_top]
  constructor
  · intro htop hℋ
    exact htop (by rw [hℋ, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)])
  · intro hℋ
    exact EReal.add_ne_top (EReal.coe_ne_top _) hℋ

/-- Every point of $\mathrm{dom}(\mathcal{F})$ lies in
$\mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$. -/
theorem isAbsCont_of_mem_effDom_dcObjective (h : MainProblemAssumptions G H ℋ η₀) {μ : WSpace d}
    (hμ : μ ∈ effDom (dcObjective G H ℋ)) :
    IsAbsCont μ :=
  h.dom_subset_absCont (h.effDom_dcObjective_eq ▸ hμ)

end MainProblemAssumptions

/-- Critical point $\mu^* \in \mathrm{dom}(\mathcal{F})$ satisfying
$\partial_F^-(\mathscr{H} + \mathcal{E}_G)(\mu^*) \cap
\partial_F^- \mathcal{E}_H(\mu^*) \ne \emptyset$. -/
def IsCriticalPoint {d : ℕ} (G H : EucSpace d → ℝ) (ℋ : WSpace d → EReal)
    (μ_star : WSpace d) : Prop :=
  μ_star ∈ effDom (dcObjective G H ℋ) ∧
    (frechetSubdiff (fun ν ↦ ℋ ν + potentialFunctional G ν) μ_star ∩
      frechetSubdiff (potentialFunctional H) μ_star).Nonempty

theorem isCriticalPoint_def {d : ℕ} (G H : EucSpace d → ℝ) (ℋ : WSpace d → EReal)
    (μ_star : WSpace d) :
    IsCriticalPoint G H ℋ μ_star =
      (μ_star ∈ effDom (dcObjective G H ℋ) ∧
        (frechetSubdiff (fun ν ↦ ℋ ν + potentialFunctional G ν) μ_star ∩
          frechetSubdiff (potentialFunctional H) μ_star).Nonempty) := by rfl

@[simp]
theorem isCriticalPoint_iff {d : ℕ} {G H : EucSpace d → ℝ} {ℋ : WSpace d → EReal}
    {μ_star : WSpace d} :
    IsCriticalPoint G H ℋ μ_star ↔
      μ_star ∈ effDom (dcObjective G H ℋ) ∧
        (frechetSubdiff (fun ν ↦ ℋ ν + potentialFunctional G ν) μ_star ∩
          frechetSubdiff (potentialFunctional H) μ_star).Nonempty := by rfl

/-- Classical Euclidean convex subdifferential $\partial H(x) \subseteq \mathbb{R}^d$ of a
real-valued function $H : \mathbb{R}^d \to \mathbb{R}$. -/
noncomputable def convexSubdiff {d : ℕ} (H : EucSpace d → ℝ) (x : EucSpace d) :
    Set (EucSpace d) :=
  TauCeti.subdifferential (innerₗ (EucSpace d)) (fun z ↦ (H z : EReal)) x

theorem convexSubdiff_def {d : ℕ} (H : EucSpace d → ℝ) (x : EucSpace d) :
    convexSubdiff H x =
      TauCeti.subdifferential (innerₗ (EucSpace d)) (fun z ↦ (H z : EReal)) x := by rfl

@[simp]
theorem mem_convexSubdiff_iff {d : ℕ} {H : EucSpace d → ℝ} {x v : EucSpace d} :
    v ∈ convexSubdiff H x ↔ ∀ y : EucSpace d, H x + ⟪v, y - x⟫ ≤ H y := by
  rw [convexSubdiff_def, TauCeti.mem_subdifferential_coe_iff]
  refine forall_congr' fun y ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm]

/-- Pointwise subgradient selector $S(x) \in \partial H(x)$ for all $x \in \mathbb{R}^d$. -/
def IsSubgradSelector {d : ℕ} (H : EucSpace d → ℝ) (S : EucSpace d → EucSpace d) : Prop :=
  ∀ x : EucSpace d, S x ∈ convexSubdiff H x

theorem isSubgradSelector_def {d : ℕ} (H : EucSpace d → ℝ) (S : EucSpace d → EucSpace d) :
    IsSubgradSelector H S = ∀ x : EucSpace d, S x ∈ convexSubdiff H x := by rfl

@[simp]
theorem isSubgradSelector_iff {d : ℕ} {H : EucSpace d → ℝ} {S : EucSpace d → EucSpace d} :
    IsSubgradSelector H S ↔ ∀ x : EucSpace d, S x ∈ convexSubdiff H x := by rfl

/-- Borel measurable subgradient selector $S(x) \in \partial H(x)$. -/
def IsMeasurableSelector {d : ℕ} (H : EucSpace d → ℝ) (S : EucSpace d → EucSpace d) : Prop :=
  IsSubgradSelector H S ∧ Measurable S

theorem isMeasurableSelector_def {d : ℕ} (H : EucSpace d → ℝ) (S : EucSpace d → EucSpace d) :
    IsMeasurableSelector H S = (IsSubgradSelector H S ∧ Measurable S) := by rfl

@[simp]
theorem isMeasurableSelector_iff {d : ℕ} {H : EucSpace d → ℝ} {S : EucSpace d → EucSpace d} :
    IsMeasurableSelector H S ↔ IsSubgradSelector H S ∧ Measurable S := by rfl

/-- Semi Forward-Backward Euler iterate pair
$(\{\mu_n\}_{n \in \mathbb{N}}, \{\nu_n\}_{n \in \mathbb{N}})$ driven by a subgradient selector
$S(x) \in \partial H(x)$, where `ν n` represents the forward pushforward
$\nu_{n+1} = (I + \eta S)_\# \mu_n$ and
$\mu_{n+1} \in \mathrm{JKO}_{\eta(\mathcal{E}_G + \mathscr{H})}(\nu_{n+1})$. -/
def IsSemiFBEulerSeq {d : ℕ} (G H : EucSpace d → ℝ) (ℋ : WSpace d → EReal)
    (S : EucSpace d → EucSpace d) (η : ℝ) (μ ν : ℕ → WSpace d) : Prop :=
  IsSubgradSelector H S ∧
    (∀ n : ℕ, wMeasure (ν n) = (wMeasure (μ n)).map (fun x ↦ x + η • S x)) ∧
    (∀ n : ℕ, μ (n + 1) ∈ jko (fun σ ↦ potentialFunctional G σ + ℋ σ) η (ν n))

theorem isSemiFBEulerSeq_def {d : ℕ} (G H : EucSpace d → ℝ) (ℋ : WSpace d → EReal)
    (S : EucSpace d → EucSpace d) (η : ℝ) (μ ν : ℕ → WSpace d) :
    IsSemiFBEulerSeq G H ℋ S η μ ν =
      (IsSubgradSelector H S ∧
        (∀ n : ℕ, wMeasure (ν n) = (wMeasure (μ n)).map (fun x ↦ x + η • S x)) ∧
        (∀ n : ℕ, μ (n + 1) ∈ jko (fun σ ↦ potentialFunctional G σ + ℋ σ) η (ν n))) := by rfl

@[simp]
theorem isSemiFBEulerSeq_iff {d : ℕ} {G H : EucSpace d → ℝ} {ℋ : WSpace d → EReal}
    {S : EucSpace d → EucSpace d} {η : ℝ} {μ ν : ℕ → WSpace d} :
    IsSemiFBEulerSeq G H ℋ S η μ ν ↔
      IsSubgradSelector H S ∧
        (∀ n : ℕ, wMeasure (ν n) = (wMeasure (μ n)).map (fun x ↦ x + η • S x)) ∧
        (∀ n : ℕ, μ (n + 1) ∈ jko (fun σ ↦ potentialFunctional G σ + ℋ σ) η (ν n)) := by rfl

/-- Forward Euler pushforward step $(I + \eta S)_\# \mu$ in $\mathcal{P}_2(\mathbb{R}^d)$,
defaulting to $\mu$ outside the $L^2(\mu)$ domain. -/
noncomputable def forwardStep {d : ℕ} (S : EucSpace d → EucSpace d) (η : ℝ) (μ : WSpace d) :
    WSpace d :=
  @dite _
    (AEMeasurable (fun x ↦ x + η • S x) (wMeasure μ) ∧
      MemLp (fun x ↦ x + η • S x) 2 (wMeasure μ))
    (Classical.dec _)
    (fun h ↦ pushforwardWSpace μ (fun x ↦ x + η • S x) h.1 h.2)
    (fun _ ↦ μ)

/-- When $I + \eta S \in L^2(\mu)$, `forwardStep` agrees with `pushforwardWSpace`. -/
theorem forwardStep_eq_pushforwardWSpace {d : ℕ} {S : EucSpace d → EucSpace d} {η : ℝ}
    {μ : WSpace d} (hT : AEMeasurable (fun x ↦ x + η • S x) (wMeasure μ))
    (hL2 : MemLp (fun x ↦ x + η • S x) 2 (wMeasure μ)) :
    forwardStep S η μ = pushforwardWSpace μ (fun x ↦ x + η • S x) hT hL2 := by
  classical
  simp [forwardStep, hT, hL2]

/-- Identification of `forwardStep S η μ` with any $\nu \in \mathcal{P}_2(\mathbb{R}^d)$ whose
underlying measure equals $(I + \eta S)_\# \mu$. -/
theorem forwardStep_eq_of_wMeasure_eq {d : ℕ} {S : EucSpace d → EucSpace d} {η : ℝ}
    {μ ν : WSpace d} (hS : Measurable S)
    (hν : wMeasure ν = (wMeasure μ).map (fun x ↦ x + η • S x)) :
    forwardStep S η μ = ν := by
  have hT : AEMeasurable (fun x ↦ x + η • S x) (wMeasure μ) :=
    (measurable_id.add (hS.const_smul η)).aemeasurable
  have hL2 : MemLp (fun x ↦ x + η • S x) 2 (wMeasure μ) :=
    TauCeti.memLp_of_hasFiniteMoment_map hT (by rw [← hν, wMeasure_def]; exact ν.hasFiniteMoment)
  rw [forwardStep_eq_pushforwardWSpace hT hL2]
  exact wMeasure_injective ((wMeasure_pushforwardWSpace _ _ hT hL2).trans hν.symm)

/-- Selected backward JKO step in
$\mathrm{JKO}_{\eta(\mathcal{E}_G + \mathscr{H})}((I + \eta S)_\# \mu)$. -/
noncomputable def jkoStep {d : ℕ} (G : EucSpace d → ℝ) (ℋ : WSpace d → EReal)
    (S : EucSpace d → EucSpace d) (η : ℝ) (μ : WSpace d) : WSpace d :=
  @Classical.epsilon (WSpace d) ⟨diracWSpace 0⟩ fun σ ↦
    σ ∈ jko (fun ρ ↦ potentialFunctional G ρ + ℋ ρ) η (forwardStep S η μ)

/-- Whenever the JKO set at `forwardStep S η μ` is nonempty, `jkoStep` belongs to it. -/
theorem jkoStep_mem_jko {d : ℕ} {G : EucSpace d → ℝ} {ℋ : WSpace d → EReal}
    {S : EucSpace d → EucSpace d} {η : ℝ} {μ : WSpace d}
    (hne : (jko (fun ρ ↦ potentialFunctional G ρ + ℋ ρ) η (forwardStep S η μ)).Nonempty) :
    jkoStep G ℋ S η μ ∈ jko (fun ρ ↦ potentialFunctional G ρ + ℋ ρ) η (forwardStep S η μ) :=
  @Classical.epsilon_spec (WSpace d)
    (fun σ ↦ σ ∈ jko (fun ρ ↦ potentialFunctional G ρ + ℋ ρ) η (forwardStep S η μ)) hne

/-- Uniqueness identification for `jkoStep` when the JKO minimizer set is a subsingleton. -/
theorem jkoStep_eq_of_subsingleton {d : ℕ} {G : EucSpace d → ℝ} {ℋ : WSpace d → EReal}
    {S : EucSpace d → EucSpace d} {η : ℝ} {μ σ : WSpace d}
    (hσ : σ ∈ jko (fun ρ ↦ potentialFunctional G ρ + ℋ ρ) η (forwardStep S η μ))
    (hsub : (jko (fun ρ ↦ potentialFunctional G ρ + ℋ ρ) η (forwardStep S η μ)).Subsingleton) :
    jkoStep G ℋ S η μ = σ :=
  hsub (jkoStep_mem_jko ⟨σ, hσ⟩) hσ

/-- Wasserstein (sub)gradient mapping $\mathcal{G}_\eta(\mu)$ defined via the backward JKO step
from $(I + \eta S)_\# \mu$. -/
noncomputable def wassersteinGradMapping {d : ℕ} (G : EucSpace d → ℝ) (ℋ : WSpace d → EReal)
    (S : EucSpace d → EucSpace d) (η : ℝ) (μ : WSpace d) : EucSpace d → EucSpace d :=
  fun x ↦ η⁻¹ • (x - optimalTransportMap μ (jkoStep G ℋ S η μ) x)

theorem wassersteinGradMapping_def {d : ℕ} (G : EucSpace d → ℝ) (ℋ : WSpace d → EReal)
    (S : EucSpace d → EucSpace d) (η : ℝ) (μ : WSpace d) :
    wassersteinGradMapping G ℋ S η μ =
      fun x ↦ η⁻¹ • (x - optimalTransportMap μ (jkoStep G ℋ S η μ) x) := by rfl

@[simp]
theorem wassersteinGradMapping_apply {d : ℕ} (G : EucSpace d → ℝ) (ℋ : WSpace d → EReal)
    (S : EucSpace d → EucSpace d) (η : ℝ) (μ : WSpace d) (x : EucSpace d) :
    wassersteinGradMapping G ℋ S η μ x =
      η⁻¹ • (x - optimalTransportMap μ (jkoStep G ℋ S η μ) x) := by rfl

/-- Squared $L^2(\mathbb{R}^d, \mathbb{R}^d, \mu)$ norm $\|\mathcal{G}_\eta(\mu)\|_{L^2(\mu)}^2$
of the Wasserstein (sub)gradient mapping. -/
noncomputable def wassersteinGradMappingSqNorm {d : ℕ} (G : EucSpace d → ℝ) (ℋ : WSpace d → EReal)
    (S : EucSpace d → EucSpace d) (η : ℝ) (μ : WSpace d) : ℝ :=
  ∫ x, ‖wassersteinGradMapping G ℋ S η μ x‖ ^ 2 ∂(wMeasure μ)

theorem wassersteinGradMappingSqNorm_def {d : ℕ} (G : EucSpace d → ℝ) (ℋ : WSpace d → EReal)
    (S : EucSpace d → EucSpace d) (η : ℝ) (μ : WSpace d) :
    wassersteinGradMappingSqNorm G ℋ S η μ =
      ∫ x, ‖wassersteinGradMapping G ℋ S η μ x‖ ^ 2 ∂(wMeasure μ) := by rfl

/-- For $\mu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$,
$\|\mathcal{G}_\eta(\mu)\|_{L^2(\mu)}^2 = \eta^{-2} W_2^2(\mu, \text{jkoStep})$. -/
theorem IsAbsCont.wassersteinGradMappingSqNorm_eq_dist_sq_div {d : ℕ} {μ : WSpace d}
    (hμ : IsAbsCont μ) (G : EucSpace d → ℝ) (ℋ : WSpace d → EReal)
    (S : EucSpace d → EucSpace d) (η : ℝ) :
    wassersteinGradMappingSqNorm G ℋ S η μ = dist μ (jkoStep G ℋ S η μ) ^ 2 / η ^ 2 := by
  rw [wassersteinGradMappingSqNorm_def]
  have hpt : (fun x ↦ ‖wassersteinGradMapping G ℋ S η μ x‖ ^ 2) =
      fun x ↦ η⁻¹ ^ 2 * ‖x - optimalTransportMap μ (jkoStep G ℋ S η μ) x‖ ^ 2 := by
    ext x
    rw [wassersteinGradMapping_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hpt, integral_const_mul, ← hμ.dist_sq_eq_integral_optimalTransportMap, inv_pow,
    div_eq_inv_mul]

/-- Extended-nonnegative distance $\mathrm{dist}(0, \partial_F^- \varphi(\mu)) :=
\inf_{\xi \in \partial_F^- \varphi(\mu)} \|\xi\|_{L^2(\mu)}$, taking value $+\infty$ when
$\partial_F^- \varphi(\mu) = \emptyset$. -/
noncomputable def frechetSubdiffEDistZero {d : ℕ} (φ : WSpace d → EReal) (μ : WSpace d) : ℝ≥0∞ :=
  ⨅ ξ ∈ frechetSubdiff φ μ, (‖ξ‖₊ : ℝ≥0∞)

theorem frechetSubdiffEDistZero_def {d : ℕ} (φ : WSpace d → EReal) (μ : WSpace d) :
    frechetSubdiffEDistZero φ μ = ⨅ ξ ∈ frechetSubdiff φ μ, (‖ξ‖₊ : ℝ≥0∞) := by rfl

/-- Every element $\xi \in \partial_F^- \varphi(\mu)$ upper bounds
`frechetSubdiffEDistZero φ μ`. -/
theorem frechetSubdiffEDistZero_le_of_mem {d : ℕ} {φ : WSpace d → EReal} {μ : WSpace d}
    {ξ : Lp (EucSpace d) 2 (wMeasure μ)} (hξ : ξ ∈ frechetSubdiff φ μ) :
    frechetSubdiffEDistZero φ μ ≤ (‖ξ‖₊ : ℝ≥0∞) := by
  rw [frechetSubdiffEDistZero_def]
  exact iInf₂_le ξ hξ

@[simp]
theorem frechetSubdiffEDistZero_eq_top_iff {d : ℕ} {φ : WSpace d → EReal} {μ : WSpace d} :
    frechetSubdiffEDistZero φ μ = ∞ ↔ frechetSubdiff φ μ = ∅ := by
  rw [frechetSubdiffEDistZero_def, iInf_eq_top, Set.eq_empty_iff_forall_notMem]
  refine forall_congr' fun ξ ↦ ?_
  simp

/-- Real-valued distance $\mathrm{dist}(0, \partial_F^- \varphi(\mu))$ from $0$ to the Fréchet
subdifferential in $L^2(\mathbb{R}^d, \mathbb{R}^d, \mu)$. -/
noncomputable def frechetSubdiffDistZero {d : ℕ} (φ : WSpace d → EReal) (μ : WSpace d) : ℝ :=
  (frechetSubdiffEDistZero φ μ).toReal

theorem frechetSubdiffDistZero_def {d : ℕ} (φ : WSpace d → EReal) (μ : WSpace d) :
    frechetSubdiffDistZero φ μ = (frechetSubdiffEDistZero φ μ).toReal := by rfl

/-- Nonnegativity of $\mathrm{dist}(0, \partial_F^- \varphi(\mu))$. -/
theorem frechetSubdiffDistZero_nonneg {d : ℕ} (φ : WSpace d → EReal) (μ : WSpace d) :
    0 ≤ frechetSubdiffDistZero φ μ := by
  rw [frechetSubdiffDistZero_def]
  exact ENNReal.toReal_nonneg

/-- Any subgradient $\xi \in \partial_F^- \varphi(\mu)$ satisfies
$\mathrm{dist}(0, \partial_F^- \varphi(\mu)) \le \|\xi\|_{L^2(\mu)}$. -/
theorem frechetSubdiffDistZero_le_of_mem {d : ℕ} {φ : WSpace d → EReal} {μ : WSpace d}
    {ξ : Lp (EucSpace d) 2 (wMeasure μ)} (hξ : ξ ∈ frechetSubdiff φ μ) :
    frechetSubdiffDistZero φ μ ≤ ‖ξ‖ := by
  rw [frechetSubdiffDistZero_def]
  exact (ENNReal.toReal_mono ENNReal.coe_ne_top (frechetSubdiffEDistZero_le_of_mem hξ)).trans_eq
    ((ENNReal.coe_toReal ‖ξ‖₊).trans (coe_nnNorm ξ))

/-- Twice continuous differentiability of $H \in C^2(\mathbb{R}^d)$ with Hessian uniformly
bounded in operator norm by $L_H \ge 0$. -/
def HasUniformlyBoundedHessian {d : ℕ} (H : EucSpace d → ℝ) (L_H : ℝ) : Prop :=
  ContDiff ℝ 2 H ∧ 0 ≤ L_H ∧ ∀ x : EucSpace d, ‖fderiv ℝ (gradient H) x‖ ≤ L_H

theorem hasUniformlyBoundedHessian_def {d : ℕ} (H : EucSpace d → ℝ) (L_H : ℝ) :
    HasUniformlyBoundedHessian H L_H =
      (ContDiff ℝ 2 H ∧ 0 ≤ L_H ∧ ∀ x : EucSpace d, ‖fderiv ℝ (gradient H) x‖ ≤ L_H) := by
  rfl

@[simp]
theorem hasUniformlyBoundedHessian_iff {d : ℕ} {H : EucSpace d → ℝ} {L_H : ℝ} :
    HasUniformlyBoundedHessian H L_H ↔
      ContDiff ℝ 2 H ∧ 0 ≤ L_H ∧ ∀ x : EucSpace d, ‖fderiv ℝ (gradient H) x‖ ≤ L_H := by
  rfl

/-- Under `HasUniformlyBoundedHessian`, $\nabla H$ is $C^1$ on $\mathbb{R}^d$. -/
theorem HasUniformlyBoundedHessian.contDiff_gradient {d : ℕ} {H : EucSpace d → ℝ} {L_H : ℝ}
    (hH : HasUniformlyBoundedHessian H L_H) :
    ContDiff ℝ 1 (gradient H) := by
  have hf : ContDiff ℝ 1 (fderiv ℝ H) := hH.1.fderiv_right (by norm_num)
  exact (InnerProductSpace.toDual ℝ (EucSpace d)).symm.contDiff.comp hf

/-- Under `HasUniformlyBoundedHessian`, $\nabla H$ is differentiable on $\mathbb{R}^d$. -/
theorem HasUniformlyBoundedHessian.differentiable_gradient {d : ℕ} {H : EucSpace d → ℝ} {L_H : ℝ}
    (hH : HasUniformlyBoundedHessian H L_H) :
    Differentiable ℝ (gradient H) :=
  hH.contDiff_gradient.differentiable (by norm_num)

/-- Global $L_H$-Lipschitz continuity of $\nabla H$ when $H \in C^2(\mathbb{R}^d)$ has Hessian
uniformly bounded by $L_H$. -/
theorem HasUniformlyBoundedHessian.lipschitz_gradient {d : ℕ} {H : EucSpace d → ℝ} {L_H : ℝ}
    (hH : HasUniformlyBoundedHessian H L_H) (x y : EucSpace d) :
    ‖gradient H x - gradient H y‖ ≤ L_H * ‖x - y‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hH.differentiable_gradient z) (fun z _ ↦ hH.2.2 z) convex_univ trivial trivial

/-- Real power $x^\theta$ adopting the Łojasiewicz convention $0^0 = 0$ at $x = 0$. -/
noncomputable def zeroZeroPow (x θ : ℝ) : ℝ :=
  if x = 0 then 0 else x ^ θ

theorem zeroZeroPow_def (x θ : ℝ) :
    zeroZeroPow x θ = if x = 0 then 0 else x ^ θ := by
  rfl

@[simp]
theorem zeroZeroPow_zero_left (θ : ℝ) : zeroZeroPow 0 θ = 0 := by
  simp [zeroZeroPow]

/-- Away from $x = 0$, `zeroZeroPow x θ` coincides with `x ^ θ`. -/
theorem zeroZeroPow_of_ne_zero {x : ℝ} (hx : x ≠ 0) (θ : ℝ) :
    zeroZeroPow x θ = x ^ θ := by
  simp [zeroZeroPow, hx]

/-- For $x > 0$, `zeroZeroPow x θ` coincides with `x ^ θ`. -/
theorem zeroZeroPow_of_pos {x : ℝ} (hx : 0 < x) (θ : ℝ) :
    zeroZeroPow x θ = x ^ θ :=
  zeroZeroPow_of_ne_zero hx.ne' θ

/-- For $\theta > 0$, `zeroZeroPow x θ` agrees with `x ^ θ` for all $x \in \mathbb{R}$. -/
theorem zeroZeroPow_of_theta_pos {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    zeroZeroPow x θ = x ^ θ := by
  by_cases hx : x = 0
  · subst hx
    simp [Real.zero_rpow hθ.ne']
  · exact zeroZeroPow_of_ne_zero hx θ

/-- Nonnegativity of `zeroZeroPow x θ` for $x \ge 0$. -/
theorem zeroZeroPow_nonneg {x : ℝ} (hx : 0 ≤ x) (θ : ℝ) :
    0 ≤ zeroZeroPow x θ := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · rw [zeroZeroPow_of_ne_zero hx0]
    exact Real.rpow_nonneg hx θ

/-- Wasserstein Łojasiewicz inequality with optimal value $\varphi^* \in \mathbb{R}$, sub-optimality
threshold $r_0 \in (0, +\infty]$, constant $c > 0$, and exponent $\theta \in [0, 1)$, under the
conventions $0^0 = 0$ and $\inf \emptyset = +\infty$. -/
def SatisfiesWassersteinLojasiewicz {d : ℕ} (φ : WSpace d → EReal) (φ_star : ℝ) (r₀ : EReal)
    (c θ : ℝ) : Prop :=
  IsGLB (Set.range φ) (φ_star : EReal) ∧ (0 : EReal) < r₀ ∧ θ ∈ Set.Ico (0 : ℝ) 1 ∧ 0 < c ∧
    ∀ μ : WSpace d, φ μ - (φ_star : EReal) < r₀ →
      ENNReal.ofReal (c * zeroZeroPow ((φ μ).toReal - φ_star) θ) ≤ frechetSubdiffEDistZero φ μ

theorem satisfiesWassersteinLojasiewicz_def {d : ℕ} (φ : WSpace d → EReal) (φ_star : ℝ)
    (r₀ : EReal) (c θ : ℝ) :
    SatisfiesWassersteinLojasiewicz φ φ_star r₀ c θ =
      (IsGLB (Set.range φ) (φ_star : EReal) ∧ (0 : EReal) < r₀ ∧ θ ∈ Set.Ico (0 : ℝ) 1 ∧ 0 < c ∧
        ∀ μ : WSpace d, φ μ - (φ_star : EReal) < r₀ →
          ENNReal.ofReal (c * zeroZeroPow ((φ μ).toReal - φ_star) θ) ≤
            frechetSubdiffEDistZero φ μ) := by
  rfl

@[simp]
theorem satisfiesWassersteinLojasiewicz_iff {d : ℕ} {φ : WSpace d → EReal} {φ_star : ℝ}
    {r₀ : EReal} {c θ : ℝ} :
    SatisfiesWassersteinLojasiewicz φ φ_star r₀ c θ ↔
      IsGLB (Set.range φ) (φ_star : EReal) ∧ (0 : EReal) < r₀ ∧ θ ∈ Set.Ico (0 : ℝ) 1 ∧ 0 < c ∧
        ∀ μ : WSpace d, φ μ - (φ_star : EReal) < r₀ →
          ENNReal.ofReal (c * zeroZeroPow ((φ μ).toReal - φ_star) θ) ≤
            frechetSubdiffEDistZero φ μ := by
  rfl

end Papers.arxiv_2406_00502
