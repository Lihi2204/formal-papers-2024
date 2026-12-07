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

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Papers.arxiv_2406_00502.Defs
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2406_00502.ConvexTransport
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.MongeAmpere.Interpolation
import TauCeti.Analysis.Sobolev.SmoothCutoff
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
import TauCeti.MeasureTheory.OptimalTransport.Stability
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Subdifferential Calculus and First-Order Optimality in the Wasserstein Space

This module develops the subdifferential calculus, tangent-space projection theory for Wasserstein
gradients, and first-order optimality characterizations (Fréchet stationarity and
difference-of-convex criticality) in $\mathcal{P}_2(\mathbb{R}^d)$, together with an
effective-domain sharpness counterexample for local optimality.

## Main declarations

* `Papers.«arxiv-2406.00502».mem_frechetSubdiff_iff_forall_optimalTransportMap`: global Brenier-map
  characterization of $\partial_F^- \varphi(\mu)$ for geodesically convex functionals at
  $\mu \in \mathrm{dom}(\varphi) \cap \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$.
* `Papers.«arxiv-2406.00502».isFrechetStationaryPoint_of_isLocalMinimizer`,
  `Papers.«arxiv-2406.00502».exists_isLocalMinimizer_not_isFrechetStationaryPoint`,
  `Papers.«arxiv-2406.00502».isGlobalMinimizer_of_isFrechetStationaryPoint`: first-order necessary
  and sufficient optimality conditions and effective-domain sharpness.
* `Papers.«arxiv-2406.00502».frechetSubdiff_add_subset`,
  `Papers.«arxiv-2406.00502».frechetSubdiff_add_eq_of_isWassersteinGradient`: superadditivity and
  exact sum rule for Fréchet subdifferentials.
* `Papers.«arxiv-2406.00502».IsAbsCont.toLp_optimalTransportMap_mem_wassersteinTangentSpace`,
  `Papers.«arxiv-2406.00502».starProjection_eq_of_isWassersteinGradient`,
  `Papers.«arxiv-2406.00502».IsAbsCont.isWassersteinGradient_starProjection`,
  `Papers.«arxiv-2406.00502».ae_eq_zero_of_isLocalMinimizer_of_isWassersteinGradient`: tangent-space
  membership of Brenier maps, uniqueness and validity of the parallel Wasserstein gradient in
  $\mathrm{Tan}_\mu \mathcal{P}_2(\mathbb{R}^d)$, and its almost-everywhere vanishing at local
  minimizers.
* `Papers.«arxiv-2406.00502».isCriticalPoint_of_isLocalMinimizer`,
  `Papers.«arxiv-2406.00502».isFrechetStationaryPoint_of_isCriticalPoint_of_isWassersteinGradient`:
  DC criticality of local minimizers and upgrade of DC critical points to Fréchet stationarity
  under Wasserstein differentiability of $\mathcal{E}_H$.

## Source correspondence

* `arXiv:2406.00502v3` (`plain.tex`, Section 2, Section 3, and Appendix A):
  `\label{subsect:subdiffcalwass}`, `\label{subsect:optiminwassspace}`,
  `\label{subsect:optcharac}`, `\label{thm:characFrechet}`, `\label{lem:Frechetlocal}`,
  `\label{lem:suffiglobal}`, `\label{lem:critlocal}`, `\label{lem:sumrule}`.

## Formalization notes

* In `\label{lem:Frechetlocal}`, a local minimizer $\mu^*$ of a proper functional $\varphi$ must
  additionally lie in $\mathrm{dom}(\varphi)$; otherwise $\varphi(\mu^*) = +\infty$ yields
  $\partial_F^- \varphi(\mu^*) = \emptyset$
  (`exists_isLocalMinimizer_not_isFrechetStationaryPoint`).
-/

public section

namespace Papers.arxiv_2406_00502

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction Gradient Pointwise
  RealInnerProductSpace

/-! ### Section 1: Global Brenier-map characterization of Fréchet subdifferentials -/

private lemma add_le_of_forall_exists_pos_le {r s A d : ℝ} (hd : 0 ≤ d)
    (h : ∀ ε > 0, ∃ t ∈ Ioc (0 : ℝ) 1, r + (t * A - ε * (t * d)) ≤ (1 - t) * r + t * s) :
    r + A ≤ s := by
  have hK : 0 < d + 1 := by positivity
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨t, ht, hts⟩ := h (η / (d + 1)) (by positivity)
  have hεK : η / (d + 1) * (d + 1) = η := div_mul_cancel₀ η hK.ne'
  have hdiv : A - η / (d + 1) * d ≤ s - r := by
    have hmul : t * (A - η / (d + 1) * d) ≤ t * (s - r) := by nlinarith
    exact le_of_mul_le_mul_left hmul ht.1
  have hηpos : 0 ≤ η / (d + 1) := by positivity
  nlinarith

private lemma integral_graphPlan_optimalTransportMap_inner {d : ℕ} {μ : WSpace d} (hμ : IsAbsCont μ)
    (ν : WSpace d) (ξ : Lp (EucSpace d) 2 (wMeasure μ)) :
    ∫ z, ⟪ξ z.1, z.2 - z.1⟫ ∂(TauCeti.graphPlan (optimalTransportMap μ ν) (wMeasure μ)) =
      ∫ x, ⟪ξ x, optimalTransportMap μ ν x - x⟫ ∂(wMeasure μ) := by
  have hfst : MeasurePreserving Prod.fst
      (TauCeti.graphPlan (optimalTransportMap μ ν) (wMeasure μ)) (wMeasure μ) :=
    (TauCeti.isCoupling_graphPlan (hμ.hasLaw_optimalTransportMap ν)).measurePreserving_fst
  have hm : AEStronglyMeasurable (fun z : EucSpace d × EucSpace d ↦ ⟪ξ z.1, z.2 - z.1⟫)
      (TauCeti.graphPlan (optimalTransportMap μ ν) (wMeasure μ)) :=
    ((Lp.aestronglyMeasurable ξ).comp_measurePreserving hfst).inner (by fun_prop)
  exact TauCeti.integral_graphPlan (measurable_optimalTransportMap μ ν).aemeasurable hm

/-- Global Brenier-map characterization of $\partial_F^- \varphi(\mu)$ for functionals convex along
Wasserstein geodesics starting at $\mu \in \mathrm{dom}(\varphi) \cap
\mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$: a vector field
$\xi \in L^2(\mathbb{R}^d, \mathbb{R}^d, \mu)$ belongs to $\partial_F^- \varphi(\mu)$ if and only
if $\varphi(\mu) + \int \langle \xi(x), T_\mu^\nu(x) - x \rangle\,d\mu(x) \le \varphi(\nu)$ for all
$\nu \in \mathrm{dom}(\varphi)$. -/
theorem mem_frechetSubdiff_iff_forall_optimalTransportMap {d : ℕ} {φ : WSpace d → EReal}
    {μ : WSpace d} {ξ : Lp (EucSpace d) 2 (wMeasure μ)} (hbot : ∀ ν, φ ν ≠ ⊥)
    (hconv : IsConvexAlongAbsContGeodesics φ) (hdom : μ ∈ effDom φ) (habs : IsAbsCont μ) :
    ξ ∈ frechetSubdiff φ μ ↔
      ∀ ν ∈ effDom φ,
        φ μ + ((∫ x, ⟪ξ x, optimalTransportMap μ ν x - x⟫ ∂(wMeasure μ) : ℝ) : EReal) ≤ φ ν := by
  have hμ_top : φ μ ≠ ⊤ := lt_top_iff_ne_top.1 (mem_effDom_iff.1 hdom)
  constructor
  · intro hξ ν hν_dom
    have hν_top : φ ν ≠ ⊤ := lt_top_iff_ne_top.1 (mem_effDom_iff.1 hν_dom)
    rw [mem_frechetSubdiff_iff] at hξ
    set γ := TauCeti.graphPlan (optimalTransportMap μ ν) (wMeasure μ)
    have hγ : TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2 ^ (2 : ℝ)) γ
        (wMeasure μ) (wMeasure ν) :=
      (habs.isOptimalCoupling_iff_eq_graphPlan ν).2 rfl
    have hγ' := hγ
    rw [wMeasure_def, wMeasure_def] at hγ'
    obtain ⟨c, hc, hopt⟩ := TauCeti.WassersteinSpace.exists_isGeodesicSegment_isOptimalCoupling
      (p := 2) ENNReal.ofNat_ne_top (by simpa only [ENNReal.toReal_ofNat] using hγ')
    simp only [ENNReal.toReal_ofNat] at hopt
    rw [isConvexAlongAbsContGeodesics_def] at hconv
    have hseg := hc.convexAlong_iff.1 (hconv habs hμ_top hν_top hc)
    obtain ⟨r, hr⟩ : ∃ r : ℝ, φ μ = r := ⟨(φ μ).toReal, (EReal.coe_toReal hμ_top (hbot μ)).symm⟩
    obtain ⟨s, hs⟩ : ∃ s : ℝ, φ ν = s := ⟨(φ ν).toReal, (EReal.coe_toReal hν_top (hbot ν)).symm⟩
    rw [← integral_graphPlan_optimalTransportMap_inner habs ν ξ, hr, hs, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    refine add_le_of_forall_exists_pos_le (dist_nonneg (x := μ) (y := ν)) fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hξ.2.2 ε hε)
    set D := dist μ ν
    set t := min 1 (δ / (D + 1)) / 2
    have ht0 : 0 < t := by positivity
    have ht_le : t ≤ min 1 (δ / (D + 1)) := half_le_self (by positivity)
    have ht1 : t ≤ 1 := ht_le.trans (min_le_left _ _)
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1⟩
    have htd : t * D < δ := by
      have h1 : t ≤ δ / (D + 1) := ht_le.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith [dist_nonneg (x := μ) (y := ν)]
    have hdist : dist μ (c t) = t * D := hc.dist_source_apply ht
    have hopt' : TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2 ^ (2 : ℝ))
        (γ.map fun z ↦ (z.1, (1 - t) • z.1 + t • z.2)) (wMeasure μ) (wMeasure (c t)) := by
      rw [wMeasure_def, wMeasure_def]
      exact hopt t ht
    have hlow := hball (y := c t) (by rwa [dist_comm, hdist]) _ hopt'
    rw [hopt'.toIsCoupling.integral_inner_map_smul_add_smul, hdist, hr, ← EReal.coe_add] at hlow
    have hup := hseg t ht
    simp only [zero_div, zero_mul, EReal.coe_zero, sub_zero, hr, hs, ← EReal.coe_mul,
      ← EReal.coe_add] at hup
    exact ⟨t, ⟨ht0, ht1⟩, EReal.coe_le_coe_iff.1 (hlow.trans hup)⟩
  · intro h
    rw [habs.mem_frechetSubdiff_iff]
    refine ⟨hbot μ, hμ_top, fun ε hε ↦ .of_forall fun ν ↦ ?_⟩
    by_cases hν_top : φ ν = ⊤
    · rw [hν_top]
      exact le_top
    · refine (add_le_add le_rfl (EReal.coe_le_coe_iff.2 ?_)).trans
        (h ν (mem_effDom_iff.2 (lt_top_iff_ne_top.2 hν_top)))
      have hd : 0 ≤ ε * dist μ ν := mul_nonneg hε.le dist_nonneg
      linarith

/-! ### Section 2: First-order optimality conditions and effective-domain sharpness -/

/-- First-order necessary optimality condition: any local minimizer
$\mu^* \in \mathrm{dom}(\varphi)$ of a proper functional
$\varphi : \mathcal{P}_2(\mathbb{R}^d) \to (-\infty, +\infty]$ is a Fréchet stationary point
($0 \in \partial_F^- \varphi(\mu^*)$). -/
theorem isFrechetStationaryPoint_of_isLocalMinimizer {d : ℕ} {φ : WSpace d → EReal}
    {μ_star : WSpace d} (hprop : IsProperFunctional φ) (hdom : μ_star ∈ effDom φ)
    (hloc : IsLocalMinimizer φ μ_star) :
    IsFrechetStationaryPoint φ μ_star := by
  rw [isFrechetStationaryPoint_iff, mem_frechetSubdiff_iff]
  obtain ⟨r, hr, hmin⟩ := isLocalMinimizer_iff.1 hloc
  refine ⟨(isProperFunctional_iff.1 hprop).1 μ_star, lt_top_iff_ne_top.1 (mem_effDom_iff.1 hdom),
    fun ε hε ↦ ?_⟩
  filter_upwards [Metric.ball_mem_nhds μ_star hr] with ν hν γ hγ
  have hzero : ∫ z, ⟪(0 : Lp (EucSpace d) 2 (wMeasure μ_star)) z.1, z.2 - z.1⟫ ∂γ = 0 := by
    have h0 := hγ.toIsCoupling.measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_zero (EucSpace d) 2 (wMeasure μ_star))
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [h0] with z hz
    change (0 : Lp (EucSpace d) 2 (wMeasure μ_star)) z.1 = 0 at hz
    change ⟪(0 : Lp (EucSpace d) 2 (wMeasure μ_star)) z.1, z.2 - z.1⟫ = 0
    rw [hz, inner_zero_left]
  rw [hzero, zero_sub]
  have hle0 : ((- (ε * dist μ_star ν) : ℝ) : EReal) ≤ (0 : EReal) :=
    EReal.coe_le_coe_iff.2 (neg_nonpos.2 (mul_nonneg hε.le dist_nonneg))
  exact (add_le_add le_rfl hle0).trans ((add_zero (φ μ_star)).trans_le (hmin ν hν))

/-- Counterexample showing that $\mu^* \in \mathrm{dom}(\varphi)$ cannot be omitted in
`isFrechetStationaryPoint_of_isLocalMinimizer`: a proper functional on $\mathcal{P}_2(\mathbb{R})$
can admit an isolated point outside $\mathrm{dom}(\varphi)$ as a local minimizer (with value
$+\infty$), where $\partial_F^- \varphi(\mu^*) = \emptyset$. -/
theorem exists_isLocalMinimizer_not_isFrechetStationaryPoint :
    ∃ (φ : WSpace 1 → EReal) (μ_star : WSpace 1),
      IsProperFunctional φ ∧ IsLocalMinimizer φ μ_star ∧ ¬ IsFrechetStationaryPoint φ μ_star := by
  classical
  let x₁ : EucSpace 1 := EuclideanSpace.single 0 1
  let ν₁ : WSpace 1 := diracWSpace x₁
  let μ_star : WSpace 1 := diracWSpace 0
  let φ : WSpace 1 → EReal := fun ν ↦ if ν = ν₁ then 0 else ⊤
  have hne : ν₁ ≠ μ_star := by
    intro heq
    have hm := congrArg (fun σ ↦ wMeasure σ ({x₁} : Set (EucSpace 1))) heq
    have hx10 : x₁ ≠ 0 := by
      intro h0
      have := congrArg (fun v : EucSpace 1 ↦ v 0) h0
      simp [x₁] at this
    simp [ν₁, μ_star, Set.mem_singleton_iff, hx10.symm] at hm
  refine ⟨φ, μ_star, isProperFunctional_iff.2 ?_, isLocalMinimizer_iff.2 ?_, ?_⟩
  · refine ⟨fun ν ↦ ?_, ⟨ν₁, by simp [φ]⟩⟩
    dsimp only [φ]
    split_ifs <;> simp
  · refine ⟨dist ν₁ μ_star, dist_pos.2 hne, fun μ hμ ↦ ?_⟩
    have hμne : μ ≠ ν₁ := fun h ↦ (h ▸ hμ).false
    simp [φ, hμne, hne.symm]
  · rw [isFrechetStationaryPoint_iff, mem_frechetSubdiff_iff]
    rintro ⟨-, htop, -⟩
    exact htop (by simp [φ, hne.symm])

/-- First-order sufficient optimality condition under geodesic convexity (`lem:suffiglobal`): if
$\varphi$ is geodesically convex on $\mathcal{P}_2(\mathbb{R}^d)$, then any Fréchet stationary
point $\mu^*$ is a global minimizer of $\varphi$. -/
theorem isGlobalMinimizer_of_isFrechetStationaryPoint {d : ℕ} {φ : WSpace d → EReal}
    {μ_star : WSpace d} (hconv : IsConvexAlongGeodesics φ)
    (hstat : IsFrechetStationaryPoint φ μ_star) :
    IsGlobalMinimizer φ μ_star := by
  rw [isFrechetStationaryPoint_iff] at hstat
  obtain ⟨hbot, htop, -⟩ := mem_frechetSubdiff_iff.1 hstat
  have hall := (hconv.mem_frechetSubdiff_iff hbot htop).1 hstat
  rw [isGlobalMinimizer_iff]
  intro μ
  obtain ⟨γ, hγ⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow (wMeasure μ_star) (wMeasure μ) 2
  have h0 : ∫ z, ⟪(0 : Lp (EucSpace d) 2 (wMeasure μ_star)) z.1, z.2 - z.1⟫ ∂γ = 0 := by
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [hγ.toIsCoupling.measurePreserving_fst.quasiMeasurePreserving.ae
      (Lp.coeFn_zero (EucSpace d) 2 (wMeasure μ_star))] with z hz
    change (0 : Lp (EucSpace d) 2 (wMeasure μ_star)) z.1 = 0 at hz
    change ⟪(0 : Lp (EucSpace d) 2 (wMeasure μ_star)) z.1, z.2 - z.1⟫ = 0
    rw [hz, inner_zero_left]
  simpa [h0] using hall μ γ hγ

/-- Variant of `isGlobalMinimizer_of_isFrechetStationaryPoint` when geodesic convexity is assumed
only along geodesics starting in $\mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$ and
$\mu^* \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$. -/
theorem IsAbsCont.isGlobalMinimizer_of_isFrechetStationaryPoint {d : ℕ} {φ : WSpace d → EReal}
    {μ_star : WSpace d} (habs : IsAbsCont μ_star) (hprop : IsProperFunctional φ)
    (hconv : IsConvexAlongAbsContGeodesics φ) (hstat : IsFrechetStationaryPoint φ μ_star) :
    IsGlobalMinimizer φ μ_star := by
  rw [isFrechetStationaryPoint_iff] at hstat
  have hdom : μ_star ∈ effDom φ :=
    mem_effDom_iff.2
      (lt_top_iff_ne_top.2 (Papers.arxiv_2406_00502.mem_frechetSubdiff_iff.1 hstat).2.1)
  have hall :=
    (mem_frechetSubdiff_iff_forall_optimalTransportMap (isProperFunctional_iff.1 hprop).1 hconv
      hdom habs).1 hstat
  rw [isGlobalMinimizer_iff]
  intro μ
  by_cases hμ : μ ∈ effDom φ
  · have h0 : ∫ x, ⟪(0 : Lp (EucSpace d) 2 (wMeasure μ_star)) x,
        optimalTransportMap μ_star μ x - x⟫ ∂(wMeasure μ_star) = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [Lp.coeFn_zero (EucSpace d) 2 (wMeasure μ_star)] with x hx
      change (0 : Lp (EucSpace d) 2 (wMeasure μ_star)) x = 0 at hx
      change ⟪(0 : Lp (EucSpace d) 2 (wMeasure μ_star)) x, optimalTransportMap μ_star μ x - x⟫ = 0
      rw [hx, inner_zero_left]
    simpa [h0] using hall μ hμ
  · simp only [mem_effDom_iff, not_lt, top_le_iff] at hμ
    rw [hμ]
    exact le_top

/-! ### Section 3: Sum rules, tangent-space orthogonality, and DC criticality -/

private lemma eventually_ne_bot_of_mem_frechetSubdiff {d : ℕ} {φ : WSpace d → EReal}
    {μ : WSpace d} {ξ : Lp (EucSpace d) 2 (wMeasure μ)} (hξ : ξ ∈ frechetSubdiff φ μ) :
    ∀ᶠ ν in 𝓝 μ, φ ν ≠ ⊥ := by
  rw [mem_frechetSubdiff_iff] at hξ
  obtain ⟨r, hr⟩ : ∃ r : ℝ, φ μ = r := ⟨(φ μ).toReal, (EReal.coe_toReal hξ.2.1 hξ.1).symm⟩
  filter_upwards [hξ.2.2 1 one_pos] with ν hν
  obtain ⟨γ, hγ⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow (wMeasure μ) (wMeasure ν) 2
  have hle := hν γ hγ
  rw [hr, ← EReal.coe_add] at hle
  exact fun hbot ↦ EReal.coe_ne_bot _ (le_bot_iff.1 (hbot ▸ hle))

private lemma frechetSubdiff_congr_nhds {d : ℕ} {φ₁ φ₂ : WSpace d → EReal} {μ : WSpace d}
    (h : φ₁ =ᶠ[𝓝 μ] φ₂) :
    frechetSubdiff φ₁ μ = frechetSubdiff φ₂ μ := by
  ext ξ
  simp only [mem_frechetSubdiff_iff, h.self_of_nhds]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun ε _ ↦
    Filter.eventually_congr ?_
  filter_upwards [h] with ν hν
  simp_rw [hν]

private lemma ereal_add_coe_sub_coe (x : EReal) (v : ℝ) :
    (x + (v : EReal)) + ((-v : ℝ) : EReal) = x := by
  induction x using EReal.rec with
  | bot => simp
  | top => simp
  | coe u =>
    rw [← EReal.coe_add, ← EReal.coe_add]
    congr 1
    ring

private lemma add_mem_frechetSubdiff_add {d : ℕ} {U V : WSpace d → EReal} {μ : WSpace d}
    {ξ η : Lp (EucSpace d) 2 (wMeasure μ)} (hξ : ξ ∈ frechetSubdiff U μ)
    (hη : η ∈ frechetSubdiff V μ) :
    ξ + η ∈ frechetSubdiff (fun ν ↦ U ν + V ν) μ := by
  rw [mem_frechetSubdiff_iff] at hξ hη ⊢
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℝ, U μ = r₁ := ⟨(U μ).toReal, (EReal.coe_toReal hξ.2.1 hξ.1).symm⟩
  obtain ⟨r₂, hr₂⟩ : ∃ r₂ : ℝ, V μ = r₂ := ⟨(V μ).toReal, (EReal.coe_toReal hη.2.1 hη.1).symm⟩
  refine ⟨by rw [hr₁, hr₂, ← EReal.coe_add]; exact EReal.coe_ne_bot _,
    by rw [hr₁, hr₂, ← EReal.coe_add]; exact EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
  filter_upwards [hξ.2.2 (ε / 2) (half_pos hε), hη.2.2 (ε / 2) (half_pos hε)] with ν h1 h2 γ hγ
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hd : MemLp (fun z : EucSpace d × EucSpace d ↦ z.2 - z.1) 2 γ :=
    TauCeti.memLp_sub_of_hasFiniteMoment
      (hγ.toIsCoupling.fst_eq ▸ (wMeasure_def μ ▸ μ.hasFiniteMoment))
      (hγ.toIsCoupling.snd_eq ▸ (wMeasure_def ν ▸ ν.hasFiniteMoment))
  have hlin := hγ.toIsCoupling.integral_inner_smul_add_smul hd ξ η 1 1
  simp only [one_smul, one_mul] at hlin
  have hsum := add_le_add (h1 γ hγ) (h2 γ hγ)
  refine le_trans ?_ hsum
  rw [hlin, hr₁, hr₂]
  simp only [← EReal.coe_add]
  exact EReal.coe_le_coe_iff.2 (by linarith)

/-- Superadditivity of the Fréchet subdifferential:
$\partial_F^- U(\mu) + \partial_F^- V(\mu) \subseteq \partial_F^-(U + V)(\mu)$. -/
theorem frechetSubdiff_add_subset {d : ℕ} (U V : WSpace d → EReal) (μ : WSpace d) :
    frechetSubdiff U μ + frechetSubdiff V μ ⊆ frechetSubdiff (fun ν ↦ U ν + V ν) μ := by
  rintro _ ⟨ξ, hξ, η, hη, rfl⟩
  exact add_mem_frechetSubdiff_add hξ hη

/-- Exact Fréchet subdifferential sum rule when $V$ has a Wasserstein gradient $g_V$ at $\mu$:
$\partial_F^-(U + V)(\mu) = \{\xi + g_V \mid \xi \in \partial_F^- U(\mu)\}$. -/
theorem frechetSubdiff_add_eq_of_isWassersteinGradient {d : ℕ} (U : WSpace d → EReal)
    {V : WSpace d → EReal} {μ : WSpace d} {gV : Lp (EucSpace d) 2 (wMeasure μ)}
    (hgV : IsWassersteinGradient V μ gV) :
    frechetSubdiff (fun ν ↦ U ν + V ν) μ = {ξ + gV | ξ ∈ frechetSubdiff U μ} := by
  obtain ⟨hgV_sub, hgV_sup⟩ := isWassersteinGradient_iff.1 hgV
  rw [mem_frechetSuperdiff_iff] at hgV_sup
  have hfin : ∀ᶠ ν in 𝓝 μ, V ν ≠ ⊥ ∧ V ν ≠ ⊤ := by
    filter_upwards [eventually_ne_bot_of_mem_frechetSubdiff hgV_sub,
      eventually_ne_bot_of_mem_frechetSubdiff hgV_sup] with ν hbot hnbot
    exact ⟨hbot, fun htop ↦ hnbot (by simp [htop])⟩
  have hcongr : (fun ν ↦ (U ν + V ν) + (-V ν)) =ᶠ[𝓝 μ] U := by
    filter_upwards [hfin] with ν ⟨hbot, htop⟩
    obtain ⟨v, hv⟩ : ∃ v : ℝ, V ν = v := ⟨(V ν).toReal, (EReal.coe_toReal htop hbot).symm⟩
    rw [hv, ← EReal.coe_neg]
    exact ereal_add_coe_sub_coe (U ν) v
  ext ζ
  constructor
  · intro hζ
    have hsub := add_mem_frechetSubdiff_add hζ hgV_sup
    rw [frechetSubdiff_congr_nhds hcongr] at hsub
    exact ⟨ζ - gV, by simpa only [sub_eq_add_neg] using hsub, sub_add_cancel ζ gV⟩
  · rintro ⟨ξ, hξ, rfl⟩
    exact add_mem_frechetSubdiff_add hξ hgV_sub

private lemma tendsto_toLp_of_ae_tendsto {d : ℕ} {μ : WSpace d}
    {fs : ℕ → EucSpace d → EucSpace d} {f : EucSpace d → EucSpace d}
    (hfs : ∀ n, MemLp (fs n) 2 (wMeasure μ)) (hf : MemLp f 2 (wMeasure μ))
    {bound : EucSpace d → ℝ} (hb : MemLp bound 2 (wMeasure μ))
    (hdom : ∀ n, ∀ᵐ x ∂(wMeasure μ), ‖fs n x - f x‖ ≤ bound x)
    (hlim : ∀ᵐ x ∂(wMeasure μ), Tendsto (fun n ↦ fs n x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ (hfs n).toLp (fs n)) atTop (𝓝 (hf.toLp f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have heLp := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (.of_forall fun n ↦ (hfs n).aestronglyMeasurable) hb (C := 1)
    (.of_forall fun n ↦ (hdom n).mono fun x hx ↦ by
      rw [ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (hx.trans (le_abs_self _)))
    hlim
  have hnorm : ∀ n, ‖(hfs n).toLp (fs n) - hf.toLp f‖ =
      (eLpNorm (fs n - f) 2 (wMeasure μ)).toReal := fun n ↦ by
    rw [← MemLp.toLp_sub, Lp.norm_toLp]
  simp_rw [hnorm]
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp heLp

private lemma toLp_gradient_mem_wassersteinTangentSpace_of_contDiff_lipschitz {d : ℕ}
    {G : EucSpace d → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) {K : ℝ≥0} (hGlip : LipschitzWith K G)
    (μ : WSpace d) (hm : MemLp (gradient G) 2 (wMeasure μ)) :
    hm.toLp (gradient G) ∈ wassersteinTangentSpace μ := by
  have hmem : ∀ i ≤ 1, MemLp (iteratedFDeriv ℝ i G) 2 (wMeasure μ) := by
    intro i hi
    interval_cases i
    · have hcont : Continuous (iteratedFDeriv ℝ 0 G) := hG.continuous_iteratedFDeriv (by simp)
      have hbound : MemLp (fun x : EucSpace d ↦ ‖G 0‖ + (K : ℝ) * ‖x‖) 2 (wMeasure μ) :=
        (memLp_const ‖G 0‖).add ((memLp_id_wMeasure μ).norm.const_mul (K : ℝ))
      refine hbound.mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
      rw [norm_iteratedFDeriv_zero]
      calc ‖G x‖ ≤ ‖G 0‖ + ‖G x - G 0‖ := norm_le_insert' (G x) (G 0)
        _ ≤ ‖G 0‖ + (K : ℝ) * ‖x - 0‖ := add_le_add le_rfl (hGlip.norm_sub_le x 0)
        _ = ‖G 0‖ + (K : ℝ) * ‖x‖ := by rw [sub_zero]
    · have hcont : Continuous (iteratedFDeriv ℝ 1 G) := hG.continuous_iteratedFDeriv (by simp)
      refine (memLp_const (K : ℝ)).mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
      rw [norm_iteratedFDeriv_one]
      exact norm_fderiv_le_of_lipschitz ℝ hGlip
  obtain ⟨g, hg, hmem_g, hlim⟩ :=
    TauCeti.exists_contDiff_hasCompactSupport_approximation (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      hG 1 le_top hmem
  have hlim1 := hlim 1 le_rfl
  have hmg : ∀ n, MemLp (gradient (g n)) 2 (wMeasure μ) := fun n ↦ by
    have hm1 := (hmem_g n 1 le_rfl).norm
    have hmeas : Measurable (gradient (g n)) := TauCeti.measurable_gradient (g n)
    refine hm1.mono' hmeas.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [TauCeti.norm_gradient_eq_norm_fderiv, ← norm_iteratedFDeriv_one]
  have htend :
      Tendsto (fun n ↦ (hmg n).toLp (gradient (g n))) atTop (𝓝 (hm.toLp (gradient G))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_eq : ∀ n, ‖(hmg n).toLp (gradient (g n)) - hm.toLp (gradient G)‖ =
        (eLpNorm (iteratedFDeriv ℝ 1 (g n) - iteratedFDeriv ℝ 1 G) 2 (wMeasure μ)).toReal := by
      intro n
      rw [← MemLp.toLp_sub, Lp.norm_toLp]
      congr 1
      refine eLpNorm_congr_norm_ae ((hmg n).sub hm).aestronglyMeasurable
        ((hmem_g n 1 le_rfl).sub (hmem 1 le_rfl)).aestronglyMeasurable (.of_forall fun x ↦ ?_)
      simp only [Pi.sub_apply, TauCeti.norm_gradient_sub_gradient_eq_norm_fderiv_sub]
      simp only [iteratedFDeriv_succ_eq_comp_right (n := 0), Function.comp_apply,
        iteratedFDeriv_zero_eq_comp, ← map_sub, LinearIsometryEquiv.norm_map]
    simp_rw [hnorm_eq]
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim1
  refine (isClosed_wassersteinTangentSpace μ).mem_of_tendsto htend (.of_forall fun n ↦ ?_)
  rw [wassersteinTangentSpace_def]
  exact TauCeti.toLp_gradient_mem_wassersteinTangentSpace (hg n).1 (hg n).2 (hmg n)

open scoped Convolution in
private lemma toLp_gradient_mem_wassersteinTangentSpace_of_convexOn_lipschitz {d : ℕ}
    {F : EucSpace d → ℝ} (hFconv : ConvexOn ℝ univ F) {K : ℝ≥0} (hFlip : LipschitzWith K F)
    {μ : WSpace d} (hμ : IsAbsCont μ) (hm : MemLp (gradient F) 2 (wMeasure μ)) :
    hm.toLp (gradient F) ∈ wassersteinTangentSpace μ := by
  let ρ : ℕ → ContDiffBump (0 : EucSpace d) := ContDiffBump.shrinking one_pos
  let G : ℕ → EucSpace d → ℝ := fun n ↦
    (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F
  have hG_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (G n) := fun n ↦
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left _
      (ρ n).contDiff_normed hFlip.continuous.locallyIntegrable
  have hG_lip : ∀ n, LipschitzWith K (G n) := fun n ↦ hFlip.normed_convolution (ρ n)
  have hG_conv : ∀ n, ConvexOn ℝ univ (G n) := by
    intro n
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hρ_cont : Continuous ((ρ n).normed volume) :=
      ((ρ n).contDiff_normed (n := (⊤ : ℕ∞))).continuous
    have hint : ∀ z : EucSpace d,
        Integrable (fun t ↦ (ρ n).normed volume t * F (z - t)) volume := fun z ↦
      (hρ_cont.mul (hFlip.continuous.comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        ((ρ n).hasCompactSupport_normed.mul_right)
    simp only [G, MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint x).const_mul a) ((hint y).const_mul b)]
    refine integral_mono (hint (a • x + b • y))
      (((hint x).const_mul a).add ((hint y).const_mul b)) fun t ↦ ?_
    dsimp only [Pi.add_apply]
    have hcomb : a • x + b • y - t = a • (x - t) + b • (y - t) := by
      calc a • x + b • y - t = a • x + b • y - (a + b) • t := by rw [hab, one_smul]
        _ = a • (x - t) + b • (y - t) := by module
    have hF_le := hFconv.2 trivial trivial ha hb hab (x := x - t) (y := y - t)
    calc (ρ n).normed volume t * F (a • x + b • y - t)
        = (ρ n).normed volume t * F (a • (x - t) + b • (y - t)) := by rw [hcomb]
      _ ≤ (ρ n).normed volume t * (a * F (x - t) + b * F (y - t)) :=
          mul_le_mul_of_nonneg_left hF_le ((ρ n).nonneg_normed t)
      _ = a * ((ρ n).normed volume t * F (x - t)) +
          b * ((ρ n).normed volume t * F (y - t)) := by ring
  have hG_unif : TendstoUniformly G F atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution
      (ContDiffBump.tendsto_rOut_shrinking one_pos) hFlip.uniformContinuous
  have hmg : ∀ n, MemLp (gradient (G n)) 2 (wMeasure μ) := fun n ↦ by
    refine (memLp_const (K : ℝ)).mono' (TauCeti.measurable_gradient (G n)).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [TauCeti.norm_gradient_eq_norm_fderiv]
    exact norm_fderiv_le_of_lipschitz ℝ (hG_lip n)
  have hae_diff : ∀ᵐ x ∂(wMeasure μ), DifferentiableAt ℝ F x := by
    have hvol := hFconv.ae_differentiableAt_of_mem (μ := (volume : Measure (EucSpace d)))
    exact (isAbsCont_iff.1 hμ).ae_le (hvol.mono fun x hx ↦ hx trivial)
  have hae_lim :
      ∀ᵐ x ∂(wMeasure μ), Tendsto (fun n ↦ gradient (G n) x) atTop (𝓝 (gradient F x)) := by
    filter_upwards [hae_diff] with x hx
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hfderiv : HasFDerivAt F (InnerProductSpace.toDual ℝ (EucSpace d) (gradient F x)) x :=
      hx.hasFDerivAt.congr_fderiv toDual_gradient.symm
    obtain ⟨δ, hδ, hlin⟩ := Metric.eventually_nhds_iff.1
      (Asymptotics.isLittleO_iff.1 hfderiv.isLittleO (by positivity : 0 < ε / 2))
    set r := δ / 2
    have hr : 0 < r := half_pos hδ
    have hr_lt : r < δ := half_lt_self hδ
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      (Metric.tendstoUniformly_iff.1 hG_unif (ε * r / 4) (by positivity))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    set w := gradient (G n) x - gradient F x
    by_cases hw : w = 0
    · simpa [hw] using hε
    · set u := ‖w‖⁻¹ • w
      have hu : ‖u‖ = 1 := norm_smul_inv_norm hw
      set h := r • u
      have hh_norm : ‖h‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr.le, hu, mul_one]
      have hxh : dist (x + h) x < δ := by rwa [dist_self_add_left, hh_norm]
      have hF_rem := hlin hxh
      simp only [add_sub_cancel_left, InnerProductSpace.toDual_apply_apply,
        Real.norm_eq_abs] at hF_rem
      have hGn_sub := (hG_conv n).inner_gradient_sub_le
        (((hG_smooth n).differentiable (by simp)) x) (x + h)
      rw [add_sub_cancel_left] at hGn_sub
      have hw_inner : r * ‖w‖ = ⟪w, h⟫ := by
        simp only [h, u, inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp
      have hdiff1 : |F (x + h) - G n (x + h)| < ε * r / 4 := by
        simpa [Real.dist_eq] using hN n hn (x + h)
      have hdiff2 : |F x - G n x| < ε * r / 4 := by
        simpa [Real.dist_eq] using hN n hn x
      have hstep : r * ‖w‖ < r * ε := by
        have h1 : ⟪w, h⟫ = ⟪gradient (G n) x, h⟫ - ⟪gradient F x, h⟫ := inner_sub_left _ _ _
        have h2 : F (x + h) - F x - ⟪gradient F x, h⟫ ≤ ε / 2 * r := by
          calc F (x + h) - F x - ⟪gradient F x, h⟫
              ≤ |F (x + h) - F x - ⟪gradient F x, h⟫| := le_abs_self _
            _ ≤ ε / 2 * ‖h‖ := hF_rem
            _ = ε / 2 * r := by rw [hh_norm]
        linarith [abs_lt.1 hdiff1, abs_lt.1 hdiff2]
      exact lt_of_mul_lt_mul_left hstep hr.le
  have htend_G : Tendsto (fun n ↦ (hmg n).toLp (gradient (G n))) atTop
      (𝓝 (hm.toLp (gradient F))) :=
    tendsto_toLp_of_ae_tendsto hmg hm (memLp_const (2 * (K : ℝ)))
      (fun n ↦ .of_forall fun x ↦ by
        calc ‖gradient (G n) x - gradient F x‖
            ≤ ‖gradient (G n) x‖ + ‖gradient F x‖ := norm_sub_le _ _
          _ ≤ (K : ℝ) + (K : ℝ) := by
            rw [TauCeti.norm_gradient_eq_norm_fderiv, TauCeti.norm_gradient_eq_norm_fderiv]
            exact add_le_add (norm_fderiv_le_of_lipschitz ℝ (hG_lip n))
              (norm_fderiv_le_of_lipschitz ℝ hFlip)
          _ = 2 * (K : ℝ) := by ring)
      hae_lim
  exact (isClosed_wassersteinTangentSpace μ).mem_of_tendsto htend_G (.of_forall fun n ↦
    toLp_gradient_mem_wassersteinTangentSpace_of_contDiff_lipschitz
      (hG_smooth n) (hG_lip n) μ (hmg n))

/-- For $\mu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$ and any
$\nu \in \mathcal{P}_2(\mathbb{R}^d)$, the $L^2(\mu)$ equivalence class of the Brenier map
$T_\mu^\nu$ belongs to $\mathrm{Tan}_\mu \mathcal{P}_2(\mathbb{R}^d)$. -/
theorem IsAbsCont.toLp_optimalTransportMap_mem_wassersteinTangentSpace {d : ℕ} {μ : WSpace d}
    (hμ : IsAbsCont μ) (ν : WSpace d) :
    (hμ.memLp_optimalTransportMap ν).toLp (optimalTransportMap μ ν) ∈
      wassersteinTangentSpace μ := by
  classical
  obtain ⟨u, hconv, -, hbot, hdiff, hK, -, -⟩ :=
    TauCeti.exists_isKantorovichOptimalTransportMap_gradient (ρ := (volume : Measure (EucSpace d)))
      (isAbsCont_iff.1 hμ)
      (by simpa only [← wMeasure_def] using TauCeti.transportCost_norm_sub_sq_div_two_ne_top μ ν)
  set T₀ : EucSpace d → EucSpace d := gradient fun x ↦ (u x).toReal
  have hsub_ae : ∀ᵐ x ∂(wMeasure μ),
      u x ≠ ⊤ ∧ T₀ x ∈ TauCeti.subdifferential (innerₗ (EucSpace d)) u x := by
    filter_upwards [hdiff] with x hx
    exact ⟨hx.1.self_of_nhds,
      TauCeti.gradient_toReal_mem_subdifferential hconv hbot hx.1.self_of_nhds hx.2⟩
  have hT₀_ae : T₀ =ᵐ[wMeasure μ] optimalTransportMap μ ν :=
    hμ.optimalTransportMap_ae_eq_of_ae_mem_subdifferential hK.toHasLaw
      ⟨u, hsub_ae.mono fun _ hx ↦ hx.2⟩
  obtain ⟨x₀, hx₀_top, hx₀_sub⟩ :
      ∃ x₀, u x₀ ≠ ⊤ ∧ T₀ x₀ ∈ TauCeti.subdifferential (innerₗ (EucSpace d)) u x₀ :=
    hsub_ae.exists
  let R : ℕ → ℝ := fun k ↦ ‖T₀ x₀‖ + k + 1
  have hR_pos : ∀ k, 0 < R k := fun k ↦ by positivity
  let φk : ℕ → EucSpace d → EReal := fun k y ↦
    if y ∈ Metric.closedBall (0 : EucSpace d) (R k) then
      TauCeti.fenchelConjugate (innerₗ (EucSpace d)) u y
    else ⊤
  let vk : ℕ → EucSpace d → EReal := fun k ↦
    TauCeti.fenchelConjugate (innerₗ (EucSpace d)) (φk k)
  let Fk : ℕ → EucSpace d → ℝ := fun k x ↦ (vk k x).toReal
  have hvk_bot : ∀ k x, vk k x ≠ ⊥ := by
    intro k x
    have hy₀ : T₀ x₀ ∈ Metric.closedBall (0 : EucSpace d) (R k) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hconj_eq := TauCeti.fenchelConjugate_eq_of_mem_subdifferential _ hx₀_sub
    have hφ₀ : φk k (T₀ x₀) = ((⟪x₀, T₀ x₀⟫ - (u x₀).toReal : ℝ) : EReal) := by
      simp only [φk, hy₀, ↓reduceIte, hconj_eq, EReal.coe_toReal hx₀_top (hbot x₀),
        innerₗ_apply_apply, EReal.coe_sub]
    have hle := TauCeti.sub_le_fenchelConjugate (innerₗ (EucSpace d)) (φk k) (T₀ x₀) x
    rw [hφ₀, innerₗ_apply_apply, ← EReal.coe_sub] at hle
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hle
  have hvk_step : ∀ k x x',
      vk k x ≤ vk k x' + ((R k * ‖x - x'‖ : ℝ) : EReal) := by
    intro k x x'
    refine TauCeti.fenchelConjugate_le _ fun y ↦ ?_
    by_cases hy : y ∈ Metric.closedBall (0 : EucSpace d) (R k)
    · have h1 := TauCeti.sub_le_fenchelConjugate (innerₗ (EucSpace d)) (φk k) y x'
      have hy_norm : ‖y‖ ≤ R k := by simpa [Metric.mem_closedBall] using hy
      have hcs : ⟪y, x - x'⟫ ≤ R k * ‖x - x'‖ :=
        (real_inner_le_norm y (x - x')).trans
          (mul_le_mul_of_nonneg_right hy_norm (norm_nonneg _))
      have hsplit : ((innerₗ (EucSpace d) y x : ℝ) : EReal) - φk k y ≤
          (((innerₗ (EucSpace d) y x' : ℝ) : EReal) - φk k y) +
            ((R k * ‖x - x'‖ : ℝ) : EReal) := by
        obtain ⟨c, hc⟩ | htop : (∃ c : ℝ, φk k y = c) ∨ φk k y = ⊤ := by
          by_cases ht : φk k y = ⊤
          · exact .inr ht
          · have hnb : φk k y ≠ ⊥ := by
              simp only [φk, hy, ↓reduceIte]
              exact TauCeti.fenchelConjugate_ne_bot _ hx₀_top y
            exact .inl ⟨(φk k y).toReal, (EReal.coe_toReal ht hnb).symm⟩
        · rw [hc]
          simp only [innerₗ_apply_apply, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
          have : ⟪y, x⟫ = ⟪y, x'⟫ + ⟪y, x - x'⟫ := by rw [← inner_add_right, add_sub_cancel]
          linarith
        · rw [htop, EReal.sub_top]
          exact bot_le
      exact hsplit.trans (add_le_add h1 le_rfl)
    · have hφ_top : φk k y = ⊤ := by simp only [φk, hy, ↓reduceIte]
      rw [hφ_top, EReal.sub_top]
      exact bot_le
  have hvk_top : ∀ k x, vk k x ≠ ⊤ := by
    intro k x
    have hφ_ge : TauCeti.fenchelConjugate (innerₗ (EucSpace d)) u ≤ φk k := fun y ↦ by
      simp only [φk]
      split_ifs <;> simp
    have hvk_x0 : vk k x₀ ≤ u x₀ :=
      (TauCeti.fenchelConjugate_antitone _ hφ_ge x₀).trans
        (by simpa only [flip_innerₗ] using
          TauCeti.fenchelConjugate_flip_fenchelConjugate_le (innerₗ (EucSpace d)) u x₀)
    have hx0_ne_top : vk k x₀ ≠ ⊤ := ne_top_of_le_ne_top hx₀_top hvk_x0
    exact ne_top_of_le_ne_top (EReal.add_ne_top hx0_ne_top (EReal.coe_ne_top _))
      (hvk_step k x x₀)
  have hFk_lip : ∀ k, LipschitzWith (R k).toNNReal (Fk k) := by
    intro k
    refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (hR_pos k).le, abs_sub_le_iff]
    have h1 := hvk_step k x x'
    have h2 := hvk_step k x' x
    rw [← EReal.coe_toReal (hvk_top k x) (hvk_bot k x),
      ← EReal.coe_toReal (hvk_top k x') (hvk_bot k x'),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    rw [← EReal.coe_toReal (hvk_top k x') (hvk_bot k x'),
      ← EReal.coe_toReal (hvk_top k x) (hvk_bot k x),
      ← EReal.coe_add, EReal.coe_le_coe_iff, norm_sub_rev] at h2
    exact ⟨by dsimp [Fk]; linarith, by dsimp [Fk]; linarith⟩
  have hFk_conv : ∀ k, ConvexOn ℝ univ (Fk k) := by
    intro k
    have hc := TauCeti.convexOn_toReal (TauCeti.convex_epigraph_fenchelConjugate _ (φk k))
      (hvk_bot k)
    have hdom_univ : {x : EucSpace d | vk k x ≠ ⊤} = univ := eq_univ_of_forall (hvk_top k)
    change ConvexOn ℝ {x : EucSpace d | vk k x ≠ ⊤} (Fk k) at hc
    rwa [hdom_univ] at hc
  have hmg : ∀ k, MemLp (gradient (Fk k)) 2 (wMeasure μ) := fun k ↦ by
    refine (memLp_const (R k)).mono' (TauCeti.measurable_gradient (Fk k)).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [TauCeti.norm_gradient_eq_norm_fderiv]
    simpa [Real.coe_toNNReal _ (hR_pos k).le] using norm_fderiv_le_of_lipschitz ℝ (hFk_lip k)
  have hae_grad_eq : ∀ k, ∀ᵐ x ∂(wMeasure μ),
      ‖T₀ x‖ ≤ R k → gradient (Fk k) x = optimalTransportMap μ ν x := by
    intro k
    have hvol := (hFk_conv k).ae_differentiableAt_of_mem (μ := (volume : Measure (EucSpace d)))
    have hae_d : ∀ᵐ x ∂(wMeasure μ), DifferentiableAt ℝ (Fk k) x :=
      (isAbsCont_iff.1 hμ).ae_le (hvol.mono fun x hx ↦ hx trivial)
    filter_upwards [hae_d, hsub_ae, hT₀_ae] with x hdx ⟨_, hx_sub⟩ hx_eq hnorm
    have hφ_ge : TauCeti.fenchelConjugate (innerₗ (EucSpace d)) u ≤ φk k := fun y ↦ by
      simp only [φk]
      split_ifs <;> simp
    have hy_ball : T₀ x ∈ Metric.closedBall (0 : EucSpace d) (R k) := by
      simpa [Metric.mem_closedBall] using hnorm
    have hx_vk : T₀ x ∈ TauCeti.subdifferential (innerₗ (EucSpace d)) (vk k) x := by
      have hφ_le : φk k (T₀ x) ≤ TauCeti.fenchelConjugate (innerₗ (EucSpace d)) u (T₀ x) := by
        simp only [φk, hy_ball, ↓reduceIte, le_rfl]
      simpa only [vk, flip_innerₗ] using
        TauCeti.mem_subdifferential_fenchelConjugate_flip_of_le (innerₗ (EucSpace d)) hφ_ge
          hφ_le hx_sub
    have hgrad := TauCeti.gradient_toReal_eq_of_mem_subdifferential hx_vk
      (.of_forall (hvk_top k)) hdx
    exact hgrad.trans hx_eq
  have htend_Fk : Tendsto (fun k ↦ (hmg k).toLp (gradient (Fk k))) atTop
      (𝓝 ((hμ.memLp_optimalTransportMap ν).toLp (optimalTransportMap μ ν))) := by
    refine tendsto_toLp_of_ae_tendsto hmg (hμ.memLp_optimalTransportMap ν)
      ((hμ.memLp_optimalTransportMap ν).norm.const_mul 2) ?_ ?_
    · intro k
      filter_upwards [hae_grad_eq k, hT₀_ae] with x hx_eq hx_T₀
      by_cases hle : ‖T₀ x‖ ≤ R k
      · rw [hx_eq hle, sub_self, norm_zero]
        positivity
      · push Not at hle
        have hgk : ‖gradient (Fk k) x‖ ≤ R k := by
          rw [TauCeti.norm_gradient_eq_norm_fderiv]
          simpa [Real.coe_toNNReal _ (hR_pos k).le] using
            norm_fderiv_le_of_lipschitz ℝ (hFk_lip k)
        calc ‖gradient (Fk k) x - optimalTransportMap μ ν x‖
            ≤ ‖gradient (Fk k) x‖ + ‖optimalTransportMap μ ν x‖ := norm_sub_le _ _
          _ ≤ R k + ‖optimalTransportMap μ ν x‖ := add_le_add hgk le_rfl
          _ ≤ ‖T₀ x‖ + ‖optimalTransportMap μ ν x‖ := add_le_add hle.le le_rfl
          _ = 2 * ‖optimalTransportMap μ ν x‖ := by rw [hx_T₀]; ring
    · have hae_all : ∀ᵐ x ∂(wMeasure μ),
          (∀ k, ‖T₀ x‖ ≤ R k → gradient (Fk k) x = optimalTransportMap μ ν x) :=
        ae_all_iff.2 hae_grad_eq
      filter_upwards [hae_all] with x hx_all
      obtain ⟨N, hN⟩ := exists_nat_ge ‖T₀ x‖
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ hx_all k ?_
      have hk' : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hk
      dsimp [R]
      linarith [norm_nonneg (T₀ x₀)]
  exact (isClosed_wassersteinTangentSpace μ).mem_of_tendsto htend_Fk (.of_forall fun k ↦
    toLp_gradient_mem_wassersteinTangentSpace_of_convexOn_lipschitz
      (hFk_conv k) (hFk_lip k) hμ (hmg k))

private lemma toLp_id_mem_wassersteinTangentSpace {d : ℕ} {μ : WSpace d} (hμ : IsAbsCont μ) :
    (memLp_id_wMeasure μ).toLp id ∈ wassersteinTangentSpace μ := by
  have heq : (memLp_id_wMeasure μ).toLp id =
      (hμ.memLp_optimalTransportMap μ).toLp (optimalTransportMap μ μ) :=
    MemLp.toLp_congr (memLp_id_wMeasure μ) (hμ.memLp_optimalTransportMap μ)
      hμ.optimalTransportMap_self_ae_eq_id.symm
  rw [heq]
  exact hμ.toLp_optimalTransportMap_mem_wassersteinTangentSpace μ

/-- Orthogonality of normal vector fields to optimal displacements: for
$\mu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$ and
$\zeta \in (\mathrm{Tan}_\mu \mathcal{P}_2(\mathbb{R}^d))^\perp$,
$\int \langle \zeta(x), T_\mu^\nu(x) - x \rangle\,d\mu(x) = 0$ for all
$\nu \in \mathcal{P}_2(\mathbb{R}^d)$. -/
theorem IsAbsCont.integral_inner_optimalTransportMap_sub_eq_zero_of_mem_orthogonal {d : ℕ}
    {μ : WSpace d} (hμ : IsAbsCont μ) {ζ : Lp (EucSpace d) 2 (wMeasure μ)}
    (hζ : ζ ∈ (wassersteinTangentSpace μ)ᗮ) (ν : WSpace d) :
    ∫ x, ⟪ζ x, optimalTransportMap μ ν x - x⟫ ∂(wMeasure μ) = 0 := by
  set disp := (hμ.memLp_optimalTransportMap ν).toLp (optimalTransportMap μ ν) -
    (memLp_id_wMeasure μ).toLp id
  have hdisp_tan : disp ∈ wassersteinTangentSpace μ :=
    (wassersteinTangentSpace μ).sub_mem
      (hμ.toLp_optimalTransportMap_mem_wassersteinTangentSpace ν)
      (toLp_id_mem_wassersteinTangentSpace hμ)
  have hinner0 : ⟪ζ, disp⟫ = 0 :=
    (Submodule.mem_orthogonal (wassersteinTangentSpace μ) ζ).1 hζ disp hdisp_tan |>.symm ▸
      real_inner_comm disp ζ
  rw [L2.inner_def] at hinner0
  rw [← hinner0]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub ((hμ.memLp_optimalTransportMap ν).toLp _)
      ((memLp_id_wMeasure μ).toLp id),
    (hμ.memLp_optimalTransportMap ν).coeFn_toLp, (memLp_id_wMeasure μ).coeFn_toLp]
    with x hx₁ hx₂ hx₃
  simp only [disp, Pi.sub_apply, id_eq] at hx₁ hx₂ hx₃ ⊢
  rw [hx₁, hx₂, hx₃]

private lemma isConvexAlongAbsContGeodesics_zero {d : ℕ} :
    IsConvexAlongAbsContGeodesics (fun _ : WSpace d ↦ (0 : EReal)) := by
  rw [isConvexAlongAbsContGeodesics_def]
  intro _ _ _ _ _ γ hγ
  rw [hγ.convexAlong_iff]
  intro _ _
  simp

private lemma mem_orthogonal_wassersteinTangentSpace_of_mem_frechetSubdiff_zero {d : ℕ}
    {μ : WSpace d} {ζ : Lp (EucSpace d) 2 (wMeasure μ)}
    (hζ : ζ ∈ frechetSubdiff (fun _ ↦ (0 : EReal)) μ) :
    ζ ∈ (wassersteinTangentSpace μ)ᗮ := by
  have hle_zero : ∀ ψ : EucSpace d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ x, fderiv ℝ ψ x (ζ x) ∂(wMeasure μ) ≤ 0 := by
    intro ψ hψ hc
    have hgrad_eq : gradient ψ =
        (InnerProductSpace.toDual ℝ (EucSpace d)).symm ∘ fderiv ℝ ψ := by
      ext x v
      rfl
    have hgrad_smooth : ContDiff ℝ (⊤ : ℕ∞) (gradient ψ) := by
      rw [hgrad_eq]
      exact (InnerProductSpace.toDual ℝ (EucSpace d)).symm.contDiff.comp
        (hψ.fderiv_right (by simp))
    have hgrad_cpt : HasCompactSupport (gradient ψ) := by
      rw [hgrad_eq]
      exact (hc.fderiv ℝ).comp_left (map_zero _)
    obtain ⟨L, hL⟩ := (hgrad_cpt.fderiv ℝ).exists_bound_of_continuous
      (hgrad_smooth.continuous_fderiv (by simp))
    have hL0 : 0 ≤ L := (norm_nonneg (fderiv ℝ (gradient ψ) 0)).trans (hL 0)
    have hlip : ∀ x y : EucSpace d, ‖gradient ψ x - gradient ψ y‖ ≤ L * ‖x - y‖ := fun x y ↦
      Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ hgrad_smooth.differentiable (by simp) z)
        (fun z _ ↦ hL z) convex_univ trivial trivial
    obtain ⟨M, hM⟩ := hgrad_cpt.exists_bound_of_continuous hgrad_smooth.continuous
    have hM0 : 0 ≤ M := (norm_nonneg (gradient ψ 0)).trans (hM 0)
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    rw [zero_add]
    set ε : ℝ := η / (M + 1)
    have hε : 0 < ε := by positivity
    obtain ⟨δ, hδ, hnhds⟩ := Metric.eventually_nhds_iff.1 ((mem_frechetSubdiff_iff.1 hζ).2.2 ε hε)
    set t : ℝ := min (1 / (L + 1)) (δ / (2 * (M + 1)))
    have ht : 0 < t := lt_min (by positivity) (by positivity)
    have htL : t * L ≤ 1 := by
      calc t * L ≤ (1 / (L + 1)) * L := mul_le_mul_of_nonneg_right (min_le_left _ _) hL0
        _ ≤ 1 := by
          rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
          linarith
    let T : EucSpace d → EucSpace d := fun x ↦ x + t • gradient ψ x
    let w : EucSpace d → ℝ := fun x ↦ ‖x‖ ^ 2 / 2 + t * ψ x
    have hT_meas : Measurable T :=
      measurable_id.add (hgrad_smooth.continuous.measurable.const_smul t)
    have hT_L2 : MemLp T 2 (wMeasure μ) := by
      refine (memLp_id_wMeasure μ).add ?_
      refine ((memLp_const M).mono' hgrad_smooth.continuous.aestronglyMeasurable
        (.of_forall hM)).const_smul t
    set ν := pushforwardWSpace μ T hT_meas.aemeasurable hT_L2
    have hT_sub : ∀ x : EucSpace d,
        T x ∈ TauCeti.subdifferential (innerₗ (EucSpace d)) (fun z ↦ (w z : EReal)) x := by
      intro x
      rw [TauCeti.mem_subdifferential_coe_iff]
      intro y
      rw [innerₗ_apply_apply]
      let g : ℝ → ℝ := fun s ↦ w (x + s • (y - x))
      have hg_deriv : ∀ s : ℝ, HasDerivAt g ⟪T (x + s • (y - x)), y - x⟫ s := by
        intro s
        set z := x + s • (y - x)
        have hz : HasDerivAt (fun s' : ℝ ↦ x + s' • (y - x)) (y - x) s := by
          simpa using (hasDerivAt_id s).smul_const (y - x) |>.const_add x
        have h1 : HasDerivAt (fun s' : ℝ ↦ ‖x + s' • (y - x)‖ ^ 2 / 2) ⟪z, y - x⟫ s := by
          have hi := (hz.inner ℝ hz).div_const 2
          simp only [real_inner_self_eq_norm_sq] at hi
          have heq : (⟪x + s • (y - x), y - x⟫ + ⟪y - x, x + s • (y - x)⟫) / 2 = ⟪z, y - x⟫ := by
            dsimp only [z]
            rw [real_inner_comm (y - x)]
            ring
          rwa [heq] at hi
        have h2 : HasDerivAt (fun s' : ℝ ↦ t * ψ (x + s' • (y - x)))
            (t * ⟪gradient ψ z, y - x⟫) s := by
          have hp : HasDerivAt (fun s' : ℝ ↦ ψ (x + s' • (y - x))) (fderiv ℝ ψ z (y - x)) s :=
            (hψ.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt s hz
          rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply] at hp
          exact hp.const_mul t
        convert h1.add h2 using 1
        simp [T, inner_add_left, inner_smul_left]
      have hg_diff : Differentiable ℝ g := fun s ↦ (hg_deriv s).differentiableAt
      have hg_mono : ∀ s ∈ Ioo (0 : ℝ) 1, ⟪T x, y - x⟫ ≤ deriv g s := by
        intro s hs
        rw [mem_Ioo] at hs
        rw [(hg_deriv s).deriv]
        have hmono : 0 ≤ ⟪T (x + s • (y - x)) - T x, s • (y - x)⟫ := by
          set dvec := s • (y - x)
          have hsub_eq : x + s • (y - x) - x = dvec := add_sub_cancel_left _ _
          have hT_diff : T (x + s • (y - x)) - T x =
              dvec + t • (gradient ψ (x + s • (y - x)) - gradient ψ x) := by
            simp only [T]
            rw [← hsub_eq]
            module
          rw [hT_diff, inner_add_left, real_inner_self_eq_norm_sq, inner_smul_left,
            RCLike.conj_to_real]
          have hcs : -⟪gradient ψ (x + s • (y - x)) - gradient ψ x, dvec⟫ ≤ L * ‖dvec‖ ^ 2 := by
            calc -⟪gradient ψ (x + s • (y - x)) - gradient ψ x, dvec⟫
                ≤ ‖gradient ψ (x + s • (y - x)) - gradient ψ x‖ * ‖dvec‖ :=
                  (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
              _ ≤ L * ‖x + s • (y - x) - x‖ * ‖dvec‖ :=
                  mul_le_mul_of_nonneg_right (hlip _ _) (norm_nonneg _)
              _ = L * ‖dvec‖ ^ 2 := by rw [hsub_eq]; ring
          nlinarith [mul_nonneg (sub_nonneg.2 htL) (sq_nonneg ‖dvec‖)]
        rw [inner_smul_right, inner_sub_left] at hmono
        nlinarith [hs.1]
      obtain ⟨s, hs, hslope⟩ := exists_deriv_eq_slope g zero_lt_one hg_diff.continuous.continuousOn
        (hg_diff.differentiableOn.mono Ioo_subset_Icc_self)
      have hmvt := (hg_mono s hs).trans_eq hslope
      have hg0 : g 0 = w x := by simp [g]
      have hg1 : g 1 = w y := by simp [g]
      rw [hg0, hg1, sub_zero, div_one, real_inner_comm] at hmvt
      linarith
    have hLaw : ProbabilityTheory.HasLaw T (wMeasure ν) (wMeasure μ) :=
      ⟨hT_meas.aemeasurable, (wMeasure_pushforwardWSpace μ T hT_meas.aemeasurable hT_L2).symm⟩
    set γ := TauCeti.graphPlan T (wMeasure μ)
    have : MeasurableEq (EucSpace d) := ⟨isClosed_diagonal.measurableSet⟩
    have hγ_coup : TauCeti.IsCoupling γ (wMeasure μ) (wMeasure ν) :=
      TauCeti.isCoupling_graphPlan hLaw
    have hγ_opt : TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2 ^ (2 : ℝ)) γ
        (wMeasure μ) (wMeasure ν) := by
      refine TauCeti.isOptimalCoupling_edist_rpow_two_of_norm_sub_sq_div_two
        (hγ_coup.isOptimalCoupling_of_ae_mem_subdifferential (memLp_id_wMeasure μ)
          (memLp_id_wMeasure ν) (u := fun z ↦ (w z : EReal)) ?_)
      filter_upwards [TauCeti.ae_snd_eq_graphPlan hT_meas.aemeasurable] with z hz
      rw [hz]
      exact hT_sub z.1
    have hγ_opt' : TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2 ^ (2 : ℝ)) γ
        ((μ : ProbabilityMeasure (EucSpace d)) : Measure (EucSpace d))
        ((ν : ProbabilityMeasure (EucSpace d)) : Measure (EucSpace d)) := by
      simpa only [← wMeasure_def] using hγ_opt
    have hdist_sq : dist μ ν ^ 2 ≤ (t * M) ^ 2 := by
      rw [TauCeti.WassersteinSpace.dist_sq_eq_integral hγ_opt',
        TauCeti.integral_graphPlan hT_meas.aemeasurable (by fun_prop)]
      have hbd : ∀ x : EucSpace d, ‖x - T x‖ ^ 2 ≤ (t * M) ^ 2 := fun x ↦ by
        have h1 : ‖x - T x‖ ≤ t * M := by
          dsimp only [T]
          rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.le]
          exact mul_le_mul_of_nonneg_left (hM x) ht.le
        nlinarith [norm_nonneg (x - T x)]
      calc ∫ x, ‖x - T x‖ ^ 2 ∂(wMeasure μ)
          ≤ ∫ _, (t * M) ^ 2 ∂(wMeasure μ) :=
            integral_mono (((memLp_two_iff_integrable_sq_norm (by fun_prop)).1
              ((memLp_id_wMeasure μ).sub hT_L2))) (integrable_const _) hbd
        _ = (t * M) ^ 2 := by simp
    have hdist_le : dist μ ν ≤ t * M := by
      have := Real.sqrt_le_sqrt hdist_sq
      rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at this
    have hdist_lt : dist ν μ < δ := by
      rw [dist_comm]
      have htM : t * (M + 1) ≤ δ / 2 := by
        calc t * (M + 1) ≤ (δ / (2 * (M + 1))) * (M + 1) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
          _ = δ / 2 := by field_simp
      linarith [mul_nonneg ht.le hM0]
    have hineq_ereal := hnhds hdist_lt γ hγ_opt
    rw [zero_add, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hineq_ereal
    have hm_inner : AEStronglyMeasurable (fun z : EucSpace d × EucSpace d ↦ ⟪ζ z.1, z.2 - z.1⟫)
        γ :=
      ((Lp.aestronglyMeasurable ζ).comp_measurePreserving hγ_coup.measurePreserving_fst).inner
        (by fun_prop)
    have hint_eq : ∫ z, ⟪ζ z.1, z.2 - z.1⟫ ∂γ =
        t * ∫ x, fderiv ℝ ψ x (ζ x) ∂(wMeasure μ) := by
      rw [TauCeti.integral_graphPlan hT_meas.aemeasurable hm_inner, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only [T]
      rw [add_sub_cancel_left, inner_smul_right, real_inner_comm,
        ← InnerProductSpace.toDual_apply_apply, toDual_gradient]
    rw [hint_eq] at hineq_ereal
    have hmul : t * ∫ x, fderiv ℝ ψ x (ζ x) ∂(wMeasure μ) ≤ t * η := by
      have hεM : ε * M ≤ η := by
        dsimp only [ε]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hdist_le hε.le]
    exact le_of_mul_le_mul_left hmul ht
  rw [wassersteinTangentSpace_def, TauCeti.mem_orthogonal_wassersteinTangentSpace_iff]
  intro ψ hψ hc
  apply le_antisymm (hle_zero ψ hψ hc)
  have hneg := hle_zero (-ψ) hψ.neg hc.neg
  have heq : (fun x ↦ fderiv ℝ (-ψ) x (ζ x)) = fun x ↦ -fderiv ℝ ψ x (ζ x) := by
    ext x
    rw [fderiv_neg, neg_apply]
  rw [heq, integral_neg] at hneg
  linarith

private lemma sub_mem_frechetSubdiff_zero_of_mem_of_mem_superdiff {d : ℕ}
    {V : WSpace d → EReal} {μ : WSpace d} {ξ gV : Lp (EucSpace d) 2 (wMeasure μ)}
    (hξ : ξ ∈ frechetSubdiff V μ) (hgV : gV ∈ frechetSuperdiff V μ) :
    ξ - gV ∈ frechetSubdiff (fun _ ↦ (0 : EReal)) μ := by
  rw [mem_frechetSuperdiff_iff] at hgV
  have hfin : ∀ᶠ ν in 𝓝 μ, V ν ≠ ⊥ ∧ V ν ≠ ⊤ := by
    filter_upwards [eventually_ne_bot_of_mem_frechetSubdiff hξ,
      eventually_ne_bot_of_mem_frechetSubdiff hgV] with ν hbot hnbot
    exact ⟨hbot, fun htop ↦ hnbot (by simp [htop])⟩
  have hzero_nhds : (fun ν ↦ V ν + (-V ν)) =ᶠ[𝓝 μ] fun _ ↦ (0 : EReal) := by
    filter_upwards [hfin] with ν ⟨hbot, htop⟩
    obtain ⟨v, hv⟩ : ∃ v : ℝ, V ν = v := ⟨(V ν).toReal, (EReal.coe_toReal htop hbot).symm⟩
    rw [hv, ← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
  rw [sub_eq_add_neg, ← frechetSubdiff_congr_nhds hzero_nhds]
  exact add_mem_frechetSubdiff_add hξ hgV

/-- Uniqueness of the parallel component of a Wasserstein gradient in
$\mathrm{Tan}_\mu \mathcal{P}_2(\mathbb{R}^d)$: any two Wasserstein gradients of $\varphi$ at
$\mu \in \mathcal{P}_2(\mathbb{R}^d)$ have identical orthogonal projection onto
$\mathrm{Tan}_\mu \mathcal{P}_2(\mathbb{R}^d)$. -/
theorem starProjection_eq_of_isWassersteinGradient {d : ℕ} {φ : WSpace d → EReal} {μ : WSpace d}
    {g₁ g₂ : Lp (EucSpace d) 2 (wMeasure μ)} (hg₁ : IsWassersteinGradient φ μ g₁)
    (hg₂ : IsWassersteinGradient φ μ g₂) :
    (wassersteinTangentSpace μ).starProjection g₁ =
      (wassersteinTangentSpace μ).starProjection g₂ := by
  have horth : g₁ - g₂ ∈ (wassersteinTangentSpace μ)ᗮ :=
    mem_orthogonal_wassersteinTangentSpace_of_mem_frechetSubdiff_zero
      (sub_mem_frechetSubdiff_zero_of_mem_of_mem_superdiff
        (isWassersteinGradient_iff.1 hg₁).1 (isWassersteinGradient_iff.1 hg₂).2)
  have h0 : (wassersteinTangentSpace μ).starProjection (g₁ - g₂) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff (K := wassersteinTangentSpace μ)).2 horth
  rwa [map_sub, sub_eq_zero] at h0

/-- Uniqueness of the tangent Wasserstein gradient: at most one element of
$\mathrm{Tan}_\mu \mathcal{P}_2(\mathbb{R}^d)$ can be a Wasserstein gradient of $\varphi$ at
$\mu \in \mathcal{P}_2(\mathbb{R}^d)$. -/
theorem eq_of_isWassersteinGradient_mem_wassersteinTangentSpace {d : ℕ} {φ : WSpace d → EReal}
    {μ : WSpace d} {g₁ g₂ : Lp (EucSpace d) 2 (wMeasure μ)}
    (hg₁ : IsWassersteinGradient φ μ g₁) (hg₂ : IsWassersteinGradient φ μ g₂)
    (ht₁ : g₁ ∈ wassersteinTangentSpace μ) (ht₂ : g₂ ∈ wassersteinTangentSpace μ) :
    g₁ = g₂ := by
  have hproj := starProjection_eq_of_isWassersteinGradient hg₁ hg₂
  rwa [(Submodule.starProjection_eq_self_iff (K := wassersteinTangentSpace μ)).2 ht₁,
    (Submodule.starProjection_eq_self_iff (K := wassersteinTangentSpace μ)).2 ht₂] at hproj

/-- At $\mu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$, membership in
$\partial_F^- \varphi(\mu)$ depends only on the orthogonal projection onto
$\mathrm{Tan}_\mu \mathcal{P}_2(\mathbb{R}^d)$. -/
theorem IsAbsCont.mem_frechetSubdiff_starProjection_iff {d : ℕ} {φ : WSpace d → EReal}
    {μ : WSpace d} (hμ : IsAbsCont μ) (ξ : Lp (EucSpace d) 2 (wMeasure μ)) :
    (wassersteinTangentSpace μ).starProjection ξ ∈ frechetSubdiff φ μ ↔
      ξ ∈ frechetSubdiff φ μ := by
  set ξ_tan : Lp (EucSpace d) 2 (wMeasure μ) := (wassersteinTangentSpace μ).starProjection ξ
  have horth : ξ - ξ_tan ∈ (wassersteinTangentSpace μ)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal ξ
  have hint : ∀ ν : WSpace d,
      ∫ x, ⟪ξ_tan x, optimalTransportMap μ ν x - x⟫ ∂(wMeasure μ) =
        ∫ x, ⟪ξ x, optimalTransportMap μ ν x - x⟫ ∂(wMeasure μ) := by
    intro ν
    set disp := (hμ.memLp_optimalTransportMap ν).toLp (optimalTransportMap μ ν) -
      (memLp_id_wMeasure μ).toLp id
    have hdisp_tan : disp ∈ wassersteinTangentSpace μ :=
      (wassersteinTangentSpace μ).sub_mem
        (hμ.toLp_optimalTransportMap_mem_wassersteinTangentSpace ν)
        (toLp_id_mem_wassersteinTangentSpace hμ)
    have h0 : ⟪ξ - ξ_tan, disp⟫ = 0 :=
      (Submodule.mem_orthogonal (wassersteinTangentSpace μ) (ξ - ξ_tan)).1 horth disp hdisp_tan
        |>.symm ▸ real_inner_comm disp (ξ - ξ_tan)
    rw [inner_sub_left, sub_eq_zero] at h0
    have hl2 : ∀ u : Lp (EucSpace d) 2 (wMeasure μ),
        ⟪u, disp⟫ = ∫ x, ⟪u x, optimalTransportMap μ ν x - x⟫ ∂(wMeasure μ) := fun u ↦ by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((hμ.memLp_optimalTransportMap ν).toLp _)
          ((memLp_id_wMeasure μ).toLp id),
        (hμ.memLp_optimalTransportMap ν).coeFn_toLp, (memLp_id_wMeasure μ).coeFn_toLp]
        with x hx₁ hx₂ hx₃
      simp only [disp, Pi.sub_apply, id_eq] at hx₁ hx₂ hx₃ ⊢
      rw [hx₁, hx₂, hx₃]
    rw [← hl2 ξ_tan, ← hl2 ξ, h0]
  simp only [hμ.mem_frechetSubdiff_iff, hint]

/-- At $\mu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$, projecting any Wasserstein gradient
$g$ onto $\mathrm{Tan}_\mu \mathcal{P}_2(\mathbb{R}^d)$ yields a valid Wasserstein gradient in
$\mathrm{Tan}_\mu \mathcal{P}_2(\mathbb{R}^d)$. -/
theorem IsAbsCont.isWassersteinGradient_starProjection {d : ℕ} {φ : WSpace d → EReal}
    {μ : WSpace d} (hμ : IsAbsCont μ) {g : Lp (EucSpace d) 2 (wMeasure μ)}
    (hg : IsWassersteinGradient φ μ g) :
    IsWassersteinGradient φ μ ((wassersteinTangentSpace μ).starProjection g) := by
  obtain ⟨hsub, hsup⟩ := isWassersteinGradient_iff.1 hg
  rw [isWassersteinGradient_iff, Set.mem_inter_iff, mem_frechetSuperdiff_iff]
  rw [mem_frechetSuperdiff_iff] at hsup
  refine ⟨(hμ.mem_frechetSubdiff_starProjection_iff g).2 hsub, ?_⟩
  rw [← map_neg]
  exact (hμ.mem_frechetSubdiff_starProjection_iff (-g)).2 hsup

/-- At a local minimizer $\mu^* \in \mathrm{dom}(\varphi)$ of a functional bounded below away from
$-\infty$, the canonical parallel Wasserstein gradient in
$\mathrm{Tan}_{\mu^*} \mathcal{P}_2(\mathbb{R}^d)$ vanishes. -/
theorem starProjection_eq_zero_of_isLocalMinimizer_of_isWassersteinGradient {d : ℕ}
    {φ : WSpace d → EReal} {μ_star : WSpace d} {g : Lp (EucSpace d) 2 (wMeasure μ_star)}
    (hbot : ∀ μ, φ μ ≠ ⊥) (hdom : μ_star ∈ effDom φ) (hloc : IsLocalMinimizer φ μ_star)
    (hg : IsWassersteinGradient φ μ_star g) :
    (wassersteinTangentSpace μ_star).starProjection g = 0 := by
  have hprop : IsProperFunctional φ := isProperFunctional_iff.2 ⟨hbot, ⟨μ_star, hdom⟩⟩
  have hstat := isFrechetStationaryPoint_iff.1
    (isFrechetStationaryPoint_of_isLocalMinimizer hprop hdom hloc)
  have h0 := sub_mem_frechetSubdiff_zero_of_mem_of_mem_superdiff hstat
    (isWassersteinGradient_iff.1 hg).2
  rw [zero_sub] at h0
  have horth : g ∈ (wassersteinTangentSpace μ_star)ᗮ := by
    simpa using (wassersteinTangentSpace μ_star)ᗮ.neg_mem
      (mem_orthogonal_wassersteinTangentSpace_of_mem_frechetSubdiff_zero h0)
  exact (Submodule.starProjection_apply_eq_zero_iff (K := wassersteinTangentSpace μ_star)).2 horth

/-- At a local minimizer $\mu^* \in \mathrm{dom}(\varphi)$ of a functional never taking $-\infty$,
any tangent Wasserstein gradient $g \in \mathrm{Tan}_{\mu^*} \mathcal{P}_2(\mathbb{R}^d)$ vanishes
$\mu^*$-almost everywhere. -/
theorem ae_eq_zero_of_isLocalMinimizer_of_isWassersteinGradient {d : ℕ}
    {φ : WSpace d → EReal} {μ_star : WSpace d} {g : Lp (EucSpace d) 2 (wMeasure μ_star)}
    (hbot : ∀ μ, φ μ ≠ ⊥) (hdom : μ_star ∈ effDom φ) (hloc : IsLocalMinimizer φ μ_star)
    (hg : IsWassersteinGradient φ μ_star g) (htan : g ∈ wassersteinTangentSpace μ_star) :
    ∀ᵐ x ∂(wMeasure μ_star), g x = 0 := by
  have hproj :=
    starProjection_eq_zero_of_isLocalMinimizer_of_isWassersteinGradient hbot hdom hloc hg
  have hg0 : g = 0 := by
    have hself :=
      (Submodule.starProjection_eq_self_iff (K := wassersteinTangentSpace μ_star)).2 htan
    rw [← hself, hproj]
  rw [hg0]
  filter_upwards [Lp.coeFn_zero (EucSpace d) 2 (wMeasure μ_star)] with x hx
  exact hx

private lemma neg_mem_frechetSubdiff_zero_of_mem {d : ℕ} {μ : WSpace d} (hμ : IsAbsCont μ)
    {ζ : Lp (EucSpace d) 2 (wMeasure μ)} (hζ : ζ ∈ frechetSubdiff (fun _ ↦ (0 : EReal)) μ) :
    -ζ ∈ frechetSubdiff (fun _ ↦ (0 : EReal)) μ := by
  have horth : -ζ ∈ (wassersteinTangentSpace μ)ᗮ :=
    (wassersteinTangentSpace μ)ᗮ.neg_mem
      (mem_orthogonal_wassersteinTangentSpace_of_mem_frechetSubdiff_zero hζ)
  refine (mem_frechetSubdiff_iff_forall_optimalTransportMap
    (fun _ ↦ EReal.coe_ne_bot (0 : ℝ)) isConvexAlongAbsContGeodesics_zero
    (mem_effDom_iff.2 (EReal.coe_lt_top 0)) hμ).2 fun ν _ ↦ ?_
  rw [hμ.integral_inner_optimalTransportMap_sub_eq_zero_of_mem_orthogonal horth ν]
  simp

private lemma isFrechetStationaryPoint_sub_of_inter_nonempty {d : ℕ} {U V : WSpace d → EReal}
    {μ_star : WSpace d} (hμ : IsAbsCont μ_star) {gV : Lp (EucSpace d) 2 (wMeasure μ_star)}
    (hinter : (frechetSubdiff U μ_star ∩ frechetSubdiff V μ_star).Nonempty)
    (hgV : IsWassersteinGradient V μ_star gV) :
    IsFrechetStationaryPoint (fun ν ↦ U ν - V ν) μ_star := by
  obtain ⟨ξ, hξU, hξV⟩ := hinter
  obtain ⟨-, hgV_sup⟩ := isWassersteinGradient_iff.1 hgV
  have hdiff_zero : ξ - gV ∈ frechetSubdiff (fun _ ↦ (0 : EReal)) μ_star :=
    sub_mem_frechetSubdiff_zero_of_mem_of_mem_superdiff hξV hgV_sup
  have hneg_zero : -(ξ - gV) ∈ frechetSubdiff (fun _ ↦ (0 : EReal)) μ_star :=
    neg_mem_frechetSubdiff_zero_of_mem hμ hdiff_zero
  rw [mem_frechetSuperdiff_iff] at hgV_sup
  have hUV : ξ - gV ∈ frechetSubdiff (fun ν ↦ U ν - V ν) μ_star := by
    simpa only [sub_eq_add_neg] using add_mem_frechetSubdiff_add hξU hgV_sup
  have hsum := add_mem_frechetSubdiff_add hUV hneg_zero
  simp only [add_neg_cancel, add_zero] at hsum
  exact isFrechetStationaryPoint_iff.2 hsum

/-- Necessary DC criticality condition for local optimality (`lem:critlocal`): under
`MainProblemAssumptions`, every local minimizer $\mu^* \in \mathrm{dom}(\mathcal{F})$ of
$\mathcal{F} = \mathcal{E}_{G - H} + \mathscr{H}$ is a critical point of $\mathcal{F}$, i.e.,
$\partial_F^-(\mathscr{H} + \mathcal{E}_G)(\mu^*) \cap \partial_F^- \mathcal{E}_H(\mu^*)
\ne \emptyset$. -/
theorem isCriticalPoint_of_isLocalMinimizer {d : ℕ} {G H : EucSpace d → ℝ}
    {ℋ : WSpace d → EReal} {η₀ : ℝ} (h : MainProblemAssumptions G H ℋ η₀)
    {μ_star : WSpace d} (hdom : μ_star ∈ effDom (dcObjective G H ℋ))
    (hloc : IsLocalMinimizer (dcObjective G H ℋ) μ_star) :
    IsCriticalPoint G H ℋ μ_star := by
  obtain ⟨r, hr, hmin⟩ := isLocalMinimizer_iff.1 hloc
  obtain ⟨ξ, hξ⟩ := exists_isMeasurableSelector_of_convex h.convex_H
  have hμ : IsAbsCont μ_star := h.isAbsCont_of_mem_effDom_dcObjective hdom
  set hL2 := memLp_two_of_isMeasurableSelector h.quadGrowth_H hξ μ_star
  set ζ : Lp (EucSpace d) 2 (wMeasure μ_star) := hL2.toLp ξ
  have hζ_H : ζ ∈ frechetSubdiff (potentialFunctional H) μ_star :=
    mem_frechetSubdiff_potentialFunctional_of_isMeasurableSelector h.quadGrowth_H hξ μ_star
  have hH_bot : ∀ ν, potentialFunctional H ν ≠ ⊥ := fun ν ↦ by
    rw [h.potentialFunctional_H_eq ν]; exact EReal.coe_ne_bot _
  have hH_dom : ∀ ν, ν ∈ effDom (potentialFunctional H) := fun ν ↦ by
    rw [mem_effDom_iff, h.potentialFunctional_H_eq ν]; exact EReal.coe_lt_top _
  have hH_ineq := (mem_frechetSubdiff_iff_forall_optimalTransportMap hH_bot
    (geoConvex_potentialFunctional h.convex_H h.quadGrowth_H).isConvexAlongAbsContGeodesics
    (hH_dom μ_star) hμ).1 hζ_H
  have hℋ_dom : μ_star ∈ effDom ℋ := h.effDom_dcObjective_eq ▸ hdom
  have hℋ_bot : ∀ ν, ℋ ν ≠ ⊥ := (isProperFunctional_iff.1 h.proper_reg).1
  obtain ⟨c_star, hc_star⟩ : ∃ c_star : ℝ, ℋ μ_star = c_star :=
    ⟨(ℋ μ_star).toReal,
      (EReal.coe_toReal (lt_top_iff_ne_top.1 (mem_effDom_iff.1 hℋ_dom)) (hℋ_bot μ_star)).symm⟩
  have hζ_HG : ζ ∈ frechetSubdiff (fun ν ↦ ℋ ν + potentialFunctional G ν) μ_star := by
    rw [hμ.mem_frechetSubdiff_iff]
    refine ⟨?_, ?_, fun ε hε ↦ ?_⟩
    · rw [hc_star, h.potentialFunctional_G_eq μ_star, ← EReal.coe_add]
      exact EReal.coe_ne_bot _
    · rw [hc_star, h.potentialFunctional_G_eq μ_star, ← EReal.coe_add]
      exact EReal.coe_ne_top _
    · filter_upwards [Metric.ball_mem_nhds μ_star hr] with ν hν
      rw [Metric.mem_ball] at hν
      have hF_le : dcObjective G H ℋ μ_star ≤ dcObjective G H ℋ ν := hmin ν hν
      have hH_le := hH_ineq ν (hH_dom ν)
      rw [h.potentialFunctional_H_eq μ_star, h.potentialFunctional_H_eq ν,
        ← EReal.coe_add, EReal.coe_le_coe_iff] at hH_le
      induction hℋν : ℋ ν using EReal.rec with
      | bot => exact absurd hℋν (hℋ_bot ν)
      | top =>
        rw [h.potentialFunctional_G_eq ν, EReal.top_add_coe]
        exact le_top
      | coe c_ν =>
        rw [h.dcObjective_eq μ_star, h.dcObjective_eq ν, hc_star, hℋν,
          ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hF_le
        rw [hc_star, h.potentialFunctional_G_eq μ_star, h.potentialFunctional_G_eq ν,
          ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith [mul_nonneg hε.le (dist_nonneg (x := μ_star) (y := ν))]
  exact isCriticalPoint_iff.2 ⟨hdom, ⟨ζ, hζ_HG, hζ_H⟩⟩

/-- Under `MainProblemAssumptions`, if $\mathcal{E}_H$ admits a Wasserstein gradient $g_H$ at a
critical point $\mu^*$ of $\mathcal{F} = \mathcal{E}_{G - H} + \mathscr{H}$, then $\mu^*$ is a
Fréchet stationary point of $\mathcal{F}$. -/
theorem isFrechetStationaryPoint_of_isCriticalPoint_of_isWassersteinGradient {d : ℕ}
    {G H : EucSpace d → ℝ} {ℋ : WSpace d → EReal} {η₀ : ℝ}
    (h : MainProblemAssumptions G H ℋ η₀) {μ_star : WSpace d}
    {gH : Lp (EucSpace d) 2 (wMeasure μ_star)} (hcrit : IsCriticalPoint G H ℋ μ_star)
    (hgH : IsWassersteinGradient (potentialFunctional H) μ_star gH) :
    IsFrechetStationaryPoint (dcObjective G H ℋ) μ_star := by
  obtain ⟨hdom, hinter⟩ := isCriticalPoint_iff.1 hcrit
  have hμ : IsAbsCont μ_star := h.isAbsCont_of_mem_effDom_dcObjective hdom
  have hstat := isFrechetStationaryPoint_sub_of_inter_nonempty hμ hinter hgH
  have hobj_eq : dcObjective G H ℋ =
      fun ν ↦ (ℋ ν + potentialFunctional G ν) - potentialFunctional H ν := by
    ext ν
    rw [h.dcObjective_eq ν, h.potentialFunctional_G_eq ν, h.potentialFunctional_H_eq ν]
    have hnb : ℋ ν ≠ ⊥ := (isProperFunctional_iff.1 h.proper_reg).1 ν
    induction hℋ : ℋ ν using EReal.rec with
    | bot => exact absurd hℋ hnb
    | top => simp [sub_eq_add_neg, ← EReal.coe_neg]
    | coe r =>
      simp only [sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_add]
      congr 1
      ring
  rwa [← hobj_eq] at hstat

/-- Under `MainProblemAssumptions`, if $\mathcal{E}_H$ is Wasserstein differentiable at a critical
point $\mu^*$ of $\mathcal{F}$, then $\mu^*$ is a Fréchet stationary point of $\mathcal{F}$. -/
theorem isFrechetStationaryPoint_of_isCriticalPoint_of_isWassersteinDifferentiableAt {d : ℕ}
    {G H : EucSpace d → ℝ} {ℋ : WSpace d → EReal} {η₀ : ℝ}
    (h : MainProblemAssumptions G H ℋ η₀) {μ_star : WSpace d}
    (hcrit : IsCriticalPoint G H ℋ μ_star)
    (hdiff : IsWassersteinDifferentiableAt (potentialFunctional H) μ_star) :
    IsFrechetStationaryPoint (dcObjective G H ℋ) μ_star := by
  obtain ⟨gH, hgH⟩ := isWassersteinDifferentiableAt_iff.1 hdiff
  exact isFrechetStationaryPoint_of_isCriticalPoint_of_isWassersteinGradient h hcrit
    (isWassersteinGradient_iff.2 hgH)

end Papers.arxiv_2406_00502
