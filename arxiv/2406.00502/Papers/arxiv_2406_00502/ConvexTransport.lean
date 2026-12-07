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

public import Papers.arxiv_2406_00502.Defs
import PaperLib.MeasureTheory.Constructions.FedererMorse
import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality
import Mathlib.Topology.Compactification.OnePoint.Sphere
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.SubgradientImage
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.PotentialEnergy

/-!
# Convex Transport Calculus, Potential Energy Properties, and Borel Subgradient Selectors

This module establishes the optimal-transport, potential-functional, Lebesgue absolute-continuity,
and Borel measurable subgradient selection results underlying the semi Forward-Backward Euler
scheme for difference-of-convex optimization in $\mathcal{P}_2(\mathbb{R}^d)$:

1. **Pushforward transfer identities**: preservation of Borel probability laws, extended-real
   potential energy, and Bochner integrability and integrals under measurable pushforwards
   $T_\# \mu$, with automatic integrability for bounded measurable test functions.
2. **Brenier inversion identity**: almost-everywhere mutual inversion
   $T_\nu^\mu \circ T_\mu^\nu = I$ ($\mu$-a.e.) and $T_\mu^\nu \circ T_\nu^\mu = I$ ($\nu$-a.e.)
   for $\mu, \nu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$.
3. **Subgradient quadratic growth and potential energy calculus**: quadratic growth of $\|\xi\|^2$
   and $\xi \in L^2(\mu)$ for subgradient selectors $\xi(x) \in \partial H(x)$, membership in
   $\partial_S \mathcal{E}_H(\mu)$ and $\partial_F^- \mathcal{E}_H(\mu)$, generalized geodesic and
   geodesic convexity of $\mathcal{E}_V$, Wasserstein continuity of $\mathcal{E}_f$ under quadratic
   growth, and Wasserstein differentiability with gradient $\nabla H$ under uniformly bounded
   Hessian.
4. **Absolute continuity under strongly convex transport and forward Euler steps**: preservation of
   Lebesgue absolute continuity along $\mu$-a.e. subgradient maps and gradients of strongly convex
   potentials, implying `IsAbsCont (forwardStep S η μ)` and
   $T_\mu^{(I + \eta S)_\# \mu} = I + \eta S$ $\mu$-almost everywhere.
5. **Existence of Borel measurable subgradient selectors**: Alexandroff one-point compactification
   of $\nabla (H + \frac{1}{2}\|\cdot\|^2)^*$ combined with the Federer–Morse Borel section theorem
   yields a Borel measurable selector $S(x) \in \partial H(x)$ for every convex
   $H : \mathbb{R}^d \to \mathbb{R}$.

## Main declarations

* `Papers.«arxiv-2406.00502».transfer_lemma`, `Papers.«arxiv-2406.00502».transfer_lemma_lintegral`,
  `Papers.«arxiv-2406.00502».transfer_lemma_bounded`
* `Papers.«arxiv-2406.00502».optimalTransportMap_comp_self_ae`
* `Papers.«arxiv-2406.00502».norm_sq_subgradSelector_quadraticGrowth`,
  `Papers.«arxiv-2406.00502».memLp_two_of_isMeasurableSelector`,
  `Papers.«arxiv-2406.00502».lintegral_norm_sq_lt_top_of_isMeasurableSelector`
* `Papers.«arxiv-2406.00502».mem_strongFrechetSubdiff_potentialFunctional_of_isMeasurableSelector`,
  `Papers.«arxiv-2406.00502».mem_frechetSubdiff_potentialFunctional_of_isMeasurableSelector`,
  `Papers.«arxiv-2406.00502».genGeoConvex_potentialFunctional`,
  `Papers.«arxiv-2406.00502».geoConvex_potentialFunctional`,
  `Papers.«arxiv-2406.00502».continuous_potentialFunctional_of_hasQuadraticGrowth`,
  `isWassersteinGradient_potentialFunctional_of_hasUniformlyBoundedHessian`
* `Papers.«arxiv-2406.00502».absCont_map_ae_subgrad_of_strongConvex`,
  `Papers.«arxiv-2406.00502».absCont_map_subgradSelector_of_strongConvex`,
  `Papers.«arxiv-2406.00502».absCont_map_gradient_of_strongConvex`,
  `Papers.«arxiv-2406.00502».isAbsCont_forwardStep`,
  `Papers.«arxiv-2406.00502».optimalTransportMap_forwardStep_ae_eq`
* `Papers.«arxiv-2406.00502».exists_isMeasurableSelector_of_convex`

## Source correspondence

* `arXiv:2406.00502v3` (`plain.tex`): `\label{subsect:probsetting}` (line 303),
  `plain.tex` line 345, `\label{lem:transfer}`, `\label{lem:optindentity}`,
  `\label{gradquadraticgr}`, `\label{eq:Squadratic}`, `\label{lem:abscont}`,
  `\label{app:existenceborel}`, `\label{eq:Tmunnu}`, `plain.tex` line 1130,
  `\label{subsect:prooffretnonasym}` (line 1323).
-/

public section

namespace Papers.arxiv_2406_00502

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction Gradient RealInnerProductSpace

/-! ### Section 1: Pushforward transfer lemma -/

/-- Positive- and negative-part Lebesgue integral and extended-real potential energy transfer
identities for $T_\# \mu$ along a Borel measurable map $T : \mathbb{R}^m \to \mathbb{R}^n$: the
extended-real Lebesgue integral of $f$ under $T_\# \mu$ exists in $[-\infty, +\infty]$ if and only
if that of $f \circ T$ under $\mu$ exists, and their extended-real values coincide. -/
theorem transfer_lemma_lintegral {m n : ℕ} {T : EucSpace m → EucSpace n} (hT : Measurable T)
    (μ : ProbabilityMeasure (EucSpace m)) {f : EucSpace n → ℝ} (hf : Measurable f) :
    ∫⁻ y, ENNReal.ofReal (f y) ∂((μ : Measure (EucSpace m)).map T) =
        ∫⁻ x, ENNReal.ofReal (f (T x)) ∂(μ : Measure (EucSpace m)) ∧
      ∫⁻ y, ENNReal.ofReal (-f y) ∂((μ : Measure (EucSpace m)).map T) =
        ∫⁻ x, ENNReal.ofReal (-f (T x)) ∂(μ : Measure (EucSpace m)) ∧
      TauCeti.potentialEnergy f ((μ : Measure (EucSpace m)).map T) =
        TauCeti.potentialEnergy (f ∘ T) (μ : Measure (EucSpace m)) :=
  ⟨lintegral_map (ENNReal.measurable_ofReal.comp hf) hT,
    lintegral_map (ENNReal.measurable_ofReal.comp hf.neg) hT,
    TauCeti.potentialEnergy_map hf hT.aemeasurable⟩

/-- Pushforward transfer lemma for Borel probability measures on Euclidean spaces: if
$T : \mathbb{R}^m \to \mathbb{R}^n$ is Borel measurable and $\mu \in \mathcal{P}(\mathbb{R}^m)$,
then $T_\# \mu \in \mathcal{P}(\mathbb{R}^n)$ (`ProbabilityMeasure.map`), and for every Borel
measurable $f : \mathbb{R}^n \to \mathbb{R}$, $f$ is $T_\# \mu$-integrable if and only if
$f \circ T$ is $\mu$-integrable, with $\int f\,d(T_\# \mu) = \int (f \circ T)\,d\mu$. -/
theorem transfer_lemma {m n : ℕ} {T : EucSpace m → EucSpace n} (hT : Measurable T)
    (μ : ProbabilityMeasure (EucSpace m)) {f : EucSpace n → ℝ} (hf : Measurable f) :
    IsProbabilityMeasure ((μ : Measure (EucSpace m)).map T) ∧
      ((μ.map T : ProbabilityMeasure (EucSpace n)) : Measure (EucSpace n)) =
        (μ : Measure (EucSpace m)).map T ∧
      (Integrable f ((μ : Measure (EucSpace m)).map T) ↔
        Integrable (f ∘ T) (μ : Measure (EucSpace m))) ∧
      ∫ y, f y ∂((μ : Measure (EucSpace m)).map T) =
        ∫ x, f (T x) ∂(μ : Measure (EucSpace m)) :=
  ⟨inferInstance, ProbabilityMeasure.toMeasure_map μ,
    integrable_map_measure hf.aestronglyMeasurable hT.aemeasurable,
    integral_map hT.aemeasurable hf.aestronglyMeasurable⟩

/-- Bounded measurable specialization of `transfer_lemma`: if $T$ and $f$ are Borel measurable and
$|f(y)| \le M$ for all $y \in \mathbb{R}^n$, then both $f$ and $f \circ T$ are integrable and
$\int f(y)\,d(T_\# \mu)(y) = \int f(T(x))\,d\mu(x)$. -/
theorem transfer_lemma_bounded {m n : ℕ} {T : EucSpace m → EucSpace n} (hT : Measurable T)
    (μ : ProbabilityMeasure (EucSpace m)) {f : EucSpace n → ℝ} (hf : Measurable f)
    (hbdd : ∃ M : ℝ, ∀ y : EucSpace n, |f y| ≤ M) :
    Integrable f ((μ : Measure (EucSpace m)).map T) ∧
      Integrable (f ∘ T) (μ : Measure (EucSpace m)) ∧
      ∫ y, f y ∂((μ : Measure (EucSpace m)).map T) =
        ∫ x, f (T x) ∂(μ : Measure (EucSpace m)) := by
  obtain ⟨M, hM⟩ := hbdd
  have hf_int : Integrable f ((μ : Measure (EucSpace m)).map T) :=
    Integrable.of_bound hf.aestronglyMeasurable M
      (.of_forall fun y ↦ (Real.norm_eq_abs (f y)).trans_le (hM y))
  obtain ⟨-, -, hiff, hint_eq⟩ := transfer_lemma hT μ hf
  exact ⟨hf_int, hiff.1 hf_int, hint_eq⟩

/-! ### Section 2: Mutual almost-everywhere inversion of Brenier transport maps -/

/-- For $\mu, \nu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$, the Brenier optimal transport
maps satisfy $T_\nu^\mu \circ T_\mu^\nu = I$ $\mu$-a.e. and $T_\mu^\nu \circ T_\nu^\mu = I$
$\nu$-a.e. -/
theorem optimalTransportMap_comp_self_ae {d : ℕ} {μ ν : WSpace d}
    (hμ : IsAbsCont μ) (hν : IsAbsCont ν) :
    (optimalTransportMap ν μ ∘ optimalTransportMap μ ν) =ᵐ[wMeasure μ] id ∧
      (optimalTransportMap μ ν ∘ optimalTransportMap ν μ) =ᵐ[wMeasure ν] id :=
  ⟨hν.optimalTransportMap_comp_ae_eq_id hμ, hμ.optimalTransportMap_comp_ae_eq_id hν⟩

/-! ### Section 3: Subgradient quadratic growth and potential energy calculus -/

/-- Any function $H : \mathbb{R}^d \to \mathbb{R}$ admitting a global subgradient selector
$\xi(x) \in \partial H(x)$ is convex on $\mathbb{R}^d$. -/
theorem IsSubgradSelector.convexOn {d : ℕ} {H : EucSpace d → ℝ} {ξ : EucSpace d → EucSpace d}
    (hξ : IsSubgradSelector H ξ) :
    ConvexOn ℝ Set.univ H := by
  have hξ' := isSubgradSelector_iff.1 hξ
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set z : EucSpace d := a • x + b • y
  have hcomb : a • (x - z) + b • (y - z) = 0 := by
    calc a • (x - z) + b • (y - z) = z - (a + b) • z := by dsimp only [z]; module
      _ = 0 := by rw [hab, one_smul, sub_self]
  have hinner : a * ⟪ξ z, x - z⟫ + b * ⟪ξ z, y - z⟫ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
      inner_zero_right]
  linarith [mul_le_mul_of_nonneg_left (mem_convexSubdiff_iff.1 (hξ' z) x) ha,
    mul_le_mul_of_nonneg_left (mem_convexSubdiff_iff.1 (hξ' z) y) hb,
    show (a + b) * H z = H z by rw [hab, one_mul]]

/-- Any function $H : \mathbb{R}^d \to \mathbb{R}$ admitting a global subgradient selector is
continuous on $\mathbb{R}^d$. -/
theorem IsSubgradSelector.continuous {d : ℕ} {H : EucSpace d → ℝ} {ξ : EucSpace d → EucSpace d}
    (hξ : IsSubgradSelector H ξ) :
    Continuous H :=
  continuousOn_univ.1 (by simpa using hξ.convexOn.continuousOn_interior)

/-- Quadratic growth of the squared norm of any subgradient selector: if
$H : \mathbb{R}^d \to \mathbb{R}$ has quadratic growth and $\xi(x) \in \partial H(x)$ for all
$x \in \mathbb{R}^d$, then $x \mapsto \|\xi(x)\|^2$ has quadratic growth via the perturbation
$y = x + \varepsilon \xi(x)$ with $0 < \varepsilon < \frac{1}{2a}$. -/
theorem norm_sq_subgradSelector_quadraticGrowth {d : ℕ} {H : EucSpace d → ℝ}
    {ξ : EucSpace d → EucSpace d} (hH_quad : HasQuadraticGrowth H) (hξ : IsSubgradSelector H ξ) :
    HasQuadraticGrowth (fun x ↦ ‖ξ x‖ ^ 2) := by
  obtain ⟨a, ha, hHa⟩ := hasQuadraticGrowth_iff.1 hH_quad
  have hξ' := isSubgradSelector_iff.1 hξ
  set ε : ℝ := 1 / (4 * a)
  have hε : 0 < ε := by positivity
  have h1_2aε : 1 - 2 * a * ε = 1 / 2 := by dsimp only [ε]; field_simp [ha.ne']; ring
  have hdenom : 0 < ε * (1 - 2 * a * ε) := by rw [h1_2aε]; positivity
  refine hasQuadraticGrowth_iff.2 ⟨3 * a / (ε * (1 - 2 * a * ε)), by positivity, fun x ↦ ?_⟩
  rw [abs_of_nonneg (sq_nonneg _), div_mul_eq_mul_div, le_div_iff₀ hdenom]
  have hsub := mem_convexSubdiff_iff.1 (hξ' x) (x + ε • ξ x)
  rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at hsub
  have hdiff_le : H (x + ε • ξ x) - H x ≤ |H (x + ε • ξ x)| + |H x| :=
    (le_abs_self _).trans (abs_sub _ _)
  have htri : ‖x + ε • ξ x‖ ≤ ‖x‖ + ε * ‖ξ x‖ :=
    (norm_add_le x (ε • ξ x)).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hε.le])
  have hsq1 : ‖x + ε • ξ x‖ ^ 2 ≤ (‖x‖ + ε * ‖ξ x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsq2 : (‖x‖ + ε * ‖ξ x‖) ^ 2 ≤ 2 * (‖x‖ ^ 2 + ε ^ 2 * ‖ξ x‖ ^ 2) := by
    nlinarith [sq_nonneg (‖x‖ - ε * ‖ξ x‖)]
  nlinarith [hHa (x + ε • ξ x), hHa x]

/-- Integrability of $\|\xi(x)\|^2$ under any $\mu \in \mathcal{P}_2(\mathbb{R}^d)$ for a Borel
measurable subgradient selector $\xi$ of a potential $H$ with quadratic growth. -/
theorem integrable_norm_sq_of_isMeasurableSelector {d : ℕ} {H : EucSpace d → ℝ}
    {ξ : EucSpace d → EucSpace d} (hH_quad : HasQuadraticGrowth H)
    (hξ : IsMeasurableSelector H ξ) (μ : WSpace d) :
    Integrable (fun x ↦ ‖ξ x‖ ^ 2) (wMeasure μ) := by
  obtain ⟨hsub, hmeas⟩ := isMeasurableSelector_iff.1 hξ
  exact (norm_sq_subgradSelector_quadraticGrowth hH_quad hsub).integrable μ
    (hmeas.norm.pow_const 2).aestronglyMeasurable

/-- Finiteness $\int \|\xi(x)\|^2\,d\mu(x) < +\infty$ for every Borel measurable subgradient
selector $\xi(x) \in \partial H(x)$ of $H$ with quadratic growth and every
$\mu \in \mathcal{P}_2(\mathbb{R}^d)$. -/
theorem lintegral_norm_sq_lt_top_of_isMeasurableSelector {d : ℕ} {H : EucSpace d → ℝ}
    {ξ : EucSpace d → EucSpace d} (hH_quad : HasQuadraticGrowth H)
    (hξ : IsMeasurableSelector H ξ) (μ : WSpace d) :
    ∫⁻ x, ENNReal.ofReal (‖ξ x‖ ^ 2) ∂(wMeasure μ) < ⊤ := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_norm_sq_of_isMeasurableSelector hH_quad hξ μ) (.of_forall fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_lt_top

/-- Membership $\xi \in L^2(\mathbb{R}^d, \mathbb{R}^d, \mu)$ for every Borel measurable
subgradient selector $\xi(x) \in \partial H(x)$ of $H$ with quadratic growth and every
$\mu \in \mathcal{P}_2(\mathbb{R}^d)$. -/
theorem memLp_two_of_isMeasurableSelector {d : ℕ} {H : EucSpace d → ℝ}
    {ξ : EucSpace d → EucSpace d} (hH_quad : HasQuadraticGrowth H)
    (hξ : IsMeasurableSelector H ξ) (μ : WSpace d) :
    MemLp ξ 2 (wMeasure μ) :=
  (memLp_two_iff_integrable_sq_norm (isMeasurableSelector_iff.1 hξ).2.aestronglyMeasurable).2
    (integrable_norm_sq_of_isMeasurableSelector hH_quad hξ μ)

private lemma integrable_inner_of_memLp_two {d : ℕ} {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {u v : α → EucSpace d} (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) :
    Integrable (fun z ↦ ⟪u z, v z⟫) ν := by
  have hu2 := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  have hv2 := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv
  refine (hu2.add hv2).mono' (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable)
    (.of_forall fun z ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [abs_real_inner_le_norm (u z) (v z), sq_nonneg (‖u z‖ - ‖v z‖),
    norm_nonneg (u z), norm_nonneg (v z)]

private lemma coupling_marginals_integrable_and_integral {d : ℕ} {H : EucSpace d → ℝ}
    (hH_cont : Continuous H) {μ ν : WSpace d} (hHμ : Integrable H (wMeasure μ))
    (hHν : Integrable H (wMeasure ν)) {γ : Measure (EucSpace d × EucSpace d)}
    (hγ : TauCeti.IsCoupling γ (wMeasure μ) (wMeasure ν)) :
    Integrable (fun z : EucSpace d × EucSpace d ↦ H z.1) γ ∧
      Integrable (fun z : EucSpace d × EucSpace d ↦ H z.2) γ ∧
      ∫ z, H z.1 ∂γ = ∫ x, H x ∂(wMeasure μ) ∧ ∫ z, H z.2 ∂γ = ∫ y, H y ∂(wMeasure ν) := by
  have hfst := hγ.measurePreserving_fst
  have hsnd := hγ.measurePreserving_snd
  refine ⟨(integrable_map_measure hH_cont.aestronglyMeasurable measurable_fst.aemeasurable).1
      (hfst.map_eq.symm ▸ hHμ),
    (integrable_map_measure hH_cont.aestronglyMeasurable measurable_snd.aemeasurable).1
      (hsnd.map_eq.symm ▸ hHν), ?_, ?_⟩
  · rw [← hfst.map_eq, integral_map measurable_fst.aemeasurable hH_cont.aestronglyMeasurable]
  · rw [← hsnd.map_eq, integral_map measurable_snd.aemeasurable hH_cont.aestronglyMeasurable]

private lemma mem_frechetSubdiff_of_forall_le {d : ℕ} {φ : WSpace d → EReal} {μ : WSpace d}
    {ξ : Lp (EucSpace d) 2 (wMeasure μ)} {m : ℝ} (hbot : φ μ ≠ ⊥) (htop : φ μ ≠ ⊤)
    (h : ∀ (ν : WSpace d) (γ : Measure (EucSpace d × EucSpace d)),
      TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2 ^ (2 : ℝ)) γ (wMeasure μ) (wMeasure ν) →
      φ μ + ((∫ z, ⟪ξ z.1, z.2 - z.1⟫ ∂γ + m / 2 * dist μ ν ^ 2 : ℝ) : EReal) ≤ φ ν) :
    ξ ∈ frechetSubdiff φ μ := by
  rw [mem_frechetSubdiff_iff]
  refine ⟨hbot, htop, fun ε hε ↦ ?_⟩
  filter_upwards [Metric.ball_mem_nhds μ (show 0 < 2 * ε / (|m| + 1) by positivity)]
    with ν hν γ hγ
  refine (add_le_add le_rfl (EReal.coe_le_coe_iff.2 ?_)).trans (h ν γ hγ)
  rw [Metric.mem_ball, dist_comm, lt_div_iff₀ (by positivity)] at hν
  have hd := dist_nonneg (x := μ) (y := ν)
  nlinarith [neg_abs_le m, mul_le_mul_of_nonneg_right (show |m| * dist μ ν ≤ 2 * ε by nlinarith) hd]

/-- Every Borel measurable subgradient selector $\xi(x) \in \partial H(x)$ of a potential $H$ with
quadratic growth belongs to the strong Fréchet subdifferential $\partial_S \mathcal{E}_H(\mu)$ at
every $\mu \in \mathcal{P}_2(\mathbb{R}^d)$. -/
theorem mem_strongFrechetSubdiff_potentialFunctional_of_isMeasurableSelector {d : ℕ}
    {H : EucSpace d → ℝ} {ξ : EucSpace d → EucSpace d} (hH_quad : HasQuadraticGrowth H)
    (hξ : IsMeasurableSelector H ξ) (μ : WSpace d) :
    (memLp_two_of_isMeasurableSelector hH_quad hξ μ).toLp ξ ∈
      strongFrechetSubdiff (potentialFunctional H) μ := by
  obtain ⟨hsub, -⟩ := isMeasurableSelector_iff.1 hξ
  have hsub' := isSubgradSelector_iff.1 hsub
  have hH_cont : Continuous H := hsub.continuous
  have hH_int : ∀ σ : WSpace d, Integrable H (wMeasure σ) :=
    fun σ ↦ hH_quad.integrable σ hH_cont.aestronglyMeasurable
  set hL2ξ := memLp_two_of_isMeasurableSelector hH_quad hξ μ
  set ζ := hL2ξ.toLp ξ
  rw [mem_strongFrechetSubdiff_iff, potentialFunctional_of_integrable (hH_int μ)]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _,
    fun ε hε ↦ ⟨1, zero_lt_one, fun σ γ hγ _ ↦ ?_⟩⟩
  obtain ⟨hH1, hH2, hi1, hi2⟩ := coupling_marginals_integrable_and_integral hH_cont
    (hH_int μ) (hH_int σ) hγ
  have hfst := hγ.measurePreserving_fst
  have hsnd := hγ.measurePreserving_snd
  have hinner_int : Integrable (fun z : EucSpace d × EucSpace d ↦ ⟪ζ z.1, z.2 - z.1⟫) γ :=
    integrable_inner_of_memLp_two ((Lp.memLp ζ).comp_measurePreserving hfst)
      (((memLp_id_wMeasure σ).comp_measurePreserving hsnd).sub
        ((memLp_id_wMeasure μ).comp_measurePreserving hfst))
  have hae : (fun z : EucSpace d × EucSpace d ↦ H z.1 + ⟪ζ z.1, z.2 - z.1⟫) ≤ᵐ[γ]
      fun z ↦ H z.2 := by
    filter_upwards [hfst.quasiMeasurePreserving.ae (MemLp.coeFn_toLp hL2ξ)] with z hz
    rw [hz]; exact mem_convexSubdiff_iff.1 (hsub' z.1) z.2
  have hint_le : ∫ z, (H z.1 + ⟪ζ z.1, z.2 - z.1⟫) ∂γ ≤ ∫ z, H z.2 ∂γ :=
    integral_mono_ae (hH1.add hinner_int) hH2 hae
  rw [integral_add hH1 hinner_int, hi1, hi2] at hint_le
  rw [potentialFunctional_of_integrable (hH_int σ), ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith [mul_nonneg hε.le (Real.sqrt_nonneg (∫ z, ‖z.2 - z.1‖ ^ 2 ∂γ))]

/-- Every Borel measurable subgradient selector $\xi(x) \in \partial H(x)$ of a potential $H$ with
quadratic growth belongs to the Fréchet subdifferential $\partial_F^- \mathcal{E}_H(\mu)$ at every
$\mu \in \mathcal{P}_2(\mathbb{R}^d)$. -/
theorem mem_frechetSubdiff_potentialFunctional_of_isMeasurableSelector {d : ℕ}
    {H : EucSpace d → ℝ} {ξ : EucSpace d → EucSpace d} (hH_quad : HasQuadraticGrowth H)
    (hξ : IsMeasurableSelector H ξ) (μ : WSpace d) :
    (memLp_two_of_isMeasurableSelector hH_quad hξ μ).toLp ξ ∈
      frechetSubdiff (potentialFunctional H) μ :=
  strongFrechetSubdiff_subset_frechetSubdiff
    (mem_strongFrechetSubdiff_potentialFunctional_of_isMeasurableSelector hH_quad hξ μ)

/-- Convexity of the potential functional $\mathcal{E}_V$ along generalized geodesics in
$\mathcal{P}_2(\mathbb{R}^d)$ whenever $V : \mathbb{R}^d \to \mathbb{R}$ is convex and has
quadratic growth. -/
theorem genGeoConvex_potentialFunctional {d : ℕ} {V : EucSpace d → ℝ}
    (hV_conv : ConvexOn ℝ Set.univ V) (hV_quad : HasQuadraticGrowth V) :
    IsConvexAlongGeneralizedGeodesics (potentialFunctional V) := by
  have hV_cont : Continuous V := continuousOn_univ.1 (by simpa using hV_conv.continuousOn_interior)
  obtain ⟨a, _, hVa⟩ := hasQuadraticGrowth_iff.1 hV_quad
  have hV_low : ∀ x : EucSpace d, -(a + a * ‖x‖ ^ 2) ≤ V x :=
    fun x ↦ by linarith [neg_abs_le (V x), hVa x]
  rw [isConvexAlongGeneralizedGeodesics_iff_forall_tauCeti fun σ ↦ by
    rw [potentialFunctional_of_integrable (hV_quad.integrable σ hV_cont.aestronglyMeasurable)]
    exact EReal.coe_ne_bot _]
  intro ν _
  have hfun : potentialFunctional V = fun σ : WSpace d ↦
      TauCeti.potentialEnergy V ((σ : ProbabilityMeasure (EucSpace d)) : Measure (EucSpace d)) :=
    funext fun σ ↦ by rw [potentialFunctional_def, wMeasure_def]
  rw [hfun]
  exact (strongConvexOn_zero.2 hV_conv).convexAlongGeneralizedGeodesics_potentialEnergy
    hV_cont.measurable hV_low ν

/-- Geodesic convexity of $\mathcal{E}_V$ along all Wasserstein geodesic segments in
$\mathcal{P}_2(\mathbb{R}^d)$ whenever $V : \mathbb{R}^d \to \mathbb{R}$ is convex and has
quadratic growth. -/
theorem geoConvex_potentialFunctional {d : ℕ} {V : EucSpace d → ℝ}
    (hV_conv : ConvexOn ℝ Set.univ V) (hV_quad : HasQuadraticGrowth V) :
    IsConvexAlongGeodesics (potentialFunctional V) := by
  have hV_cont : Continuous V := continuousOn_univ.1 (by simpa using hV_conv.continuousOn_interior)
  have hV_bot : ∀ σ : WSpace d, potentialFunctional V σ ≠ ⊥ := fun σ ↦ by
    rw [potentialFunctional_of_integrable (hV_quad.integrable σ hV_cont.aestronglyMeasurable)]
    exact EReal.coe_ne_bot _
  rw [isConvexAlongGeodesics_def, TauCeti.convexAlongGeodesics_def]
  intro μ π _ _ γ hγ
  rw [hγ.convexAlong_iff]
  obtain ⟨σ, hσ, hγ_eq⟩ := (TauCeti.WassersteinSpace.isGeodesicSegment_iff_exists_isOptimalCoupling
    (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top).1 hγ
  have _ : IsProbabilityMeasure σ := hσ.toIsCoupling.isProbabilityMeasure
  have hfst := hσ.toIsCoupling.fst_eq
  have hsnd := hσ.toIsCoupling.snd_eq
  have hsq : Integrable (fun z : EucSpace d × EucSpace d ↦ ‖z.1 - z.2‖ ^ 2) σ :=
    TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment
      (hfst.symm ▸ μ.hasFiniteMoment) (hsnd.symm ▸ π.hasFiniteMoment)
  intro t ht
  have hmap := (strongConvexOn_zero.2 hV_conv).potentialEnergy_map_le hV_cont.measurable
    (by rw [hfst, ← wMeasure_def, ← potentialFunctional_def]; exact hV_bot μ)
    (by rw [hsnd, ← wMeasure_def, ← potentialFunctional_def]; exact hV_bot π) hsq ht
  rw [potentialFunctional_def, wMeasure_def, hγ_eq t ht, potentialFunctional_def,
    potentialFunctional_def, wMeasure_def, wMeasure_def, ← hfst, ← hsnd]
  simpa only [zero_div, zero_mul, EReal.coe_zero, sub_zero] using hmap

private lemma lowerSemicontinuous_integral_of_hasQuadraticGrowth {d : ℕ} {f : EucSpace d → ℝ}
    (hf_cont : Continuous f) (hf_quad : HasQuadraticGrowth f) :
    LowerSemicontinuous (fun μ : WSpace d ↦ ∫ x, f x ∂(wMeasure μ)) := by
  obtain ⟨a, _, hfa⟩ := hasQuadraticGrowth_iff.1 hf_quad
  set g : EucSpace d → ℝ := fun x ↦ a * (‖x‖ ^ 2 + 1) + f x
  have hg_nn : ∀ x : EucSpace d, 0 ≤ g x := fun x ↦ by linarith [neg_abs_le (f x), hfa x]
  have hg_cont : Continuous g := by fun_prop
  have hL_lsc : LowerSemicontinuous
      (fun μ : WSpace d ↦ ∫⁻ x, ENNReal.ofReal (g x) ∂(wMeasure μ)) := by
    have hprob := TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure (Ω := EucSpace d)
      (f := fun x ↦ ENNReal.ofReal (g x))
      ((ENNReal.continuous_ofReal.comp hg_cont).lowerSemicontinuous)
    convert hprob.comp TauCeti.WassersteinSpace.continuous_toProbabilityMeasure using 1
    ext μ; rw [Function.comp_apply, wMeasure_def]
  set Ψ : WSpace d → ℝ := fun μ ↦ a * (wSecondMoment μ + 1) + ∫ x, f x ∂(wMeasure μ)
  have hdom : ∀ μ : WSpace d, Integrable (fun x ↦ a * (‖x‖ ^ 2 + 1)) (wMeasure μ) := fun μ ↦
    ((integrable_norm_sq_wMeasure μ).add (integrable_const (1 : ℝ))).const_mul a
  have hΨ_eq : ∀ μ : WSpace d, Ψ μ = ∫ x, g x ∂(wMeasure μ) := fun μ ↦ by
    dsimp only [Ψ, g]
    rw [integral_add (hdom μ) (hf_quad.integrable μ hf_cont.aestronglyMeasurable),
      integral_const_mul, integral_add (integrable_norm_sq_wMeasure μ) (integrable_const (1 : ℝ)),
      integral_const, probReal_univ, smul_eq_mul, mul_one, ← wSecondMoment_def]
  have hL_eq : ∀ μ : WSpace d,
      ∫⁻ x, ENNReal.ofReal (g x) ∂(wMeasure μ) = ENNReal.ofReal (Ψ μ) := fun μ ↦ by
    have hg_int : Integrable g (wMeasure μ) :=
      (hdom μ).add (hf_quad.integrable μ hf_cont.aestronglyMeasurable)
    rw [hΨ_eq μ, ofReal_integral_eq_lintegral_ofReal hg_int (.of_forall hg_nn)]
  have hΨ_lsc : LowerSemicontinuous Ψ := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro c
    by_cases hc : c < 0
    · convert isOpen_univ using 1
      ext μ
      simp only [mem_preimage, mem_Ioi, mem_univ, iff_true]
      exact hc.trans_le ((hΨ_eq μ).symm ▸ integral_nonneg hg_nn)
    · push Not at hc
      have hpre : Ψ ⁻¹' Ioi c =
          (fun μ : WSpace d ↦ ∫⁻ x, ENNReal.ofReal (g x) ∂(wMeasure μ)) ⁻¹'
            Ioi (ENNReal.ofReal c) := by
        ext μ; simp only [mem_preimage, mem_Ioi, hL_eq μ, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc]
      rw [hpre]
      exact lowerSemicontinuous_iff_isOpen_preimage.1 hL_lsc (ENNReal.ofReal c)
  have hsum_eq : (fun μ : WSpace d ↦ ∫ x, f x ∂(wMeasure μ)) =
      fun μ ↦ Ψ μ + -(a * (wSecondMoment μ + 1)) := by ext μ; dsimp only [Ψ]; ring
  rw [hsum_eq]
  exact hΨ_lsc.add (((continuous_wSecondMoment.add continuous_const).const_mul a).neg
    |>.lowerSemicontinuous)

/-- Continuity of $\mu \mapsto \int f(x)\,d\mu(x)$ on $\mathcal{P}_2(\mathbb{R}^d)$ with respect to
the Wasserstein metric whenever $f : \mathbb{R}^d \to \mathbb{R}$ is continuous and has quadratic
growth. -/
theorem continuous_integral_of_hasQuadraticGrowth {d : ℕ} {f : EucSpace d → ℝ}
    (hf_cont : Continuous f) (hf_quad : HasQuadraticGrowth f) :
    Continuous (fun μ : WSpace d ↦ ∫ x, f x ∂(wMeasure μ)) := by
  obtain ⟨a, ha, hfa⟩ := hasQuadraticGrowth_iff.1 hf_quad
  have hneg_quad : HasQuadraticGrowth (fun x ↦ -f x) :=
    hasQuadraticGrowth_iff.2 ⟨a, ha, fun x ↦ by simpa only [abs_neg] using hfa x⟩
  have hlsc := lowerSemicontinuous_integral_of_hasQuadraticGrowth hf_cont hf_quad
  have hlsc_neg := lowerSemicontinuous_integral_of_hasQuadraticGrowth hf_cont.neg hneg_quad
  refine continuous_iff_lower_upperSemicontinuous.2 ⟨hlsc,
    upperSemicontinuous_iff_isOpen_preimage.2 fun c ↦ ?_⟩
  have hpre : (fun μ : WSpace d ↦ ∫ x, f x ∂(wMeasure μ)) ⁻¹' Iio c =
      (fun μ : WSpace d ↦ ∫ x, -f x ∂(wMeasure μ)) ⁻¹' Ioi (-c) := by
    ext μ; simp only [mem_preimage, mem_Iio, mem_Ioi, integral_neg, neg_lt_neg_iff]
  rw [hpre]
  exact lowerSemicontinuous_iff_isOpen_preimage.1 hlsc_neg (-c)

/-- Continuity of the extended-real potential energy functional $\mathcal{E}_f$ on
$\mathcal{P}_2(\mathbb{R}^d)$ with respect to the Wasserstein metric whenever
$f : \mathbb{R}^d \to \mathbb{R}$ is continuous and has quadratic growth. -/
theorem continuous_potentialFunctional_of_hasQuadraticGrowth {d : ℕ} {f : EucSpace d → ℝ}
    (hf_cont : Continuous f) (hf_quad : HasQuadraticGrowth f) :
    Continuous (potentialFunctional f) := by
  have heq : potentialFunctional f =
      fun μ : WSpace d ↦ ((∫ x, f x ∂(wMeasure μ) : ℝ) : EReal) :=
    funext fun μ ↦ potentialFunctional_of_integrable
      (hf_quad.integrable μ hf_cont.aestronglyMeasurable)
  rw [heq]
  exact continuous_coe_real_ereal.comp (continuous_integral_of_hasQuadraticGrowth hf_cont hf_quad)

private lemma hasLipschitzGrad_of_hasUniformlyBoundedHessian {d : ℕ} {H : EucSpace d → ℝ}
    {L_H : ℝ} (hH : HasUniformlyBoundedHessian H L_H) :
    TauCeti.HasLipschitzGrad L_H H (gradient H) := by
  obtain ⟨hC2, hL, _⟩ := hasUniformlyBoundedHessian_iff.1 hH
  exact ⟨hL, fun x ↦ hasGradientAt_iff_hasFDerivAt.1
    (hC2.differentiable (by norm_num) x).hasGradientAt, hH.lipschitz_gradient⟩

/-- Every $C^2$ potential $H : \mathbb{R}^d \to \mathbb{R}$ with uniformly bounded Hessian has
quadratic growth. -/
theorem HasUniformlyBoundedHessian.hasQuadraticGrowth {d : ℕ} {H : EucSpace d → ℝ} {L_H : ℝ}
    (hH : HasUniformlyBoundedHessian H L_H) :
    HasQuadraticGrowth H := by
  have hLip := hasLipschitzGrad_of_hasUniformlyBoundedHessian hH
  obtain ⟨_, hL, _⟩ := hasUniformlyBoundedHessian_iff.1 hH
  refine hasQuadraticGrowth_iff.2 ⟨|H 0| + ‖gradient H 0‖ + L_H / 2 + 1, by positivity, fun x ↦ ?_⟩
  have hquad := hLip.abs_sub_sub_inner_le 0 x
  rw [sub_zero] at hquad
  have hinner : |⟪gradient H 0, x⟫| ≤ ‖gradient H 0‖ * (‖x‖ ^ 2 + 1) :=
    (abs_real_inner_le_norm (gradient H 0) x).trans
      (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖x‖ - 1 / 2)]) (norm_nonneg _))
  have htri : |H x| ≤ |H 0| + |⟪gradient H 0, x⟫| + |H x - H 0 - ⟪gradient H 0, x⟫| := by
    have heq : H x = H 0 + ⟪gradient H 0, x⟫ + (H x - H 0 - ⟪gradient H 0, x⟫) := by ring
    conv_lhs => rw [heq]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  nlinarith [sq_nonneg ‖x‖, abs_nonneg (H 0), norm_nonneg (gradient H 0)]

/-- Square-integrability $\nabla H \in L^2(\mathbb{R}^d, \mathbb{R}^d, \mu)$ for every
$\mu \in \mathcal{P}_2(\mathbb{R}^d)$ when $H \in C^2(\mathbb{R}^d)$ has uniformly bounded
Hessian. -/
theorem memLp_gradient_of_hasUniformlyBoundedHessian {d : ℕ} {H : EucSpace d → ℝ} {L_H : ℝ}
    (hH : HasUniformlyBoundedHessian H L_H) (μ : WSpace d) :
    MemLp (gradient H) 2 (wMeasure μ) := by
  have hcont : Continuous (gradient H) := hH.differentiable_gradient.continuous
  obtain ⟨_, hL, _⟩ := hasUniformlyBoundedHessian_iff.1 hH
  have hquad : HasQuadraticGrowth (fun x ↦ ‖gradient H x‖ ^ 2) := by
    refine hasQuadraticGrowth_iff.2 ⟨2 * ‖gradient H 0‖ ^ 2 + 2 * L_H ^ 2 + 1, by positivity,
      fun x ↦ ?_⟩
    rw [abs_of_nonneg (sq_nonneg _)]
    have hlip := hH.lipschitz_gradient x 0
    rw [sub_zero] at hlip
    have htri := norm_add_le (gradient H 0) (gradient H x - gradient H 0)
    rw [add_sub_cancel] at htri
    have hnorm : ‖gradient H x‖ ≤ ‖gradient H 0‖ + L_H * ‖x‖ := by linarith
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    nlinarith [sq_nonneg (‖gradient H 0‖ - L_H * ‖x‖), sq_nonneg ‖x‖]
  exact (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2
    (hquad.integrable μ (hcont.norm.pow 2).aestronglyMeasurable)

/-- When $H \in C^2(\mathbb{R}^d)$ has uniformly bounded Hessian with bound $L_H$, its Euclidean
gradient $\nabla H \in L^2(\mu)$ is a Wasserstein gradient of $\mathcal{E}_H$ at every
$\mu \in \mathcal{P}_2(\mathbb{R}^d)$. -/
theorem isWassersteinGradient_potentialFunctional_of_hasUniformlyBoundedHessian {d : ℕ}
    {H : EucSpace d → ℝ} {L_H : ℝ} (hH : HasUniformlyBoundedHessian H L_H) (μ : WSpace d) :
    IsWassersteinGradient (potentialFunctional H) μ
      ((memLp_gradient_of_hasUniformlyBoundedHessian hH μ).toLp (gradient H)) := by
  have hLip := hasLipschitzGrad_of_hasUniformlyBoundedHessian hH
  have hH_cont : Continuous H := hLip.continuous
  have hH_int : ∀ σ : WSpace d, Integrable H (wMeasure σ) :=
    fun σ ↦ hH.hasQuadraticGrowth.integrable σ hH_cont.aestronglyMeasurable
  set hL2 := memLp_gradient_of_hasUniformlyBoundedHessian hH μ
  set ζ := hL2.toLp (gradient H)
  have hμ_eq := potentialFunctional_of_integrable (hH_int μ)
  rw [isWassersteinGradient_iff, Set.mem_inter_iff, mem_frechetSuperdiff_iff]
  have hbound : ∀ (ν : WSpace d) (γ : Measure (EucSpace d × EucSpace d)),
      TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2 ^ (2 : ℝ)) γ (wMeasure μ) (wMeasure ν) →
      |∫ y, H y ∂(wMeasure ν) - ∫ x, H x ∂(wMeasure μ) - ∫ z, ⟪ζ z.1, z.2 - z.1⟫ ∂γ| ≤
        L_H / 2 * dist μ ν ^ 2 := by
    intro ν γ hγ
    obtain ⟨hH1, hH2, hi1, hi2⟩ := coupling_marginals_integrable_and_integral hH_cont
      (hH_int μ) (hH_int ν) hγ.toIsCoupling
    have hfst := hγ.toIsCoupling.measurePreserving_fst
    have hsnd := hγ.toIsCoupling.measurePreserving_snd
    have hdiff : MemLp (fun z : EucSpace d × EucSpace d ↦ z.2 - z.1) 2 γ :=
      ((memLp_id_wMeasure ν).comp_measurePreserving hsnd).sub
        ((memLp_id_wMeasure μ).comp_measurePreserving hfst)
    have hinner_int : Integrable (fun z : EucSpace d × EucSpace d ↦ ⟪ζ z.1, z.2 - z.1⟫) γ :=
      integrable_inner_of_memLp_two ((Lp.memLp ζ).comp_measurePreserving hfst) hdiff
    have hsq_int : Integrable (fun z : EucSpace d × EucSpace d ↦ ‖z.2 - z.1‖ ^ 2) γ :=
      (memLp_two_iff_integrable_sq_norm hdiff.aestronglyMeasurable).1 hdiff
    have hae : (fun z : EucSpace d × EucSpace d ↦ |(H z.2 - H z.1) - ⟪ζ z.1, z.2 - z.1⟫|) ≤ᵐ[γ]
        fun z ↦ L_H / 2 * ‖z.2 - z.1‖ ^ 2 := by
      filter_upwards [hfst.quasiMeasurePreserving.ae (MemLp.coeFn_toLp hL2)] with z hz
      rw [hz]; exact hLip.abs_sub_sub_inner_le z.1 z.2
    have hdist_sq : ∫ z, ‖z.2 - z.1‖ ^ 2 ∂γ = dist μ ν ^ 2 := by
      have hγ' := hγ
      rw [wMeasure_def, wMeasure_def] at hγ'
      rw [TauCeti.WassersteinSpace.dist_sq_eq_integral hγ']
      exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [norm_sub_rev])
    have hH21 : Integrable (fun z : EucSpace d × EucSpace d ↦ H z.2 - H z.1) γ := hH2.sub hH1
    have hint_rem : ∫ z, ((H z.2 - H z.1) - ⟪ζ z.1, z.2 - z.1⟫) ∂γ =
        ∫ y, H y ∂(wMeasure ν) - ∫ x, H x ∂(wMeasure μ) - ∫ z, ⟪ζ z.1, z.2 - z.1⟫ ∂γ := by
      rw [integral_sub hH21 hinner_int, integral_sub hH2 hH1, hi2, hi1]
    calc |∫ y, H y ∂(wMeasure ν) - ∫ x, H x ∂(wMeasure μ) - ∫ z, ⟪ζ z.1, z.2 - z.1⟫ ∂γ|
        = |∫ z, ((H z.2 - H z.1) - ⟪ζ z.1, z.2 - z.1⟫) ∂γ| := by rw [hint_rem]
      _ ≤ ∫ z, |(H z.2 - H z.1) - ⟪ζ z.1, z.2 - z.1⟫| ∂γ := abs_integral_le_integral_abs
      _ ≤ ∫ z, L_H / 2 * ‖z.2 - z.1‖ ^ 2 ∂γ :=
          integral_mono_ae (hH21.sub hinner_int).abs (hsq_int.const_mul _) hae
      _ = L_H / 2 * dist μ ν ^ 2 := by rw [integral_const_mul, hdist_sq]
  constructor
  · refine mem_frechetSubdiff_of_forall_le (m := -L_H)
      (by rw [hμ_eq]; exact EReal.coe_ne_bot _) (by rw [hμ_eq]; exact EReal.coe_ne_top _)
      fun ν γ hγ ↦ ?_
    rw [hμ_eq, potentialFunctional_of_integrable (hH_int ν), ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [(abs_le.1 (hbound ν γ hγ)).1]
  · refine mem_frechetSubdiff_of_forall_le (φ := fun σ ↦ -potentialFunctional H σ) (m := -L_H)
      (by rw [hμ_eq, ← EReal.coe_neg]; exact EReal.coe_ne_bot _)
      (by rw [hμ_eq, ← EReal.coe_neg]; exact EReal.coe_ne_top _)
      fun ν γ hγ ↦ ?_
    have hfst := hγ.toIsCoupling.measurePreserving_fst
    have hneg_int : ∫ z, ⟪(-ζ : Lp (EucSpace d) 2 (wMeasure μ)) z.1, z.2 - z.1⟫ ∂γ =
        -∫ z, ⟪ζ z.1, z.2 - z.1⟫ ∂γ := by
      have heq : (fun z : EucSpace d × EucSpace d ↦
          ⟪(-ζ : Lp (EucSpace d) 2 (wMeasure μ)) z.1, z.2 - z.1⟫) =ᵐ[γ]
          fun z ↦ -⟪ζ z.1, z.2 - z.1⟫ := by
        filter_upwards [hfst.quasiMeasurePreserving.ae (Lp.coeFn_neg ζ)] with z hz
        rw [hz, Pi.neg_apply, inner_neg_left]
      rw [integral_congr_ae heq, integral_neg]
    rw [hμ_eq, potentialFunctional_of_integrable (hH_int ν), ← EReal.coe_neg, ← EReal.coe_neg,
      ← EReal.coe_add, EReal.coe_le_coe_iff, hneg_int]
    linarith [(abs_le.1 (hbound ν γ hγ)).2]

/-- When $H \in C^2(\mathbb{R}^d)$ has uniformly bounded Hessian, $\mathcal{E}_H$ is Wasserstein
differentiable at every $\mu \in \mathcal{P}_2(\mathbb{R}^d)$. -/
theorem isWassersteinDifferentiableAt_potentialFunctional_of_hasUniformlyBoundedHessian {d : ℕ}
    {H : EucSpace d → ℝ} {L_H : ℝ} (hH : HasUniformlyBoundedHessian H L_H) (μ : WSpace d) :
    IsWassersteinDifferentiableAt (potentialFunctional H) μ :=
  isWassersteinDifferentiableAt_iff.2
    ⟨(memLp_gradient_of_hasUniformlyBoundedHessian hH μ).toLp (gradient H),
      isWassersteinGradient_iff.1
        (isWassersteinGradient_potentialFunctional_of_hasUniformlyBoundedHessian hH μ)⟩

/-! ### Section 4: Absolute continuity under strongly convex transport and forward Euler step -/

/-- Preservation of Lebesgue absolute continuity under $\mu$-a.e. subgradients of an $m$-strongly
convex function ($m > 0$): if $g : \mathbb{R}^d \to \mathbb{R}$ is $m$-strongly convex on
$\mathbb{R}^d$ with $m > 0$, $T$ is $\mu$-a.e. measurable with $T(x) \in \partial g(x)$ for
$\mu$-a.e. $x$, and $\mu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$, then
$T_\# \mu \ll \mathscr{L}^d$. -/
theorem absCont_map_ae_subgrad_of_strongConvex {d : ℕ} {g : EucSpace d → ℝ} {m : ℝ}
    (hg : StrongConvexOn Set.univ m g) (hm : 0 < m) {μ : WSpace d}
    {T : EucSpace d → EucSpace d} (hT : AEMeasurable T (wMeasure μ))
    (hsub : ∀ᵐ x ∂(wMeasure μ), T x ∈ convexSubdiff g x) (hμ : IsAbsCont μ) :
    (wMeasure μ).map T ≪ volume := by
  have hg_sc := VariationalAnalysis.isStronglyConvexWith_coe_iff.2 hg
  have hmono := hg_sc.isSetStronglyMonotone_subdifferential
  set Ω₀ : Set (EucSpace d) := {x | T x ∈ convexSubdiff g x}
  have hΩ₀_compl : wMeasure μ Ω₀ᶜ = 0 := ae_iff.1 hsub
  have hanti : ∀ x₁ ∈ Ω₀, ∀ x₂ ∈ Ω₀, dist x₁ x₂ ≤ m⁻¹ * dist (T x₁) (T x₂) := by
    intro x₁ hx₁ x₂ hx₂
    by_cases hxx : x₁ = x₂
    · subst hxx; simp
    · have hx₁' : T x₁ ∈ TauCeti.subdifferential (innerₗ (EucSpace d)) (fun z ↦ (g z : EReal)) x₁ :=
        by rwa [← convexSubdiff_def]
      have hx₂' : T x₂ ∈ TauCeti.subdifferential (innerₗ (EucSpace d)) (fun z ↦ (g z : EReal)) x₂ :=
        by rwa [← convexSubdiff_def]
      have h1 := hmono hx₁' hx₂'
      have h2 := real_inner_le_norm (x₁ - x₂) (T x₁ - T x₂)
      rw [dist_eq_norm, dist_eq_norm]
      exact (le_inv_mul_iff₀ hm).2
        (le_of_mul_le_mul_left (by nlinarith) (norm_sub_pos_iff.2 hxx))
  have hinj : Set.InjOn T Ω₀ := fun x₁ hx₁ x₂ hx₂ hTeq ↦ dist_le_zero.1 <| by
    simpa [hTeq] using hanti x₁ hx₁ x₂ hx₂
  set invT : EucSpace d → EucSpace d := Function.invFunOn T Ω₀
  have hleft : Set.LeftInvOn invT T Ω₀ := hinj.leftInvOn_invFunOn
  have hlip : LipschitzOnWith (Real.toNNReal m⁻¹) invT (T '' Ω₀) := by
    rw [lipschitzOnWith_iff_dist_le_mul, Real.coe_toNNReal _ (inv_nonneg.2 hm.le)]
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
    rw [hleft hx₁, hleft hx₂]; exact hanti x₁ hx₁ x₂ hx₂
  refine Measure.AbsolutelyContinuous.mk fun N hN_meas hN_vol ↦ ?_
  rw [Measure.map_apply_of_aemeasurable hT hN_meas]
  have himg_vol : (volume : Measure (EucSpace d)) (invT '' (N ∩ (T '' Ω₀))) = 0 :=
    (hlip.mono inter_subset_right).addHaar_image_eq_zero volume volume le_rfl
      (measure_mono_null inter_subset_left hN_vol)
  have hsub_inv : Ω₀ ∩ T ⁻¹' N ⊆ invT '' (N ∩ (T '' Ω₀)) :=
    fun x ⟨hxΩ, hxN⟩ ↦ ⟨T x, ⟨hxN, ⟨x, hxΩ, rfl⟩⟩, hleft hxΩ⟩
  have hpre_μ : wMeasure μ (Ω₀ ∩ T ⁻¹' N) = 0 :=
    (isAbsCont_iff.1 hμ) (measure_mono_null hsub_inv himg_vol)
  have hcov : T ⁻¹' N ⊆ (Ω₀ ∩ T ⁻¹' N) ∪ Ω₀ᶜ := fun x hx ↦
    by_cases (fun h : x ∈ Ω₀ ↦ Or.inl ⟨h, hx⟩) Or.inr
  exact measure_mono_null hcov (measure_union_null hpre_μ hΩ₀_compl)

/-- Preservation of Lebesgue absolute continuity under any Borel measurable subgradient selector
$T(x) \in \partial g(x)$ of an $m$-strongly convex function $g : \mathbb{R}^d \to \mathbb{R}$
($m > 0$). -/
theorem absCont_map_subgradSelector_of_strongConvex {d : ℕ} {g : EucSpace d → ℝ} {m : ℝ}
    (hg : StrongConvexOn Set.univ m g) (hm : 0 < m) {T : EucSpace d → EucSpace d}
    (hT : IsMeasurableSelector g T) {μ : WSpace d} (hμ : IsAbsCont μ) :
    (wMeasure μ).map T ≪ volume := by
  obtain ⟨hsub, hmeas⟩ := isMeasurableSelector_iff.1 hT
  exact absCont_map_ae_subgrad_of_strongConvex hg hm hmeas.aemeasurable
    (.of_forall (isSubgradSelector_iff.1 hsub)) hμ

/-- Preservation of Lebesgue absolute continuity under the gradient $\nabla g$ of an $m$-strongly
convex function $g : \mathbb{R}^d \to \mathbb{R}$ ($m > 0$): for every
$\mu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$, $(\nabla g)_\# \mu \ll \mathscr{L}^d$. -/
theorem absCont_map_gradient_of_strongConvex {d : ℕ} {g : EucSpace d → ℝ} {m : ℝ}
    (hg : StrongConvexOn Set.univ m g) (hm : 0 < m) {μ : WSpace d} (hμ : IsAbsCont μ) :
    (wMeasure μ).map (gradient g) ≪ volume := by
  let f : EucSpace d → EReal := fun x ↦ (g x : EReal)
  have hf_conv : Convex ℝ {p : EucSpace d × ℝ | f p.1 ≤ p.2} :=
    (VariationalAnalysis.isStronglyConvexWith_coe_iff.2 hg).convex_epigraph hm.le
  have hf_bot : ∀ x, f x ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hae_vol : ∀ᵐ x ∂(volume : Measure (EucSpace d)), gradient g x ∈ convexSubdiff g x := by
    filter_upwards [TauCeti.ae_eventually_ne_top_and_differentiableAt_toReal
      (μ := (volume : Measure (EucSpace d))) hf_conv hf_bot] with x hx
    rw [convexSubdiff_def]
    exact TauCeti.gradient_toReal_mem_subdifferential hf_conv hf_bot (EReal.coe_ne_top _)
      (hx (EReal.coe_ne_top _)).2
  exact absCont_map_ae_subgrad_of_strongConvex hg hm (TauCeti.measurable_gradient g).aemeasurable
    ((isAbsCont_iff.1 hμ) hae_vol) hμ

/-- Square-integrability $I + \eta S \in L^2(\mathbb{R}^d, \mathbb{R}^d, \mu)$ of the forward Euler
transport map for any Borel measurable subgradient selector $S$ of $H$ with quadratic growth. -/
theorem memLp_id_add_smul_of_isMeasurableSelector {d : ℕ} {H : EucSpace d → ℝ}
    {S : EucSpace d → EucSpace d} (hH_quad : HasQuadraticGrowth H)
    (hS : IsMeasurableSelector H S) (η : ℝ) (μ : WSpace d) :
    MemLp (fun x ↦ x + η • S x) 2 (wMeasure μ) :=
  (memLp_id_wMeasure μ).add ((memLp_two_of_isMeasurableSelector hH_quad hS μ).const_smul η)

/-- Pushforward measure identity `wMeasure (forwardStep S η μ) = (I + η S)_# μ` for every Borel
measurable subgradient selector $S$ of $H$ with quadratic growth and every
$\mu \in \mathcal{P}_2(\mathbb{R}^d)$. -/
theorem wMeasure_forwardStep_eq_map {d : ℕ} {H : EucSpace d → ℝ} {S : EucSpace d → EucSpace d}
    (hH_quad : HasQuadraticGrowth H) (hS : IsMeasurableSelector H S) (η : ℝ) (μ : WSpace d) :
    wMeasure (forwardStep S η μ) = (wMeasure μ).map (fun x ↦ x + η • S x) := by
  have hT : AEMeasurable (fun x ↦ x + η • S x) (wMeasure μ) :=
    (measurable_id.add ((isMeasurableSelector_iff.1 hS).2.const_smul η)).aemeasurable
  rw [forwardStep_eq_pushforwardWSpace hT
      (memLp_id_add_smul_of_isMeasurableSelector hH_quad hS η μ),
    wMeasure_pushforwardWSpace]

private lemma isMeasurableSelector_forwardPotential {d : ℕ} {H : EucSpace d → ℝ}
    {S : EucSpace d → EucSpace d} (hS : IsMeasurableSelector H S) {η : ℝ} (hη : 0 ≤ η) :
    StrongConvexOn Set.univ 1 (fun x : EucSpace d ↦ ‖x‖ ^ 2 / 2 + η * H x) ∧
      IsMeasurableSelector (fun x : EucSpace d ↦ ‖x‖ ^ 2 / 2 + η * H x)
        (fun x ↦ x + η • S x) := by
  obtain ⟨hsub, hmeas⟩ := isMeasurableSelector_iff.1 hS
  have hsub' := isSubgradSelector_iff.1 hsub
  constructor
  · rw [strongConvexOn_iff_convex]
    have hfun : (fun x : EucSpace d ↦ (‖x‖ ^ 2 / 2 + η * H x) - 1 / 2 * ‖x‖ ^ 2) =
        fun x ↦ η • H x := by ext x; simp only [smul_eq_mul]; ring
    rw [hfun]; exact hsub.convexOn.smul hη
  · refine isMeasurableSelector_iff.2 ⟨isSubgradSelector_iff.2 fun x ↦ mem_convexSubdiff_iff.2
      fun y ↦ ?_, measurable_id.add (hmeas.const_smul η)⟩
    have hmul := mul_le_mul_of_nonneg_left (mem_convexSubdiff_iff.1 (hsub' x) y) hη
    have hsq : 0 ≤ ‖y - x‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at hsq
    rw [inner_add_left, real_inner_smul_left]
    linarith [inner_sub_right (𝕜 := ℝ) x y x, real_inner_self_eq_norm_sq x, real_inner_comm x y]

/-- Preservation of $\mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$ under `forwardStep S η μ` for
$\eta \ge 0$ whenever $H$ has quadratic growth and $S$ is a Borel measurable subgradient selector
of $\partial H$. -/
theorem isAbsCont_forwardStep {d : ℕ} {H : EucSpace d → ℝ} {S : EucSpace d → EucSpace d}
    (hH_quad : HasQuadraticGrowth H) (hS : IsMeasurableSelector H S) {η : ℝ} (hη : 0 ≤ η)
    {μ : WSpace d} (hμ : IsAbsCont μ) :
    IsAbsCont (forwardStep S η μ) := by
  obtain ⟨hstrong, hsel⟩ := isMeasurableSelector_forwardPotential hS hη
  rw [isAbsCont_iff, wMeasure_forwardStep_eq_map hH_quad hS η μ]
  exact absCont_map_subgradSelector_of_strongConvex hstrong zero_lt_one hsel hμ

/-- Brenier optimal transport map identification for `forwardStep S η μ`: for
$\mu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$, $\eta \ge 0$, and a Borel measurable
subgradient selector $S(x) \in \partial H(x)$ of $H$ with quadratic growth,
$T_\mu^{(I + \eta S)_\# \mu} = I + \eta S$ $\mu$-almost everywhere. -/
theorem optimalTransportMap_forwardStep_ae_eq {d : ℕ} {H : EucSpace d → ℝ}
    {S : EucSpace d → EucSpace d} (hH_quad : HasQuadraticGrowth H)
    (hS : IsMeasurableSelector H S) {η : ℝ} (hη : 0 ≤ η) {μ : WSpace d} (hμ : IsAbsCont μ) :
    optimalTransportMap μ (forwardStep S η μ) =ᵐ[wMeasure μ] fun x ↦ x + η • S x := by
  obtain ⟨-, hsel⟩ := isMeasurableSelector_forwardPotential hS hη
  obtain ⟨hsub, hmeas⟩ := isMeasurableSelector_iff.1 hsel
  have hlaw : ProbabilityTheory.HasLaw (fun x ↦ x + η • S x)
      (wMeasure (forwardStep S η μ)) (wMeasure μ) :=
    ⟨hmeas.aemeasurable, (wMeasure_forwardStep_eq_map hH_quad hS η μ).symm⟩
  symm
  refine hμ.optimalTransportMap_ae_eq_of_ae_mem_subdifferential hlaw
    ⟨fun z ↦ ((‖z‖ ^ 2 / 2 + η * H z : ℝ) : EReal), .of_forall fun x ↦ ?_⟩
  rw [← convexSubdiff_def]; exact isSubgradSelector_iff.1 hsub x

/-! ### Section 5: Existence of a Borel measurable subgradient selector -/

/-- Existence of a Borel measurable subgradient selector for any finite-valued convex function
$H : \mathbb{R}^d \to \mathbb{R}$: extending $\nabla (H + \frac{1}{2}\|\cdot\|^2)^*$ continuously
to the metrizable Alexandroff compactification `OnePoint (EucSpace d)` and applying the
Federer–Morse Borel section theorem yields a Borel measurable $S : \mathbb{R}^d \to \mathbb{R}^d$
with $S(x) \in \partial H(x)$ for all $x \in \mathbb{R}^d$. -/
theorem exists_isMeasurableSelector_of_convex {d : ℕ} {H : EucSpace d → ℝ}
    (hH : ConvexOn ℝ Set.univ H) :
    ∃ S : EucSpace d → EucSpace d, IsMeasurableSelector H S := by
  have hH_cont : Continuous H := continuousOn_univ.1 (by simpa using hH.continuousOn_interior)
  let ψ_real : EucSpace d → ℝ := fun x ↦ H x + 1 / 2 * ‖x‖ ^ 2
  let ψ : EucSpace d → EReal := fun x ↦ (ψ_real x : EReal)
  have hψ_sc : VariationalAnalysis.IsStronglyConvexWith 1 ψ := by
    rw [VariationalAnalysis.isStronglyConvexWith_coe_iff, strongConvexOn_iff_convex]
    have hfun : (fun x : EucSpace d ↦ ψ_real x - 1 / 2 * ‖x‖ ^ 2) = H := by
      ext x; dsimp only [ψ_real]; ring
    rwa [hfun]
  have hψ_prop : VariationalAnalysis.IsProperPotential ψ :=
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hψ_conv : Convex ℝ {p : EucSpace d × ℝ | ψ p.1 ≤ p.2} :=
    hψ_sc.convex_epigraph zero_le_one
  have hψ_lsc : LowerSemicontinuous ψ :=
    (continuous_coe_real_ereal.comp (hH_cont.add (by fun_prop))).lowerSemicontinuous
  obtain ⟨-, -, -, hsing, -, hLip⟩ :=
    VariationalAnalysis.isStronglyConvexWith_fenchelConjugate_gradient_spec
      hψ_prop hψ_conv hψ_lsc zero_lt_one hψ_sc
  set g : EucSpace d → EucSpace d :=
    gradient fun y ↦ (TauCeti.fenchelConjugate (innerₗ (EucSpace d)) ψ y).toReal
  have hopInv := VariationalAnalysis.opInv_subdifferential_fenchelConjugate hψ_prop hψ_conv hψ_lsc
  have hg_iff : ∀ x y : EucSpace d,
      g y = x ↔ y ∈ TauCeti.subdifferential (innerₗ (EucSpace d)) ψ x := fun x y ↦ by
    have hrec : x ∈ TauCeti.subdifferential (innerₗ (EucSpace d))
        (TauCeti.fenchelConjugate (innerₗ (EucSpace d)) ψ) y ↔
        y ∈ TauCeti.subdifferential (innerₗ (EucSpace d)) ψ x := by
      rw [← MonotoneOperator.mem_opInv_iff]; exact Set.ext_iff.1 (congrFun hopInv x) y
    rwa [hsing y, Set.mem_singleton_iff, eq_comm] at hrec
  have hdom_univ : interior {z : EucSpace d | ψ z ≠ ⊤} = Set.univ := by
    suffices {z : EucSpace d | ψ z ≠ ⊤} = Set.univ by rw [this, interior_univ]
    exact Set.eq_univ_of_forall fun z ↦ EReal.coe_ne_top (ψ_real z)
  have hg_surj : Function.Surjective g := fun x ↦ by
    obtain ⟨y, hy⟩ := TauCeti.nonempty_subdifferential_of_mem_interior hψ_conv hψ_prop.ne_bot
      (x := x) (by rw [hdom_univ]; trivial)
    exact ⟨y, (hg_iff x y).2 hy⟩
  have hg_cocompact : Tendsto g (coclosedCompact (EucSpace d)) (coclosedCompact (EucSpace d)) := by
    rw [coclosedCompact_eq_cocompact, hasBasis_cocompact.tendsto_right_iff]
    intro K hK
    have hpre : g ⁻¹' K = TauCeti.subgradientImage (innerₗ (EucSpace d)) ψ K := by
      ext y; simp only [mem_preimage, TauCeti.mem_subgradientImage_iff]
      exact ⟨fun hy ↦ ⟨g y, hy, (hg_iff (g y) y).1 rfl⟩,
        fun ⟨x, hxK, hyx⟩ ↦ (hg_iff x y).2 hyx ▸ hxK⟩
    refine Filter.mem_cocompact.2 ⟨g ⁻¹' K, ?_, subset_rfl⟩
    rw [hpre]
    exact TauCeti.isCompact_subgradientImage hψ_conv hψ_prop.ne_bot hK
      (by rw [hdom_univ]; exact subset_univ _)
  have hmap_cont : Continuous (OnePoint.map g) :=
    OnePoint.continuous_map_iff.2 ⟨hLip.continuous, hg_cocompact⟩
  have hmap_surj : Function.Surjective (OnePoint.map g) := fun z ↦ by
    induction z using OnePoint.rec with
    | infty => exact ⟨OnePoint.infty, OnePoint.map_infty g⟩
    | coe x =>
      obtain ⟨y, hy⟩ := hg_surj x
      exact ⟨(y : OnePoint (EucSpace d)), by rw [OnePoint.map_some, hy]⟩
  let e := onePointEquivSphereOfFinrankEq (ι := Fin (d + 1)) (V := EucSpace d) (by simp)
  have _ : TopologicalSpace.MetrizableSpace (OnePoint (EucSpace d)) :=
    e.isEmbedding.metrizableSpace
  let _ : MeasurableSpace (OnePoint (EucSpace d)) := borel (OnePoint (EucSpace d))
  have _ : BorelSpace (OnePoint (EucSpace d)) := ⟨rfl⟩
  obtain ⟨_, s_ext, -, hs_meas, -, hs_rinv⟩ :=
    MeasureTheory.exists_measurable_rightInverse_of_continuous_surjective hmap_cont hmap_surj
  have hs_ne_infty : ∀ x : EucSpace d,
      s_ext (x : OnePoint (EucSpace d)) ≠ (OnePoint.infty : OnePoint (EucSpace d)) := by
    intro x h_eq
    have h1 := hs_rinv (x : OnePoint (EucSpace d))
    rw [h_eq, OnePoint.map_infty] at h1
    exact OnePoint.infty_ne_coe x h1
  obtain ⟨g₀, hg₀_meas, hg₀_eq⟩ :=
    OnePoint.exists_measurable_eq_coe_of_forall_ne_infty (EucSpace d) (EucSpace d)
      hs_meas hs_ne_infty
  refine ⟨fun x ↦ g₀ x - x, isMeasurableSelector_iff.2
    ⟨isSubgradSelector_iff.2 fun x ↦ mem_convexSubdiff_iff.2 fun y ↦ ?_,
      hg₀_meas.sub measurable_id⟩⟩
  have hg_g₀ : g (g₀ x) = x := OnePoint.coe_eq_coe.1 <| by
    have h1 := hs_rinv (x : OnePoint (EucSpace d))
    rwa [hg₀_eq x, OnePoint.map_some] at h1
  have hparab := hψ_sc.toReal_add_inner_add_sq_le ((hg_iff x (g₀ x)).1 hg_g₀)
    (EReal.coe_ne_top (ψ_real y))
  simp only [ψ, ψ_real, EReal.toReal_coe] at hparab
  have hnorm_id : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, x⟫ + ‖x‖ ^ 2 := norm_sub_sq_real y x
  have hinner_id : ⟪g₀ x - x, y - x⟫ = ⟪y - x, g₀ x⟫ - (⟪y, x⟫ - ‖x‖ ^ 2) := by
    rw [real_inner_comm (y - x) (g₀ x - x), inner_sub_right, inner_sub_left y x x,
      real_inner_self_eq_norm_sq]
  linarith

end Papers.arxiv_2406_00502
