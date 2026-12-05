module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Bonet, Théo Uscidda, Adam David,
   Pierre-Cyril Aubin-Frankowski, Anna Korba, "Mirror and Preconditioned Gradient Descent in
   Wasserstein Space", arXiv:2406.08938v2, https://arxiv.org/abs/2406.08938v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2406_08938.BregmanL2
public import TauCeti.Analysis.GradientFlow.GeodesicConvex
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Subdifferential
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.TangentSpace

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.EulerLagrange

/-!
# Wasserstein Differential Calculus and Convexity Along Curves

Pushforward/pullback operators between $L^2(\mu)$ and $\mathcal{P}_2(E)$, Wasserstein
sub- and super-differentials, strong differentiability along arbitrary couplings
(`prop:strong_diff_w`), uniqueness of the tangent Wasserstein gradient, Fréchet derivative of the
pullback (`prop:frechet_derivative`), $\lambda$-geodesic convexity (`def:lambda_convex`),
relative convexity/smoothness along curves (`def:rel_convexity_smoothness`), and their
characterizations (`prop:equivalences_w_convex`, `prop:relative_convexity_wasserstein`).

## Main declarations

* `Papers.«arxiv-2406.08938».pushforwardMeasure`, `Papers.«arxiv-2406.08938».idLp`,
  `Papers.«arxiv-2406.08938».compLp`, `Papers.«arxiv-2406.08938».pullbackFunctional`,
  `Papers.«arxiv-2406.08938».pullbackReal`.
* `Papers.«arxiv-2406.08938».wassersteinSuperdifferential`,
  `Papers.«arxiv-2406.08938».HasWassersteinGradAt`,
  `Papers.«arxiv-2406.08938».HasTangentWassersteinGradAt`.
* `Papers.«arxiv-2406.08938».hasWassersteinGradAt_strong_coupling`,
  `Papers.«arxiv-2406.08938».HasTangentWassersteinGradAt.unique`.
* `Papers.«arxiv-2406.08938».hasFDerivAt_toReal_pullbackFunctional`,
  `Papers.«arxiv-2406.08938».hasFDerivAt_pullbackReal`.
* `Papers.«arxiv-2406.08938».IsLambdaGeodesicConvex`,
  `Papers.«arxiv-2406.08938».IsConvexAlongCurve`,
  `Papers.«arxiv-2406.08938».IsRelConvexAlongCurve`,
  `Papers.«arxiv-2406.08938».IsRelSmoothAlongCurve`,
  `Papers.«arxiv-2406.08938».tfae_convexAlongCurve`,
  `Papers.«arxiv-2406.08938».isRelConvexAlongCurve_iff_convexAlongCurve_sub`,
  `Papers.«arxiv-2406.08938».isRelSmoothAlongCurve_iff_convexAlongCurve_sub`.

## Source correspondence

Read against `arXiv:2406.08938`:
`main.tex` (L164–178, `prop:frechet_derivative`; L214–216, `def:rel_convexity_smoothness`),
`appendix/background_wasserstein.tex` (L9–40, `prop:strong_diff_w`; L168–196,
`def:lambda_convex`, `prop:equivalences_w_convex`; L220–226,
`prop:relative_convexity_wasserstein`), and `appendix/proofs.tex` (L3–15, L289–337).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TauCeti Topology
open scoped Gradient InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2406_08938

section PushforwardPullback

section BasicPushforward

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- Pushforward measure `T_# μ` in `WassersteinSpace 2 E` for `T ∈ L²(μ; E)`. -/
def pushforwardMeasure (μ : WassersteinSpace 2 E)
    (T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) : WassersteinSpace 2 E :=
  (TauCeti.exists_coe_eq_map_of_memLp (Lp.memLp T)).choose

/-- Definitional formula for `pushforwardMeasure`. -/
theorem pushforwardMeasure_def (μ : WassersteinSpace 2 E) :
    pushforwardMeasure μ = fun T ↦ (TauCeti.exists_coe_eq_map_of_memLp (Lp.memLp T)).choose := rfl

/-- Underlying measure of `pushforwardMeasure μ T` is `μ.map T`. -/
@[simp]
theorem coe_pushforwardMeasure (μ : WassersteinSpace 2 E)
    (T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    ((pushforwardMeasure μ T : ProbabilityMeasure E) : Measure E) =
      ((μ : ProbabilityMeasure E) : Measure E).map T :=
  (TauCeti.exists_coe_eq_map_of_memLp (Lp.memLp T)).choose_spec

/-- `pushforwardMeasure μ` respects a.e. equality of `L²(μ)` representatives. -/
theorem pushforwardMeasure_congr {μ : WassersteinSpace 2 E}
    {S T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    (h : (S : E → E) =ᵐ[((μ : ProbabilityMeasure E) : Measure E)] (T : E → E)) :
    pushforwardMeasure μ S = pushforwardMeasure μ T := by
  apply WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
  rw [coe_pushforwardMeasure, coe_pushforwardMeasure]; exact Measure.map_congr h

/-- Joint pushforward `(S, T)_# μ` is a coupling of `S_# μ` and `T_# μ`. -/
theorem isCoupling_graphPair (μ : WassersteinSpace 2 E)
    (S T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    IsCoupling (((μ : ProbabilityMeasure E) : Measure E).map fun x ↦ (S x, T x))
      ((pushforwardMeasure μ S : ProbabilityMeasure E) : Measure E)
      ((pushforwardMeasure μ T : ProbabilityMeasure E) : Measure E) :=
  isCoupling_map_prodMk_of_aemeasurable (Lp.aestronglyMeasurable S).aemeasurable
    (Lp.aestronglyMeasurable T).aemeasurable
    (coe_pushforwardMeasure μ S).symm (coe_pushforwardMeasure μ T).symm

/-- Pullback of an extended-real Wasserstein functional along `T ↦ T_# μ`. -/
def pullbackFunctional (F : WassersteinSpace 2 E → EReal) (μ : WassersteinSpace 2 E)
    (T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) : EReal :=
  F (pushforwardMeasure μ T)

/-- Definitional formula for `pullbackFunctional`. -/
theorem pullbackFunctional_def (F : WassersteinSpace 2 E → EReal) (μ : WassersteinSpace 2 E) :
    pullbackFunctional F μ = fun T ↦ F (pushforwardMeasure μ T) := rfl

/-- Applied simplification rule for `pullbackFunctional`. -/
@[simp, grind =]
theorem pullbackFunctional_apply (F : WassersteinSpace 2 E → EReal) (μ : WassersteinSpace 2 E)
    (T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    pullbackFunctional F μ T = F (pushforwardMeasure μ T) := rfl

/-- Pullback of a real-valued Wasserstein functional along `T ↦ T_# μ`. -/
def pullbackReal (F : WassersteinSpace 2 E → ℝ) (μ : WassersteinSpace 2 E)
    (T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) : ℝ :=
  F (pushforwardMeasure μ T)

/-- Definitional formula for `pullbackReal`. -/
theorem pullbackReal_def (F : WassersteinSpace 2 E → ℝ) (μ : WassersteinSpace 2 E) :
    pullbackReal F μ = fun T ↦ F (pushforwardMeasure μ T) := rfl

/-- Applied simplification rule for `pullbackReal`. -/
@[simp, grind =]
theorem pullbackReal_apply (F : WassersteinSpace 2 E → ℝ) (μ : WassersteinSpace 2 E)
    (T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    pullbackReal F μ T = F (pushforwardMeasure μ T) := rfl

/-- Measure-preserving measurable representative of `S ∈ L²(μ; E)` from `μ` to `S_# μ`. -/
theorem measurePreserving_mk_pushforward {μ : WassersteinSpace 2 E}
    (S : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    MeasurePreserving ((Lp.aestronglyMeasurable S).aemeasurable.mk S)
      ((μ : ProbabilityMeasure E) : Measure E)
      ((pushforwardMeasure μ S : ProbabilityMeasure E) : Measure E) :=
  ⟨(Lp.aestronglyMeasurable S).aemeasurable.measurable_mk, by
    rw [coe_pushforwardMeasure,
      Measure.map_congr (Lp.aestronglyMeasurable S).aemeasurable.ae_eq_mk]⟩

/-- Composition `g ↦ g ∘ S` embedding `L²(S_# μ; E)` into `L²(μ; E)`. -/
def compLp [NormedSpace ℝ E] (μ : WassersteinSpace 2 E)
    (S : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E))
    (g : Lp E 2 ((pushforwardMeasure μ S : ProbabilityMeasure E) : Measure E)) :
    Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) :=
  Lp.compMeasurePreservingₗᵢ ℝ ((Lp.aestronglyMeasurable S).aemeasurable.mk S)
    (measurePreserving_mk_pushforward S) g

/-- Almost-everywhere pointwise formula `(compLp μ S g) x = g (S x)` under `μ`. -/
theorem compLp_ae_eq [NormedSpace ℝ E] (μ : WassersteinSpace 2 E)
    (S : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E))
    (g : Lp E 2 ((pushforwardMeasure μ S : ProbabilityMeasure E) : Measure E)) :
    (compLp μ S g : E → E) =ᵐ[((μ : ProbabilityMeasure E) : Measure E)] fun x ↦ g (S x) := by
  have h1 := AEEqFun.coeFn_compMeasurePreserving
    (g : E →ₘ[((pushforwardMeasure μ S : ProbabilityMeasure E) : Measure E)] E)
    (measurePreserving_mk_pushforward S)
  filter_upwards [h1, (Lp.aestronglyMeasurable S).aemeasurable.ae_eq_mk] with x hx1 hxS
  rw [compLp, Lp.compMeasurePreservingₗᵢ_apply_coe, hx1, Function.comp_apply, ← hxS]

/-- Composition `compLp μ S` preserves the `L²` norm. -/
@[simp]
theorem norm_compLp [NormedSpace ℝ E] (μ : WassersteinSpace 2 E)
    (S : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E))
    (g : Lp E 2 ((pushforwardMeasure μ S : ProbabilityMeasure E) : Measure E)) :
    ‖compLp μ S g‖ = ‖g‖ :=
  (Lp.compMeasurePreservingₗᵢ ℝ ((Lp.aestronglyMeasurable S).aemeasurable.mk S)
    (measurePreserving_mk_pushforward S)).norm_map g

/-- `L²(μ)` inner product of `compLp μ S g` with `T - S` as `μ`- and coupling-integrals. -/
theorem inner_compLp_eq_integral [InnerProductSpace ℝ E] [SecondCountableTopology E]
    (μ : WassersteinSpace 2 E) (S T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E))
    (g : Lp E 2 ((pushforwardMeasure μ S : ProbabilityMeasure E) : Measure E)) :
    ⟪compLp μ S g, T - S⟫_ℝ =
      ∫ x, ⟪g (S x), T x - S x⟫_ℝ ∂((μ : ProbabilityMeasure E) : Measure E) ∧
    ∫ x, ⟪g (S x), T x - S x⟫_ℝ ∂((μ : ProbabilityMeasure E) : Measure E) =
      ∫ z, ⟪g z.1, z.2 - z.1⟫_ℝ ∂(((μ : ProbabilityMeasure E) : Measure E).map
        fun x ↦ (S x, T x)) := by
  refine ⟨?_, ?_⟩
  · rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [compLp_ae_eq μ S g, Lp.coeFn_sub T S] with x hgx hTS
    rw [hgx, hTS, Pi.sub_apply]
  · have hm_pair : AEMeasurable (fun x ↦ (S x, T x)) ((μ : ProbabilityMeasure E) : Measure E) :=
      (Lp.aestronglyMeasurable S).aemeasurable.prodMk (Lp.aestronglyMeasurable T).aemeasurable
    have hm_int : AEStronglyMeasurable (fun z : E × E ↦ ⟪g z.1, z.2 - z.1⟫_ℝ)
        (((μ : ProbabilityMeasure E) : Measure E).map fun x ↦ (S x, T x)) :=
      ((Lp.aestronglyMeasurable g).comp_measurePreserving
        (isCoupling_graphPair μ S T).measurePreserving_fst).inner
        (continuous_snd.sub continuous_fst).aestronglyMeasurable
    rw [integral_map hm_pair hm_int]

end BasicPushforward

section IdentityAndDist

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- Identity map `id : E → E` viewed in `L²(μ; E)`. -/
def idLp (μ : WassersteinSpace 2 E) : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) :=
  μ.hasFiniteMoment.memLp_id.toLp id

/-- Representative of `idLp μ` equals `id` almost everywhere under `μ`. -/
theorem idLp_ae_eq (μ : WassersteinSpace 2 E) :
    (idLp μ : E → E) =ᵐ[((μ : ProbabilityMeasure E) : Measure E)] id :=
  μ.hasFiniteMoment.memLp_id.coeFn_toLp

/-- Pushing `μ` forward by `idLp μ` returns `μ`. -/
@[simp]
theorem pushforwardMeasure_idLp (μ : WassersteinSpace 2 E) :
    pushforwardMeasure μ (idLp μ) = μ := by
  apply WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
  rw [coe_pushforwardMeasure, Measure.map_congr (idLp_ae_eq μ), Measure.map_id]

/-- Wasserstein distance between pushforwards is bounded by the `L²(μ)` distance of maps. -/
theorem dist_pushforwardMeasure_le [CompleteSpace E] (μ : WassersteinSpace 2 E)
    (T S : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    dist (pushforwardMeasure μ T) (pushforwardMeasure μ S) ≤ ‖T - S‖ := by
  have hW := wassersteinEDist_map_le_eLpNorm (p := 2)
    (isCoupling_graphPlan_id ((μ : ProbabilityMeasure E) : Measure E))
    (Lp.aestronglyMeasurable T) (Lp.aestronglyMeasurable S)
  rw [graphPlan_def, eLpNorm_map_measure (by fun_prop)
    (aemeasurable_prodMk_self aemeasurable_id)] at hW
  dsimp only [Function.comp_def, id_eq] at hW
  have hnorm : eLpNorm (fun x ↦ edist (T x) (S x)) 2 ((μ : ProbabilityMeasure E) : Measure E) =
      eLpNorm (⇑(T - S)) 2 ((μ : ProbabilityMeasure E) : Measure E) := by
    refine eLpNorm_congr_eNorm_ae (continuous_edist.comp_aestronglyMeasurable₂
      (Lp.aestronglyMeasurable T) (Lp.aestronglyMeasurable S)) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [Lp.coeFn_sub T S] with x hx
    simp only [eNorm_eq_self, eDist_eq_eNorm_sub, hx, Pi.sub_apply]
  rw [hnorm] at hW
  rw [WassersteinSpace.dist_def, Lp.norm_def, coe_pushforwardMeasure, coe_pushforwardMeasure]
  exact ENNReal.toReal_mono (Lp.memLp (T - S)).eLpNorm_ne_top hW

end IdentityAndDist

end PushforwardPullback

section WassersteinDifferentiability

section SubSuperDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Wasserstein superdifferential `∂⁺F(μ)` (`background_wasserstein.tex:14`):
`ξ ∈ ∂⁺F(μ)` iff `-ξ ∈ ∂⁻(-F)(μ)`. -/
def wassersteinSuperdifferential (F : WassersteinSpace 2 E → EReal)
    (μ : WassersteinSpace 2 E) : Set (Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :=
  {ξ | -ξ ∈ TauCeti.wassersteinSubdifferential (fun ν ↦ -F ν) μ}

/-- Defining membership equivalence for `wassersteinSuperdifferential`. -/
@[simp, grind =]
theorem mem_wassersteinSuperdifferential_iff {F : WassersteinSpace 2 E → EReal}
    {μ : WassersteinSpace 2 E} {ξ : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)} :
    ξ ∈ wassersteinSuperdifferential F μ ↔
      -ξ ∈ TauCeti.wassersteinSubdifferential (fun ν ↦ -F ν) μ := Iff.rfl

omit [CompleteSpace E] in
private lemma integral_inner_neg_lp {μ ν : WassersteinSpace 2 E} {γ : Measure (E × E)}
    (hγ : IsCoupling γ ((μ : ProbabilityMeasure E) : Measure E)
      ((ν : ProbabilityMeasure E) : Measure E))
    (ξ : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    ∫ z, ⟪(-ξ) z.1, z.2 - z.1⟫_ℝ ∂γ = -∫ z, ⟪ξ z.1, z.2 - z.1⟫_ℝ ∂γ := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hd := memLp_sub_of_hasFiniteMoment (hγ.fst_eq ▸ μ.hasFiniteMoment)
    (hγ.snd_eq ▸ ν.hasFiniteMoment)
  simpa using hγ.integral_inner_smul_add_smul hd ξ 0 (-1) 0

/-- Explicit upper-bound characterization of `wassersteinSuperdifferential`. -/
theorem mem_wassersteinSuperdifferential_iff_le {F : WassersteinSpace 2 E → EReal}
    {μ : WassersteinSpace 2 E} {ξ : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)} :
    ξ ∈ wassersteinSuperdifferential F μ ↔
      F μ ≠ ⊥ ∧ F μ ≠ ⊤ ∧ ∀ ε > 0, ∀ᶠ ν : WassersteinSpace 2 E in 𝓝 μ,
        ∀ γ : Measure (E × E),
          IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) γ
            ((μ : ProbabilityMeasure E) : Measure E) ((ν : ProbabilityMeasure E) : Measure E) →
          F ν ≤ F μ + ((∫ z, ⟪ξ z.1, z.2 - z.1⟫_ℝ ∂γ + ε * dist μ ν : ℝ) : EReal) := by
  rw [mem_wassersteinSuperdifferential_iff, TauCeti.mem_wassersteinSubdifferential_iff]
  simp only [ne_eq, EReal.neg_eq_bot_iff, EReal.neg_eq_top_iff]
  have hswap (ht : F μ ≠ ⊤) (hb : F μ ≠ ⊥) {ν : WassersteinSpace 2 E} {ε : ℝ}
      {γ : Measure (E × E)}
      (hγ : IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) γ
        ((μ : ProbabilityMeasure E) : Measure E) ((ν : ProbabilityMeasure E) : Measure E)) :
      -F μ + ((∫ z, ⟪(-ξ) z.1, z.2 - z.1⟫_ℝ ∂γ - ε * dist μ ν : ℝ) : EReal) ≤ -F ν ↔
        F ν ≤ F μ + ((∫ z, ⟪ξ z.1, z.2 - z.1⟫_ℝ ∂γ + ε * dist μ ν : ℝ) : EReal) := by
    have hfin : F μ = ((F μ).toReal : EReal) := (EReal.coe_toReal ht hb).symm
    rw [integral_inner_neg_lp hγ.toIsCoupling, hfin, ← EReal.coe_neg, ← EReal.coe_add,
      EReal.le_neg, ← EReal.coe_neg, ← EReal.coe_add]
    have heq : -(-(F μ).toReal + (-∫ z, ⟪ξ z.1, z.2 - z.1⟫_ℝ ∂γ - ε * dist μ ν)) =
        (F μ).toReal + (∫ z, ⟪ξ z.1, z.2 - z.1⟫_ℝ ∂γ + ε * dist μ ν) := by ring
    rw [heq]
  exact ⟨fun ⟨ht, hb, h⟩ ↦ ⟨hb, ht, fun ε hε ↦ (h ε hε).mono fun _ hν γ hγ ↦
      (hswap ht hb hγ).1 (hν γ hγ)⟩,
    fun ⟨hb, ht, h⟩ ↦ ⟨ht, hb, fun ε hε ↦ (h ε hε).mono fun _ hν γ hγ ↦
      (hswap ht hb hγ).2 (hν γ hγ)⟩⟩

/-- `ξ ∈ L²(μ; E)` is a Wasserstein gradient of `F` at `μ` if `ξ ∈ ∂⁻F(μ) ∩ ∂⁺F(μ)`. -/
def HasWassersteinGradAt (F : WassersteinSpace 2 E → EReal) (μ : WassersteinSpace 2 E)
    (ξ : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) : Prop :=
  ξ ∈ TauCeti.wassersteinSubdifferential F μ ∧ ξ ∈ wassersteinSuperdifferential F μ

/-- Characterization of `HasWassersteinGradAt` via sub- and super-differential membership. -/
theorem hasWassersteinGradAt_iff {F : WassersteinSpace 2 E → EReal} {μ : WassersteinSpace 2 E}
    {ξ : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)} :
    HasWassersteinGradAt F μ ξ ↔
      ξ ∈ TauCeti.wassersteinSubdifferential F μ ∧ ξ ∈ wassersteinSuperdifferential F μ := Iff.rfl

/-- Little-$o$ characterization of Wasserstein differentiability along optimal couplings
(`background_wasserstein.tex`, eq. `22`). -/
theorem hasWassersteinGradAt_iff_littleO {F : WassersteinSpace 2 E → EReal}
    {μ : WassersteinSpace 2 E} {ξ : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)} :
    HasWassersteinGradAt F μ ξ ↔
      F μ ≠ ⊥ ∧ F μ ≠ ⊤ ∧ ∀ ε > 0, ∀ᶠ ν : WassersteinSpace 2 E in 𝓝 μ,
        F ν ≠ ⊥ ∧ F ν ≠ ⊤ ∧ ∀ γ : Measure (E × E),
          IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) γ
            ((μ : ProbabilityMeasure E) : Measure E) ((ν : ProbabilityMeasure E) : Measure E) →
          |(F ν).toReal - (F μ).toReal - ∫ z, ⟪ξ z.1, z.2 - z.1⟫_ℝ ∂γ| ≤ ε * dist μ ν := by
  rw [hasWassersteinGradAt_iff, TauCeti.mem_wassersteinSubdifferential_iff,
    mem_wassersteinSuperdifferential_iff_le]
  constructor
  · rintro ⟨⟨hb, ht, hsub⟩, ⟨_, _, hsup⟩⟩
    refine ⟨hb, ht, fun ε hε ↦ ?_⟩
    filter_upwards [hsub ε hε, hsup ε hε] with ν hνsub hνsup
    obtain ⟨γ₀, hγ₀⟩ := exists_isOptimalCoupling_edist_rpow
      ((μ : ProbabilityMeasure E) : Measure E) ((ν : ProbabilityMeasure E) : Measure E) 2
    have hfinμ : F μ = ((F μ).toReal : EReal) := (EReal.coe_toReal ht hb).symm
    have hνb : F ν ≠ ⊥ := fun h ↦ by
      have h1 := hνsub γ₀ hγ₀; rw [h, hfinμ, ← EReal.coe_add, le_bot_iff] at h1
      exact EReal.coe_ne_bot _ h1
    have hνt : F ν ≠ ⊤ := fun h ↦ by
      have h2 := hνsup γ₀ hγ₀; rw [h, hfinμ, ← EReal.coe_add, top_le_iff] at h2
      exact EReal.coe_ne_top _ h2
    refine ⟨hνb, hνt, fun γ hγ ↦ ?_⟩
    have h1 := hνsub γ hγ; have h2 := hνsup γ hγ
    rw [hfinμ, ← EReal.coe_toReal hνt hνb, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rintro ⟨hb, ht, h⟩
    have hfinμ : F μ = ((F μ).toReal : EReal) := (EReal.coe_toReal ht hb).symm
    refine ⟨⟨hb, ht, fun ε hε ↦ (h ε hε).mono fun ν ⟨hνb, hνt, hν⟩ γ hγ ↦ ?_⟩,
      ⟨hb, ht, fun ε hε ↦ (h ε hε).mono fun ν ⟨hνb, hνt, hν⟩ γ hγ ↦ ?_⟩⟩ <;>
      · rw [hfinμ, ← EReal.coe_toReal hνt hνb, ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith [(abs_le.1 (hν γ hγ)).1, (abs_le.1 (hν γ hγ)).2]

/-- `F` is Wasserstein differentiable at `μ` if it admits a Wasserstein gradient at `μ`. -/
def IsWassersteinDifferentiableAt (F : WassersteinSpace 2 E → EReal)
    (μ : WassersteinSpace 2 E) : Prop :=
  ∃ ξ, HasWassersteinGradAt F μ ξ

/-- Unfolding `simp` lemma for `IsWassersteinDifferentiableAt`. -/
@[simp, grind =]
theorem isWassersteinDifferentiableAt_iff {F : WassersteinSpace 2 E → EReal}
    {μ : WassersteinSpace 2 E} :
    IsWassersteinDifferentiableAt F μ ↔ ∃ ξ, HasWassersteinGradAt F μ ξ := Iff.rfl

end SubSuperDiff

section StrongDiffAndUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- `ξ` is a tangent Wasserstein gradient of `F` at `μ` if `HasWassersteinGradAt F μ ξ` and
`ξ ∈ Tan_μ P₂(E)`. -/
def HasTangentWassersteinGradAt (F : WassersteinSpace 2 E → EReal) (μ : WassersteinSpace 2 E)
    (ξ : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) : Prop :=
  HasWassersteinGradAt F μ ξ ∧
    ξ ∈ TauCeti.wassersteinTangentSpace ((μ : ProbabilityMeasure E) : Measure E)

/-- Unfolding characterization of `HasTangentWassersteinGradAt`. -/
@[simp, grind =]
theorem hasTangentWassersteinGradAt_iff {F : WassersteinSpace 2 E → EReal}
    {μ : WassersteinSpace 2 E} {ξ : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)} :
    HasTangentWassersteinGradAt F μ ξ ↔
      HasWassersteinGradAt F μ ξ ∧
        ξ ∈ TauCeti.wassersteinTangentSpace ((μ : ProbabilityMeasure E) : Measure E) := Iff.rfl

omit [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma l2_norm_sq_eq_integral {ρ : Measure E} (f : Lp E 2 ρ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂ρ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun x ↦ real_inner_self_eq_norm_sq (f x))

omit [MeasurableSpace E] [BorelSpace E] in
private lemma exists_quadratic_taylor_bound {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) :
    ∃ M ≥ 0, ∀ x y : E, |φ y - φ x - ⟪∇ φ x, y - x⟫_ℝ| ≤ M * ‖y - x‖ ^ 2 := by
  have hφ2 : ContDiff ℝ (2 : ℕ) φ := hφ.of_le (by simp)
  have hfd1 : ContDiff ℝ (1 : ℕ) (fderiv ℝ φ) := hφ2.fderiv_right (m := 1) (by norm_num)
  obtain ⟨M₀, hM₀⟩ := (hfd1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    ((hφc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ))
  refine ⟨max M₀ 0, le_max_right _ _, fun x y ↦ ?_⟩
  set M := max M₀ 0
  have hbound_fd (z : E) : ‖fderiv ℝ φ z - fderiv ℝ φ x‖ ≤ M * ‖z - x‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun w _ ↦ hfd1.differentiable one_ne_zero w)
      (fun w _ ↦ (hM₀ w).trans (le_max_left _ _)) (mem_univ x) (mem_univ z)
  let g : E → ℝ := fun z ↦ φ z - φ x - fderiv ℝ φ x (z - x)
  have hg_fderiv (z : E) : HasFDerivAt g (fderiv ℝ φ z - fderiv ℝ φ x) z :=
    ((hφ2.differentiable (by norm_num) z).hasFDerivAt.sub_const (φ x)).sub
      (by simpa only [map_sub] using (fderiv ℝ φ x).hasFDerivAt.sub_const (fderiv ℝ φ x x))
  have hg_ball : ‖g y - g x‖ ≤ (M * ‖y - x‖) * ‖y - x‖ := by
    refine (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hg_fderiv z).differentiableAt) (fun z hz ↦ ?_)
      (Metric.mem_closedBall_self (norm_nonneg _)) (Metric.mem_closedBall.2 (by rw [dist_eq_norm]))
    rw [(hg_fderiv z).fderiv]
    exact (hbound_fd z).trans (mul_le_mul_of_nonneg_left
      (by simpa only [dist_eq_norm] using Metric.mem_closedBall.1 hz) (le_max_right _ _))
  have hgy : g y = φ y - φ x - ⟪∇ φ x, y - x⟫_ℝ := by
    simp only [g, gradient, InnerProductSpace.toDual_symm_apply]
  rw [show g x = 0 by simp [g], sub_zero, hgy, Real.norm_eq_abs] at hg_ball; linarith [hg_ball]

private lemma abs_integral_inner_sub_le_of_isCoupling {μ ν : WassersteinSpace 2 E}
    {γ : Measure (E × E)}
    (hγ : IsCoupling γ ((μ : ProbabilityMeasure E) : Measure E)
      ((ν : ProbabilityMeasure E) : Measure E))
    (ζ : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    |∫ z, ⟪ζ z.1, z.2 - z.1⟫_ℝ ∂γ| ≤ ‖ζ‖ * Real.sqrt (∫ z, ‖z.2 - z.1‖ ^ 2 ∂γ) := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  set hd := memLp_sub_of_hasFiniteMoment (hγ.fst_eq ▸ μ.hasFiniteMoment)
    (hγ.snd_eq ▸ ν.hasFiniteMoment)
  have hnorm : ‖hd.toLp _‖ = Real.sqrt (∫ z, ‖z.2 - z.1‖ ^ 2 ∂γ) := by
    have hsq : ‖hd.toLp _‖ ^ 2 = ∫ z, ‖z.2 - z.1‖ ^ 2 ∂γ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (hd.coeFn_toLp.mono fun z hz ↦ by
        dsimp only; rw [hz, real_inner_self_eq_norm_sq])
    rw [← Real.sqrt_sq (norm_nonneg (hd.toLp _)), hsq]
  rw [hγ.integral_inner_eq_inner hd, ← hnorm]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [LinearIsometry.norm_map])

private lemma quad_taylor_integral_bound {μ ν : WassersteinSpace 2 E} {γ : Measure (E × E)}
    (hγ : IsCoupling γ ((μ : ProbabilityMeasure E) : Measure E)
      ((ν : ProbabilityMeasure E) : Measure E))
    {φ : E → ℝ} {gφ : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφae : (gφ : E → E) =ᵐ[((μ : ProbabilityMeasure E) : Measure E)] ∇ φ)
    {M : ℝ} (hTaylor : ∀ x y : E, |φ y - φ x - ⟪∇ φ x, y - x⟫_ℝ| ≤ M * ‖y - x‖ ^ 2) :
    ∫ z, ⟪gφ z.1, z.2 - z.1⟫_ℝ ∂γ = ∫ z, ⟪∇ φ z.1, z.2 - z.1⟫_ℝ ∂γ ∧
    |∫ z, (φ z.2 - φ z.1) ∂γ - ∫ z, ⟪∇ φ z.1, z.2 - z.1⟫_ℝ ∂γ| ≤
      M * ∫ z, ‖z.2 - z.1‖ ^ 2 ∂γ := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hφμ : Integrable φ ((μ : ProbabilityMeasure E) : Measure E) :=
    hφ.continuous.integrable_of_hasCompactSupport hφc
  have hφν : Integrable φ ((ν : ProbabilityMeasure E) : Measure E) :=
    hφ.continuous.integrable_of_hasCompactSupport hφc
  have hγ₂ : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) γ :=
    integrable_norm_sub_sq_of_hasFiniteMoment (hγ.fst_eq ▸ μ.hasFiniteMoment)
      (hγ.snd_eq ▸ ν.hasFiniteMoment)
  have hint : Integrable (fun z : E × E ↦ ⟪∇ φ z.1, z.2 - z.1⟫_ℝ) γ :=
    (hγ.integrable_inner_sub_comp_fst hγ₂ ((Lp.memLp gφ).ae_eq hφae)).neg.congr
      (.of_forall fun z ↦ by rw [Pi.neg_apply, ← inner_neg_left, neg_sub, real_inner_comm])
  refine ⟨integral_congr_ae ?_, ?_⟩
  · filter_upwards [hγ.measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp hφae] with z hz
    simp only [Function.comp_apply] at hz; rw [hz]
  · have hsub : ∫ z, (φ z.2 - φ z.1 - ⟪∇ φ z.1, z.2 - z.1⟫_ℝ) ∂γ =
        ∫ z, (φ z.2 - φ z.1) ∂γ - ∫ z, ⟪∇ φ z.1, z.2 - z.1⟫_ℝ ∂γ :=
      integral_sub ((hγ.integrable_comp_snd hφν).sub (hγ.integrable_comp_fst hφμ)) hint
    rw [← hsub]
    refine abs_integral_le_integral_abs.trans ?_
    have hM : Integrable (fun z : E × E ↦ M * ‖z.2 - z.1‖ ^ 2) γ :=
      (hγ₂.congr (.of_forall fun z ↦ by dsimp only; rw [norm_sub_rev])).const_mul M
    have hmono := integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) hM
      (.of_forall fun z ↦ hTaylor z.1 z.2)
    rwa [integral_const_mul] at hmono

/-- **Strong differentiability in Wasserstein space** (`prop:strong_diff_w`, Lanzetti et al.
2022, Proposition 2.6): a tangent Wasserstein gradient provides a first-order expansion along
every coupling `γ`, not only optimal couplings. -/
theorem hasWassersteinGradAt_strong_coupling {F : WassersteinSpace 2 E → EReal}
    {μ : WassersteinSpace 2 E} {ξ : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    (hξ : HasTangentWassersteinGradAt F μ ξ) :
    ∀ ε > 0, ∃ δ > 0, ∀ (ν : WassersteinSpace 2 E) (γ : Measure (E × E)),
      IsCoupling γ ((μ : ProbabilityMeasure E) : Measure E)
        ((ν : ProbabilityMeasure E) : Measure E) →
      Real.sqrt (∫ z, ‖z.2 - z.1‖ ^ 2 ∂γ) < δ →
      F ν ≠ ⊥ ∧ F ν ≠ ⊤ ∧
        |(F ν).toReal - (F μ).toReal - ∫ z, ⟪ξ z.1, z.2 - z.1⟫_ℝ ∂γ| ≤
          ε * Real.sqrt (∫ z, ‖z.2 - z.1‖ ^ 2 ∂γ) := by
  intro ε hε
  let S₀ : Submodule ℝ (Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :=
    { carrier := {f | ∃ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
        (f : E → E) =ᵐ[((μ : ProbabilityMeasure E) : Measure E)] ∇ φ}
      zero_mem' := ⟨0, contDiff_const, HasCompactSupport.zero,
        (Lp.coeFn_zero E 2 _).mono fun x hx ↦ by rw [hx, Pi.zero_apply]; simp [gradient]⟩
      add_mem' := by
        rintro f₁ f₂ ⟨φ₁, hφ₁, hc₁, hae₁⟩ ⟨φ₂, hφ₂, hc₂, hae₂⟩
        refine ⟨φ₁ + φ₂, hφ₁.add hφ₂, hc₁.add hc₂, ?_⟩
        filter_upwards [Lp.coeFn_add f₁ f₂, hae₁, hae₂] with x hadd hx₁ hx₂
        rw [hadd, Pi.add_apply, hx₁, hx₂,
          TauCeti.gradient_add (hφ₁.differentiable (by simp) x) (hφ₂.differentiable (by simp) x)]
      smul_mem' := by
        rintro c f ⟨φ, hφ, hc, hae⟩
        refine ⟨c • φ, contDiff_const.smul hφ, hc.smul_left, ?_⟩
        filter_upwards [Lp.coeFn_smul c f, hae] with x hsmul hx
        rw [hsmul, Pi.smul_apply, hx, TauCeti.gradient_const_smul c, RCLike.conj_to_real] }
  have hle : TauCeti.wassersteinTangentSpace ((μ : ProbabilityMeasure E) : Measure E) ≤
      S₀.topologicalClosure :=
    (TauCeti.wassersteinTangentSpace_le_iff (Submodule.isClosed_topologicalClosure S₀)).2
      fun φ hφ hφc f hf ↦ Submodule.le_topologicalClosure S₀ ⟨φ, hφ, hφc, hf⟩
  have hmem : ξ ∈ closure (S₀ : Set (Lp E 2 ((μ : ProbabilityMeasure E) : Measure E))) := by
    rw [← Submodule.topologicalClosure_coe]; exact hle hξ.2
  obtain ⟨gφ, hgφ_span, hgφ_dist⟩ := Metric.mem_closure_iff.1 hmem (ε / 4) (by positivity)
  rw [dist_eq_norm] at hgφ_dist
  obtain ⟨φ, hφ, hφc, hφae⟩ := hgφ_span
  obtain ⟨M, hM, hTaylor⟩ := exists_quadratic_taylor_bound hφ hφc
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.1
    ((hasWassersteinGradAt_iff_littleO.1 hξ.1).2.2 (ε / 4) (by positivity))
  refine ⟨min δ₁ (ε / (8 * (M + 1))), lt_min hδ₁ (by positivity), fun ν γ hγ hR ↦ ?_⟩
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  set R := Real.sqrt (∫ z, ‖z.2 - z.1‖ ^ 2 ∂γ)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hW_le_R : dist μ ν ≤ R := Real.le_sqrt_of_sq_le <|
    (WassersteinSpace.dist_sq_le_integral hγ).trans_eq <|
      integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [norm_sub_rev])
  obtain ⟨hνnbot, hνntop, hopt_all⟩ := hball
    (dist_comm μ ν ▸ hW_le_R.trans_lt (hR.trans_le (min_le_left _ _)))
  refine ⟨hνnbot, hνntop, ?_⟩
  obtain ⟨γStar, hγStar⟩ := exists_isOptimalCoupling_edist_rpow
    ((μ : ProbabilityMeasure E) : Measure E) ((ν : ProbabilityMeasure E) : Measure E) 2
  have : IsProbabilityMeasure γStar := hγStar.isProbabilityMeasure
  have hWStar : dist μ ν ^ 2 = ∫ z, ‖z.2 - z.1‖ ^ 2 ∂γStar :=
    (WassersteinSpace.dist_sq_eq_integral hγStar).trans
      (integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [norm_sub_rev]))
  have hφμ : Integrable φ ((μ : ProbabilityMeasure E) : Measure E) :=
    hφ.continuous.integrable_of_hasCompactSupport hφc
  have hφν : Integrable φ ((ν : ProbabilityMeasure E) : Measure E) :=
    hφ.continuous.integrable_of_hasCompactSupport hφc
  have hdiff_φ : ∫ z, (φ z.2 - φ z.1) ∂γ = ∫ z, (φ z.2 - φ z.1) ∂γStar := by
    rw [integral_sub (hγ.integrable_comp_snd hφν) (hγ.integrable_comp_fst hφμ),
      integral_sub (hγStar.toIsCoupling.integrable_comp_snd hφν)
        (hγStar.toIsCoupling.integrable_comp_fst hφμ),
      hγ.integral_comp_snd hφν.aestronglyMeasurable,
      hγ.integral_comp_fst hφμ.aestronglyMeasurable,
      hγStar.toIsCoupling.integral_comp_snd hφν.aestronglyMeasurable,
      hγStar.toIsCoupling.integral_comp_fst hφμ.aestronglyMeasurable]
  obtain ⟨hgφ_γ, hquad_γ⟩ := quad_taylor_integral_bound hγ hφ hφc hφae hTaylor
  obtain ⟨hgφ_γStar, hquad_γStar⟩ :=
    quad_taylor_integral_bound hγStar.toIsCoupling hφ hφc hφae hTaylor
  rw [← hWStar] at hquad_γStar
  have hcs_γ : |∫ z, ⟪ξ z.1, z.2 - z.1⟫_ℝ ∂γ - ∫ z, ⟪gφ z.1, z.2 - z.1⟫_ℝ ∂γ| ≤ (ε / 4) * R := by
    have hd := memLp_sub_of_hasFiniteMoment (hγ.fst_eq ▸ μ.hasFiniteMoment)
      (hγ.snd_eq ▸ ν.hasFiniteMoment)
    rw [← hγ.integral_inner_sub hd ξ gφ]
    exact (abs_integral_inner_sub_le_of_isCoupling hγ (ξ - gφ)).trans
      (mul_le_mul_of_nonneg_right hgφ_dist.le hR0)
  have hcs_γStar : |∫ z, ⟪ξ z.1, z.2 - z.1⟫_ℝ ∂γStar - ∫ z, ⟪gφ z.1, z.2 - z.1⟫_ℝ ∂γStar| ≤
      (ε / 4) * dist μ ν := by
    have hd := memLp_sub_of_hasFiniteMoment (hγStar.toIsCoupling.fst_eq ▸ μ.hasFiniteMoment)
      (hγStar.toIsCoupling.snd_eq ▸ ν.hasFiniteMoment)
    rw [← hγStar.toIsCoupling.integral_inner_sub hd ξ gφ]
    exact (hγStar.abs_integral_inner_le (ξ - gφ)).trans
      (mul_le_mul_of_nonneg_right hgφ_dist.le dist_nonneg)
  have hMR : 2 * M * R ≤ ε / 4 := by
    have hm1 : M / (M + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    calc 2 * M * R ≤ 2 * M * (ε / (8 * (M + 1))) :=
          mul_le_mul_of_nonneg_left (hR.trans_le (min_le_right _ _)).le (by positivity)
      _ = (ε / 4) * (M / (M + 1)) := by field_simp; ring
      _ ≤ (ε / 4) * 1 := mul_le_mul_of_nonneg_left hm1 (by positivity)
      _ = ε / 4 := mul_one _
  have hMR2 : 2 * M * R ^ 2 ≤ (ε / 4) * R := by
    calc 2 * M * R ^ 2 = (2 * M * R) * R := by ring
      _ ≤ (ε / 4) * R := mul_le_mul_of_nonneg_right hMR hR0
  have hsplit :
      (F ν).toReal - (F μ).toReal - ∫ z, ⟪ξ z.1, z.2 - z.1⟫_ℝ ∂γ =
        ((F ν).toReal - (F μ).toReal - ∫ z, ⟪ξ z.1, z.2 - z.1⟫_ℝ ∂γStar) +
        (∫ z, ⟪ξ z.1, z.2 - z.1⟫_ℝ ∂γStar - ∫ z, ⟪gφ z.1, z.2 - z.1⟫_ℝ ∂γStar) -
        (∫ z, (φ z.2 - φ z.1) ∂γStar - ∫ z, ⟪∇ φ z.1, z.2 - z.1⟫_ℝ ∂γStar) +
        (∫ z, (φ z.2 - φ z.1) ∂γ - ∫ z, ⟪∇ φ z.1, z.2 - z.1⟫_ℝ ∂γ) -
        (∫ z, ⟪ξ z.1, z.2 - z.1⟫_ℝ ∂γ - ∫ z, ⟪gφ z.1, z.2 - z.1⟫_ℝ ∂γ) := by
    rw [hdiff_φ, hgφ_γ, hgφ_γStar]; ring
  have hW_sq : M * dist μ ν ^ 2 ≤ M * R ^ 2 :=
    mul_le_mul_of_nonneg_left ((sq_le_sq₀ dist_nonneg hR0).2 hW_le_R) hM
  have h1_le : (ε / 4) * dist μ ν ≤ (ε / 4) * R := mul_le_mul_of_nonneg_left hW_le_R (by positivity)
  have hR_sq : M * ∫ z, ‖z.2 - z.1‖ ^ 2 ∂γ = M * R ^ 2 := by
    rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [hsplit]
  refine ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)).trans ?_
  linarith [(hopt_all γStar hγStar).trans h1_le, hcs_γStar.trans h1_le,
    hquad_γStar.trans hW_sq, hquad_γ.trans_eq hR_sq, hcs_γ, hMR2]

/-- **Uniqueness of the tangent Wasserstein gradient** (Lanzetti et al. 2022, Proposition 2.5):
at most one element of `Tan_μ P₂(E)` can be a Wasserstein gradient of `F` at `μ`. -/
theorem HasTangentWassersteinGradAt.unique {F : WassersteinSpace 2 E → EReal}
    {μ : WassersteinSpace 2 E} {ξ₁ ξ₂ : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    (h₁ : HasTangentWassersteinGradAt F μ ξ₁) (h₂ : HasTangentWassersteinGradAt F μ ξ₂) :
    ξ₁ = ξ₂ := by
  have hnorm : ‖ξ₁ - ξ₂‖ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
    rw [zero_add]
    obtain ⟨δ₁, hδ₁, H₁⟩ := hasWassersteinGradAt_strong_coupling h₁ (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, H₂⟩ := hasWassersteinGradAt_strong_coupling h₂ (ε / 2) (half_pos hε)
    set t := min δ₁ δ₂ / (2 * (‖ξ₁ - ξ₂‖ + 1))
    have ht : 0 < t := div_pos (lt_min hδ₁ hδ₂) (by positivity)
    set Tt : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) := idLp μ + t • (ξ₁ - ξ₂)
    have hTt_ae : (Tt : E → E) =ᵐ[((μ : ProbabilityMeasure E) : Measure E)]
        fun x ↦ x + t • (ξ₁ - ξ₂) x := by
      filter_upwards [Lp.coeFn_add (idLp μ) (t • (ξ₁ - ξ₂)), idLp_ae_eq μ,
        Lp.coeFn_smul t (ξ₁ - ξ₂)] with x hx1 hx2 hx3
      rw [hx1, Pi.add_apply, hx2, id_eq, hx3, Pi.smul_apply]
    set νt := pushforwardMeasure μ Tt
    set γt := graphPlan (Tt : E → E) ((μ : ProbabilityMeasure E) : Measure E)
    have hγt : IsCoupling γt ((μ : ProbabilityMeasure E) : Measure E)
        ((νt : ProbabilityMeasure E) : Measure E) := by
      rw [coe_pushforwardMeasure]
      exact isCoupling_graphPlan_map (Lp.aestronglyMeasurable Tt).aemeasurable
    have hTt_meas : AEMeasurable (Tt : E → E) ((μ : ProbabilityMeasure E) : Measure E) :=
      (Lp.aestronglyMeasurable Tt).aemeasurable
    have hR : Real.sqrt (∫ z, ‖z.2 - z.1‖ ^ 2 ∂γt) = t * ‖ξ₁ - ξ₂‖ := by
      rw [integral_graphPlan hTt_meas (by fun_prop)]
      have hcongr : ∫ x, ‖Tt x - x‖ ^ 2 ∂((μ : ProbabilityMeasure E) : Measure E) =
          t ^ 2 * ‖ξ₁ - ξ₂‖ ^ 2 := by
        calc ∫ x, ‖Tt x - x‖ ^ 2 ∂((μ : ProbabilityMeasure E) : Measure E)
            = ∫ x, t ^ 2 * ‖(ξ₁ - ξ₂) x‖ ^ 2 ∂((μ : ProbabilityMeasure E) : Measure E) :=
                integral_congr_ae (hTt_ae.mono fun x hx ↦ by
                  dsimp only; rw [hx, add_sub_cancel_left, norm_smul, mul_pow,
                    Real.norm_eq_abs, sq_abs])
          _ = t ^ 2 * ‖ξ₁ - ξ₂‖ ^ 2 := by rw [integral_const_mul, ← l2_norm_sq_eq_integral]
      rw [hcongr, ← mul_pow, Real.sqrt_sq (mul_nonneg ht.le (norm_nonneg _))]
    have hR_lt : t * ‖ξ₁ - ξ₂‖ < min δ₁ δ₂ := by
      calc t * ‖ξ₁ - ξ₂‖ ≤ (min δ₁ δ₂ / (2 * (‖ξ₁ - ξ₂‖ + 1))) * (‖ξ₁ - ξ₂‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) ht.le
        _ = min δ₁ δ₂ / 2 := by field_simp
        _ < min δ₁ δ₂ := half_lt_self (lt_min hδ₁ hδ₂)
    have hb1 := (H₁ νt γt hγt (hR.symm ▸ hR_lt.trans_le (min_le_left _ _))).2.2
    have hb2 := (H₂ νt γt hγt (hR.symm ▸ hR_lt.trans_le (min_le_right _ _))).2.2
    rw [hR] at hb1 hb2
    have hI_diff :
        ∫ z, ⟪ξ₁ z.1, z.2 - z.1⟫_ℝ ∂γt - ∫ z, ⟪ξ₂ z.1, z.2 - z.1⟫_ℝ ∂γt = t * ‖ξ₁ - ξ₂‖ ^ 2 := by
      have : IsProbabilityMeasure γt := hγt.isProbabilityMeasure
      have hd := memLp_sub_of_hasFiniteMoment (hγt.fst_eq ▸ μ.hasFiniteMoment)
        (hγt.snd_eq ▸ νt.hasFiniteMoment)
      rw [← hγt.integral_inner_sub hd ξ₁ ξ₂, integral_graphPlan hTt_meas
        (((Lp.aestronglyMeasurable (ξ₁ - ξ₂)).comp_measurePreserving
          hγt.measurePreserving_fst).inner
          (continuous_snd.sub continuous_fst).aestronglyMeasurable)]
      have hcongr : ∫ x, ⟪(ξ₁ - ξ₂) x, Tt x - x⟫_ℝ ∂((μ : ProbabilityMeasure E) : Measure E) =
          ∫ x, t * ‖(ξ₁ - ξ₂) x‖ ^ 2 ∂((μ : ProbabilityMeasure E) : Measure E) :=
        integral_congr_ae (hTt_ae.mono fun x hx ↦ by
          dsimp only; rw [hx, add_sub_cancel_left, real_inner_smul_right,
            real_inner_self_eq_norm_sq])
      rw [hcongr, integral_const_mul, ← l2_norm_sq_eq_integral]
    have htri : t * ‖ξ₁ - ξ₂‖ ^ 2 ≤ ε * (t * ‖ξ₁ - ξ₂‖) := by
      have heq : ∫ z, ⟪ξ₁ z.1, z.2 - z.1⟫_ℝ ∂γt - ∫ z, ⟪ξ₂ z.1, z.2 - z.1⟫_ℝ ∂γt =
          ((F νt).toReal - (F μ).toReal - ∫ z, ⟪ξ₂ z.1, z.2 - z.1⟫_ℝ ∂γt) -
          ((F νt).toReal - (F μ).toReal - ∫ z, ⟪ξ₁ z.1, z.2 - z.1⟫_ℝ ∂γt) := by ring
      have hsub : |((F νt).toReal - (F μ).toReal - ∫ z, ⟪ξ₂ z.1, z.2 - z.1⟫_ℝ ∂γt) -
          ((F νt).toReal - (F μ).toReal - ∫ z, ⟪ξ₁ z.1, z.2 - z.1⟫_ℝ ∂γt)| ≤
          ε * (t * ‖ξ₁ - ξ₂‖) := by
        calc _ ≤ |(F νt).toReal - (F μ).toReal - ∫ z, ⟪ξ₂ z.1, z.2 - z.1⟫_ℝ ∂γt| +
              |(F νt).toReal - (F μ).toReal - ∫ z, ⟪ξ₁ z.1, z.2 - z.1⟫_ℝ ∂γt| := abs_sub _ _
          _ ≤ (ε / 2) * (t * ‖ξ₁ - ξ₂‖) + (ε / 2) * (t * ‖ξ₁ - ξ₂‖) := add_le_add hb2 hb1
          _ = ε * (t * ‖ξ₁ - ξ₂‖) := by ring
      rw [← heq, hI_diff, abs_of_nonneg (mul_nonneg ht.le (sq_nonneg _))] at hsub; exact hsub
    rcases eq_or_lt_of_le (norm_nonneg (ξ₁ - ξ₂)) with hh0 | hhpos
    · rw [← hh0]; exact hε.le
    · exact le_of_mul_le_mul_right (by nlinarith) (mul_pos ht hhpos)
  exact sub_eq_zero.1 (norm_eq_zero.1 hnorm)

private lemma hasTangentWassersteinGradAt_linearComb {F G : WassersteinSpace 2 E → ℝ}
    {μ : WassersteinSpace 2 E} {gF gG : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    (a b : ℝ) (hF : HasTangentWassersteinGradAt (fun ν ↦ (F ν : EReal)) μ gF)
    (hG : HasTangentWassersteinGradAt (fun ν ↦ (G ν : EReal)) μ gG) :
    HasTangentWassersteinGradAt (fun ν ↦ ((a * F ν + b * G ν : ℝ) : EReal)) μ
      (a • gF + b • gG) := by
  refine ⟨hasWassersteinGradAt_iff_littleO.2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _,
    fun ε hε ↦ ?_⟩, Submodule.add_mem _ (Submodule.smul_mem _ a hF.2)
    (Submodule.smul_mem _ b hG.2)⟩
  have hF0 := (hasWassersteinGradAt_iff_littleO.1 hF.1).2.2 (ε / (2 * (|a| + 1))) (by positivity)
  have hG0 := (hasWassersteinGradAt_iff_littleO.1 hG.1).2.2 (ε / (2 * (|b| + 1))) (by positivity)
  filter_upwards [hF0, hG0] with ν ⟨_, _, hFν⟩ ⟨_, _, hGν⟩
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun γ hγ ↦ ?_⟩
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hd := memLp_sub_of_hasFiniteMoment (hγ.fst_eq ▸ μ.hasFiniteMoment)
    (hγ.snd_eq ▸ ν.hasFiniteMoment)
  simp only [EReal.toReal_coe] at hFν hGν ⊢
  rw [hγ.toIsCoupling.integral_inner_smul_add_smul hd gF gG a b]
  have hbound (c : ℝ) {e : ℝ} (he : |e| ≤ ε / (2 * (|c| + 1)) * dist μ ν) :
      |c| * |e| ≤ (ε / 2) * dist μ ν := by
    have hc1 : |c| / (|c| + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    calc |c| * |e| ≤ |c| * (ε / (2 * (|c| + 1)) * dist μ ν) :=
          mul_le_mul_of_nonneg_left he (abs_nonneg c)
      _ = (|c| / (|c| + 1)) * ((ε / 2) * dist μ ν) := by field_simp
      _ ≤ 1 * ((ε / 2) * dist μ ν) :=
          mul_le_mul_of_nonneg_right hc1 (mul_nonneg (half_pos hε).le dist_nonneg)
      _ = (ε / 2) * dist μ ν := one_mul _
  have heq : (a * F ν + b * G ν) - (a * F μ + b * G μ) -
      (a * ∫ z, ⟪gF z.1, z.2 - z.1⟫_ℝ ∂γ + b * ∫ z, ⟪gG z.1, z.2 - z.1⟫_ℝ ∂γ) =
      a * (F ν - F μ - ∫ z, ⟪gF z.1, z.2 - z.1⟫_ℝ ∂γ) +
      b * (G ν - G μ - ∫ z, ⟪gG z.1, z.2 - z.1⟫_ℝ ∂γ) := by ring
  rw [heq]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
  linarith [hbound a (hFν γ hγ), hbound b (hGν γ hγ)]

/-- Linear combination rule `F - c * G` for tangent Wasserstein gradients. -/
theorem HasTangentWassersteinGradAt.sub_mul {F G : WassersteinSpace 2 E → ℝ}
    {μ : WassersteinSpace 2 E} {gF gG : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    (c : ℝ) (hF : HasTangentWassersteinGradAt (fun ν ↦ (F ν : EReal)) μ gF)
    (hG : HasTangentWassersteinGradAt (fun ν ↦ (G ν : EReal)) μ gG) :
    HasTangentWassersteinGradAt (fun ν ↦ ((F ν - c * G ν : ℝ) : EReal)) μ (gF - c • gG) := by
  simpa only [one_mul, neg_mul, one_smul, neg_smul, ← sub_eq_add_neg] using
    hasTangentWassersteinGradAt_linearComb 1 (-c) hF hG

/-- Linear combination rule `c * F - G` for tangent Wasserstein gradients. -/
theorem HasTangentWassersteinGradAt.smul_sub {F G : WassersteinSpace 2 E → ℝ}
    {μ : WassersteinSpace 2 E} {gF gG : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    (c : ℝ) (hF : HasTangentWassersteinGradAt (fun ν ↦ (F ν : EReal)) μ gF)
    (hG : HasTangentWassersteinGradAt (fun ν ↦ (G ν : EReal)) μ gG) :
    HasTangentWassersteinGradAt (fun ν ↦ ((c * F ν - G ν : ℝ) : EReal)) μ (c • gF - gG) := by
  simpa only [neg_mul, one_mul, neg_smul, one_smul, ← sub_eq_add_neg] using
    hasTangentWassersteinGradAt_linearComb c (-1) hF hG

end StrongDiffAndUniqueness

end WassersteinDifferentiability

section PullbackFrechetDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

private lemma sqrt_integral_graphPair_sq {μ : WassersteinSpace 2 E}
    (S T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    Real.sqrt (∫ z, ‖z.2 - z.1‖ ^ 2 ∂(((μ : ProbabilityMeasure E) : Measure E).map
      fun x ↦ (S x, T x))) = ‖T - S‖ := by
  rw [integral_map ((Lp.aestronglyMeasurable S).aemeasurable.prodMk
      (Lp.aestronglyMeasurable T).aemeasurable) (by fun_prop)]
  have hsq : ∫ x, ‖T x - S x‖ ^ 2 ∂((μ : ProbabilityMeasure E) : Measure E) = ‖T - S‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae ((Lp.coeFn_sub T S).mono fun x hx ↦ by
      dsimp only; rw [hx, Pi.sub_apply, real_inner_self_eq_norm_sq])
  rw [hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma toDual_eq_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (v : H) : InnerProductSpace.toDual ℝ H v = innerSL ℝ v := by
  ext w; simp [innerSL_apply_apply]

/-- Near `S`, `F (T_# μ)` remains finite whenever `F` has a tangent Wasserstein gradient at
`S_# μ`. -/
theorem eventually_finite_pullbackFunctional {F : WassersteinSpace 2 E → EReal}
    {μ : WassersteinSpace 2 E} {S : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    {g : Lp E 2 ((pushforwardMeasure μ S : ProbabilityMeasure E) : Measure E)}
    (hg : HasTangentWassersteinGradAt F (pushforwardMeasure μ S) g) :
    ∀ᶠ T in 𝓝 S, F (pushforwardMeasure μ T) ≠ ⊥ ∧ F (pushforwardMeasure μ T) ≠ ⊤ := by
  obtain ⟨δ, hδ, H⟩ := hasWassersteinGradAt_strong_coupling hg 1 one_pos
  filter_upwards [Metric.ball_mem_nhds S hδ] with T hT
  rw [Metric.mem_ball, dist_eq_norm] at hT
  have hR := (sqrt_integral_graphPair_sq S T).symm ▸ hT
  exact ⟨(H (pushforwardMeasure μ T) _ (isCoupling_graphPair μ S T) hR).1,
    (H (pushforwardMeasure μ T) _ (isCoupling_graphPair μ S T) hR).2.1⟩

/-- **Fréchet derivative of the pullback** (`prop:frechet_derivative`): if `F` has tangent
Wasserstein gradient `g` at `S_# μ`, then `T ↦ (F (T_# μ)).toReal` is Fréchet differentiable at
`S` with gradient `g ∘ S = compLp μ S g`. -/
theorem hasFDerivAt_toReal_pullbackFunctional {F : WassersteinSpace 2 E → EReal}
    {μ : WassersteinSpace 2 E} {S : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    {g : Lp E 2 ((pushforwardMeasure μ S : ProbabilityMeasure E) : Measure E)}
    (hg : HasTangentWassersteinGradAt F (pushforwardMeasure μ S) g) :
    HasFDerivAt (fun T ↦ (F (pushforwardMeasure μ T)).toReal) (innerSL ℝ (compLp μ S g)) S := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := hasWassersteinGradAt_strong_coupling hg ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) hδ]
    with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hR := sqrt_integral_graphPair_sq S (S + h); rw [add_sub_cancel_left] at hR
  have hb := (H (pushforwardMeasure μ (S + h)) _ (isCoupling_graphPair μ S (S + h))
    (hR.symm ▸ hh)).2.2
  rw [hR] at hb
  have hin := inner_compLp_eq_integral μ S (S + h) g
  have hinner : ∫ z, ⟪g z.1, z.2 - z.1⟫_ℝ ∂(((μ : ProbabilityMeasure E) : Measure E).map
      fun x ↦ (S x, (S + h) x)) = innerSL ℝ (compLp μ S g) h := by
    rw [← hin.2, ← hin.1, add_sub_cancel_left, innerSL_apply_apply]
  simpa only [Real.norm_eq_abs, hinner] using hb

/-- `HasGradientAt` form of `hasFDerivAt_toReal_pullbackFunctional`. -/
theorem hasGradientAt_toReal_pullbackFunctional {F : WassersteinSpace 2 E → EReal}
    {μ : WassersteinSpace 2 E} {S : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    {g : Lp E 2 ((pushforwardMeasure μ S : ProbabilityMeasure E) : Measure E)}
    (hg : HasTangentWassersteinGradAt F (pushforwardMeasure μ S) g) :
    HasGradientAt (fun T ↦ (F (pushforwardMeasure μ T)).toReal) (compLp μ S g) S :=
  hasGradientAt_iff_hasFDerivAt.2
    (by simpa only [toDual_eq_innerSL] using hasFDerivAt_toReal_pullbackFunctional hg)

/-- `gateauxGrad` form of `hasFDerivAt_toReal_pullbackFunctional`. -/
theorem gateauxGrad_toReal_pullbackFunctional {F : WassersteinSpace 2 E → EReal}
    {μ : WassersteinSpace 2 E} {S : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    {g : Lp E 2 ((pushforwardMeasure μ S : ProbabilityMeasure E) : Measure E)}
    (hg : HasTangentWassersteinGradAt F (pushforwardMeasure μ S) g) :
    gateauxGrad (fun T ↦ (F (pushforwardMeasure μ T)).toReal) S = compLp μ S g :=
  gateauxGrad_eq_of_hasGateauxDerivAt (hasFDerivAt_toReal_pullbackFunctional hg).hasGateauxDerivAt

/-- Fréchet derivative of `pullbackReal F μ` for a real-valued functional `F`. -/
theorem hasFDerivAt_pullbackReal {F : WassersteinSpace 2 E → ℝ} {μ : WassersteinSpace 2 E}
    {S : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    {g : Lp E 2 ((pushforwardMeasure μ S : ProbabilityMeasure E) : Measure E)}
    (hg : HasTangentWassersteinGradAt (fun ν ↦ (F ν : EReal)) (pushforwardMeasure μ S) g) :
    HasFDerivAt (pullbackReal F μ) (innerSL ℝ (compLp μ S g)) S := by
  simpa only [pullbackReal_def, EReal.toReal_coe] using hasFDerivAt_toReal_pullbackFunctional hg

/-- `HasGradientAt` of `pullbackReal F μ` for a real-valued functional `F`. -/
theorem hasGradientAt_pullbackReal {F : WassersteinSpace 2 E → ℝ} {μ : WassersteinSpace 2 E}
    {S : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    {g : Lp E 2 ((pushforwardMeasure μ S : ProbabilityMeasure E) : Measure E)}
    (hg : HasTangentWassersteinGradAt (fun ν ↦ (F ν : EReal)) (pushforwardMeasure μ S) g) :
    HasGradientAt (pullbackReal F μ) (compLp μ S g) S :=
  hasGradientAt_iff_hasFDerivAt.2
    (by simpa only [toDual_eq_innerSL] using hasFDerivAt_pullbackReal hg)

/-- Gâteaux gradient of `pullbackReal F μ` equals `compLp μ S g`. -/
theorem gateauxGrad_pullbackReal {F : WassersteinSpace 2 E → ℝ} {μ : WassersteinSpace 2 E}
    {S : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    {g : Lp E 2 ((pushforwardMeasure μ S : ProbabilityMeasure E) : Measure E)}
    (hg : HasTangentWassersteinGradAt (fun ν ↦ (F ν : EReal)) (pushforwardMeasure μ S) g) :
    gateauxGrad (pullbackReal F μ) S = compLp μ S g :=
  gateauxGrad_eq_of_hasGateauxDerivAt (hasFDerivAt_pullbackReal hg).hasGateauxDerivAt

end PullbackFrechetDerivative

section ConvexityAndRelativeConvexity

section LambdaGeodesic

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- `m`-geodesic convexity on `WassersteinSpace 2 E` (`def:lambda_convex`). -/
def IsLambdaGeodesicConvex (m : ℝ) (F : WassersteinSpace 2 E → EReal) : Prop :=
  TauCeti.GeodesicallyConvex m F

/-- Characterization matching `eq:geod_curve` (`background_wasserstein.tex:171`). -/
theorem isLambdaGeodesicConvex_iff {m : ℝ} {F : WassersteinSpace 2 E → EReal} :
    IsLambdaGeodesicConvex m F ↔
      ∀ ⦃μ₀ μ₁ : WassersteinSpace 2 E⦄, F μ₀ ≠ ⊤ → F μ₁ ≠ ⊤ →
        ∃ γ : ℝ → WassersteinSpace 2 E, IsGeodesicSegment γ μ₀ μ₁ ∧
          ∀ t ∈ Icc (0 : ℝ) 1, F (γ t) ≤
            ((1 - t : ℝ) : EReal) * F μ₀ + (t : EReal) * F μ₁ -
              ((m * (t * (1 - t) / 2) * dist μ₀ μ₁ ^ 2 : ℝ) : EReal) := by
  rw [IsLambdaGeodesicConvex, TauCeti.geodesicallyConvex_def]
  have heq (t : ℝ) (μ₀ μ₁ : WassersteinSpace 2 E) :
      m / 2 * t * (1 - t) * dist μ₀ μ₁ ^ 2 = m * (t * (1 - t) / 2) * dist μ₀ μ₁ ^ 2 := by ring
  exact ⟨fun h _ _ h₀ h₁ ↦ let ⟨γ, hγ, hc⟩ := h h₀ h₁
      ⟨γ, hγ, fun t ht ↦ by simpa only [heq] using (hγ.convexAlong_iff.1 hc) t ht⟩,
    fun h _ _ h₀ h₁ ↦ let ⟨γ, hγ, hc⟩ := h h₀ h₁
      ⟨γ, hγ, hγ.convexAlong_iff.2 fun t ht ↦ by simpa only [heq] using hc t ht⟩⟩

end LambdaGeodesic

section CurveDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Convexity of `F` along `t ↦ ((1 - t) • S + t • T)_# μ` on `[0, 1]` (`equivalence:c1`). -/
def IsConvexAlongCurve (F : WassersteinSpace 2 E → ℝ) (μ : WassersteinSpace 2 E)
    (S T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) : Prop :=
  ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ F (pushforwardMeasure μ ((1 - t) • S + t • T)))

/-- Definitional formula for `IsConvexAlongCurve`. -/
theorem isConvexAlongCurve_def (F : WassersteinSpace 2 E → ℝ) (μ : WassersteinSpace 2 E)
    (S T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    IsConvexAlongCurve F μ S T ↔
      ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ F (pushforwardMeasure μ ((1 - t) • S + t • T))) := Iff.rfl

/-- Three-parameter characterization matching `background_wasserstein.tex` (`c1`). -/
theorem isConvexAlongCurve_iff_forall_mem_Icc {F : WassersteinSpace 2 E → ℝ}
    {μ : WassersteinSpace 2 E} {S T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)} :
    IsConvexAlongCurve F μ S T ↔
      ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        F (pushforwardMeasure μ
          ((1 - t) • ((1 - t₁) • S + t₁ • T) + t • ((1 - t₂) • S + t₂ • T))) ≤
          (1 - t) * F (pushforwardMeasure μ ((1 - t₁) • S + t₁ • T)) +
            t * F (pushforwardMeasure μ ((1 - t₂) • S + t₂ • T)) := by
  have hlin (t₁ t₂ t : ℝ) :
      (1 - t) • ((1 - t₁) • S + t₁ • T) + t • ((1 - t₂) • S + t₂ • T) =
        (1 - ((1 - t) * t₁ + t * t₂)) • S + ((1 - t) * t₁ + t * t₂) • T := by module
  refine ⟨fun hc t₁ ht₁ t₂ ht₂ t ht ↦ ?_,
    fun h ↦ ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩⟩
  · rw [hlin]
    simpa only [smul_eq_mul] using hc.2 ht₁ ht₂ (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  · have ha' : a = 1 - b := by linarith
    have h' := h t₁ ht₁ t₂ ht₂ b ⟨hb, by linarith⟩
    rw [hlin, ← ha'] at h'; simpa only [smul_eq_mul] using h'

end CurveDefs

section RelCurveDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- Relative `α`-convexity of `F` w.r.t. `G` along `t ↦ ((1 - t) • S + t • T)_# μ`
(`def:rel_convexity_smoothness`, `main.tex:214-216`). -/
def IsRelConvexAlongCurve (α : ℝ) (F G : WassersteinSpace 2 E → ℝ) (μ : WassersteinSpace 2 E)
    (S T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    α * gateauxBregmanDiv (pullbackReal G μ) ((1 - s) • S + s • T) ((1 - t) • S + t • T) ≤
      gateauxBregmanDiv (pullbackReal F μ) ((1 - s) • S + s • T) ((1 - t) • S + t • T)

/-- Unfolding `simp` lemma for `IsRelConvexAlongCurve`. -/
@[simp, grind =]
theorem isRelConvexAlongCurve_iff {α : ℝ} {F G : WassersteinSpace 2 E → ℝ}
    {μ : WassersteinSpace 2 E} {S T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)} :
    IsRelConvexAlongCurve α F G μ S T ↔
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        α * gateauxBregmanDiv (pullbackReal G μ) ((1 - s) • S + s • T) ((1 - t) • S + t • T) ≤
          gateauxBregmanDiv (pullbackReal F μ) ((1 - s) • S + s • T) ((1 - t) • S + t • T) :=
  Iff.rfl

/-- Relative `β`-smoothness of `F` w.r.t. `G` along `t ↦ ((1 - t) • S + t • T)_# μ`
(`def:rel_convexity_smoothness`, `main.tex:214-216`). -/
def IsRelSmoothAlongCurve (β : ℝ) (F G : WassersteinSpace 2 E → ℝ) (μ : WassersteinSpace 2 E)
    (S T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    gateauxBregmanDiv (pullbackReal F μ) ((1 - s) • S + s • T) ((1 - t) • S + t • T) ≤
      β * gateauxBregmanDiv (pullbackReal G μ) ((1 - s) • S + s • T) ((1 - t) • S + t • T)

/-- Unfolding `simp` lemma for `IsRelSmoothAlongCurve`. -/
@[simp, grind =]
theorem isRelSmoothAlongCurve_iff {β : ℝ} {F G : WassersteinSpace 2 E → ℝ}
    {μ : WassersteinSpace 2 E} {S T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)} :
    IsRelSmoothAlongCurve β F G μ S T ↔
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        gateauxBregmanDiv (pullbackReal F μ) ((1 - s) • S + s • T) ((1 - t) • S + t • T) ≤
          β * gateauxBregmanDiv (pullbackReal G μ) ((1 - s) • S + s • T) ((1 - t) • S + t • T) :=
  Iff.rfl

end RelCurveDefs

section CurveConvexityEquiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

private lemma hasDerivAt_pullbackReal_line {F : WassersteinSpace 2 E → ℝ}
    {μ : WassersteinSpace 2 E} {S T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    {g : (t : ℝ) → Lp E 2 ((pushforwardMeasure μ ((1 - t) • S + t • T) : ProbabilityMeasure E) :
      Measure E)}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1,
      HasTangentWassersteinGradAt (fun ν ↦ (F ν : EReal))
        (pushforwardMeasure μ ((1 - t) • S + t • T)) (g t))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ F (pushforwardMeasure μ ((1 - s) • S + s • T)))
      ⟪compLp μ ((1 - t) • S + t • T) (g t), T - S⟫_ℝ t := by
  have hline : HasDerivAt (fun s : ℝ ↦ (1 - s) • S + s • T) (T - S) t := by
    simpa only [id_eq, one_smul, show ∀ s : ℝ, S + s • (T - S) = (1 - s) • S + s • T by
      intro s; module] using ((hasDerivAt_id t).smul_const (T - S)).const_add S
  simpa only [Function.comp_def, pullbackReal, innerSL_apply_apply] using
    (hasFDerivAt_pullbackReal (hg t ht)).comp_hasDerivAt t hline

omit [FiniteDimensional ℝ E] in
private lemma monotoneOn_curve_grad {μ : WassersteinSpace 2 E}
    {S T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    {g : (t : ℝ) → Lp E 2 ((pushforwardMeasure μ ((1 - t) • S + t • T) : ProbabilityMeasure E) :
      Measure E)}
    (h : ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
      0 ≤ ⟪compLp μ ((1 - t₂) • S + t₂ • T) (g t₂) -
        compLp μ ((1 - t₁) • S + t₁ • T) (g t₁),
        ((1 - t₂) • S + t₂ • T) - ((1 - t₁) • S + t₁ • T)⟫_ℝ) :
    MonotoneOn (fun t ↦ ⟪compLp μ ((1 - t) • S + t • T) (g t), T - S⟫_ℝ) (Icc (0 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have hsub : ((1 - t₂) • S + t₂ • T) - ((1 - t₁) • S + t₁ • T) = (t₂ - t₁) • (T - S) := by
      module
    have h3 := h t₁ ht₁ t₂ ht₂
    rw [hsub, real_inner_smul_right, inner_sub_left] at h3
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h3 (sub_pos.2 hlt))

/-- First-order equivalence `(c1) ↔ (c2) ↔ (c3)` along `t ↦ ((1 - t) • S + t • T)_# μ`. -/
theorem tfae_convexAlongCurve_firstOrder {F : WassersteinSpace 2 E → ℝ}
    {μ : WassersteinSpace 2 E} {S T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    {g : (t : ℝ) → Lp E 2 ((pushforwardMeasure μ ((1 - t) • S + t • T) : ProbabilityMeasure E) :
      Measure E)}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1,
      HasTangentWassersteinGradAt (fun ν ↦ (F ν : EReal))
        (pushforwardMeasure μ ((1 - t) • S + t • T)) (g t)) :
    List.TFAE
      [ IsConvexAlongCurve F μ S T
      , ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
          0 ≤ gateauxBregmanDiv (pullbackReal F μ) ((1 - t₂) • S + t₂ • T)
            ((1 - t₁) • S + t₁ • T)
      , ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
          0 ≤ ⟪compLp μ ((1 - t₂) • S + t₂ • T) (g t₂) -
            compLp μ ((1 - t₁) • S + t₁ • T) (g t₁),
            ((1 - t₂) • S + t₂ • T) - ((1 - t₁) • S + t₁ • T)⟫_ℝ ] := by
  let φ : ℝ → ℝ := fun t ↦ F (pushforwardMeasure μ ((1 - t) • S + t • T))
  let φ' : ℝ → ℝ := fun t ↦ ⟪compLp μ ((1 - t) • S + t • T) (g t), T - S⟫_ℝ
  have hderiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := hasDerivAt_pullbackReal_line hg ht
  have hsub (t₁ t₂ : ℝ) :
      ((1 - t₂) • S + t₂ • T) - ((1 - t₁) • S + t₁ • T) = (t₂ - t₁) • (T - S) := by module
  have hbreg (t₁ : ℝ) (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (t₂ : ℝ) :
      gateauxBregmanDiv (pullbackReal F μ) ((1 - t₂) • S + t₂ • T) ((1 - t₁) • S + t₁ • T) =
        φ t₂ - φ t₁ - (t₂ - t₁) * φ' t₁ := by
    rw [gateauxBregmanDiv_def, pullbackReal, pullbackReal, gateauxGrad_pullbackReal (hg t₁ ht₁),
      hsub, real_inner_smul_right]
  tfae_have 1 → 2 := fun hconv t₁ ht₁ t₂ ht₂ ↦ by
    rw [hbreg t₁ ht₁ t₂]
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · have hs := hconv.le_slope_of_hasDerivAt ht₁ ht₂ hlt (hderiv t₁ ht₁)
      rw [slope_def_field, le_div_iff₀ (sub_pos.2 hlt)] at hs; linarith
    · simp
    · have hs := hconv.slope_le_of_hasDerivAt ht₂ ht₁ hgt (hderiv t₁ ht₁)
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 hgt)] at hs; linarith
  tfae_have 2 → 3 := fun h t₁ ht₁ t₂ ht₂ ↦ by
    have hsym := gateauxBregmanDiv_add_symm (pullbackReal F μ) ((1 - t₂) • S + t₂ • T)
      ((1 - t₁) • S + t₁ • T)
    rw [gateauxGrad_pullbackReal (hg t₂ ht₂), gateauxGrad_pullbackReal (hg t₁ ht₁)] at hsym
    linarith [h t₁ ht₁ t₂ ht₂, h t₂ ht₂ t₁ ht₁]
  tfae_have 3 → 1 := fun h ↦ by
    refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 1)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t₁ ht₁ t₂ ht₂ hle
    rw [(hderiv t₁ (interior_subset ht₁)).deriv, (hderiv t₂ (interior_subset ht₂)).deriv]
    exact monotoneOn_curve_grad h (interior_subset ht₁) (interior_subset ht₂) hle
  tfae_finish

/-- **Equivalences of convexity along a curve** (`prop:equivalences_w_convex`,
`background_wasserstein.tex:180-196`): 4-way TFAE equivalence of `(c1)`–`(c4)`. -/
theorem tfae_convexAlongCurve {F : WassersteinSpace 2 E → ℝ} {μ : WassersteinSpace 2 E}
    {S T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    {g : (t : ℝ) → Lp E 2 ((pushforwardMeasure μ ((1 - t) • S + t • T) : ProbabilityMeasure E) :
      Measure E)}
    {φ'' : ℝ → ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1,
      HasTangentWassersteinGradAt (fun ν ↦ (F ν : EReal))
        (pushforwardMeasure μ ((1 - t) • S + t • T)) (g t))
    (hφ'' : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ ⟪compLp μ ((1 - s) • S + s • T) (g s), T - S⟫_ℝ)
        (φ'' t) (Icc (0 : ℝ) 1) t) :
    List.TFAE
      [ IsConvexAlongCurve F μ S T
      , ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
          0 ≤ gateauxBregmanDiv (pullbackReal F μ) ((1 - t₂) • S + t₂ • T)
            ((1 - t₁) • S + t₁ • T)
      , ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
          0 ≤ ⟪compLp μ ((1 - t₂) • S + t₂ • T) (g t₂) -
            compLp μ ((1 - t₁) • S + t₁ • T) (g t₁),
            ((1 - t₂) • S + t₂ • T) - ((1 - t₁) • S + t₁ • T)⟫_ℝ
      , ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ φ'' s ] := by
  have h123 := tfae_convexAlongCurve_firstOrder hg
  have hderiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := hasDerivAt_pullbackReal_line hg ht
  tfae_have 1 ↔ 2 := h123.out 1 2
  tfae_have 2 ↔ 3 := h123.out 2 3
  tfae_have 3 → 4 := fun h3 s hs ↦ by
    have hmono := monotoneOn_curve_grad h3
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · have hmem : Icc (0 : ℝ) 1 \ {1} ∈ 𝓝[<] (1 : ℝ) :=
        mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun x hx ↦ ⟨Ioo_subset_Icc_self hx, hx.2.ne⟩
      refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.1 (hφ'' 1 hs)).mono_left
        (nhdsWithin_le_iff.2 hmem)) ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
      rw [slope_def_field]
      exact div_nonneg_of_nonpos (sub_nonpos.2 (hmono (Ioo_subset_Icc_self hx) hs hx.2.le))
        (sub_nonpos.2 hx.2.le)
    · have hmem : Icc (0 : ℝ) 1 \ {s} ∈ 𝓝[>] s :=
        mem_of_superset (Ioo_mem_nhdsGT hs_lt) fun x hx ↦
          ⟨⟨hs.1.trans hx.1.le, hx.2.le⟩, hx.1.ne'⟩
      refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.1 (hφ'' s hs)).mono_left
        (nhdsWithin_le_iff.2 hmem)) ?_
      filter_upwards [Ioo_mem_nhdsGT hs_lt] with x hx
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.2 (hmono hs ⟨hs.1.trans hx.1.le, hx.2.le⟩ hx.1.le))
        (sub_nonneg.2 hx.1.le)
  tfae_have 4 → 1 := fun h4 ↦ convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc (0 : ℝ) 1)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ (hφ'' t (interior_subset ht)).mono interior_subset)
    (fun t ht ↦ h4 t (interior_subset ht))
  tfae_finish

/-- **Relative convexity equivalence along a curve** (`prop:relative_convexity_wasserstein`,
`background_wasserstein.tex:220-226`): `F` is `α`-convex relative to `G` along
`t ↦ ((1 - t) • S + t • T)_# μ` iff `F - α * G` is convex along that curve. -/
theorem isRelConvexAlongCurve_iff_convexAlongCurve_sub {α : ℝ}
    {F G : WassersteinSpace 2 E → ℝ} {μ : WassersteinSpace 2 E}
    {S T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    {gF gG : (t : ℝ) → Lp E 2 ((pushforwardMeasure μ ((1 - t) • S + t • T) :
      ProbabilityMeasure E) : Measure E)}
    (hF : ∀ t ∈ Icc (0 : ℝ) 1,
      HasTangentWassersteinGradAt (fun ν ↦ (F ν : EReal))
        (pushforwardMeasure μ ((1 - t) • S + t • T)) (gF t))
    (hG : ∀ t ∈ Icc (0 : ℝ) 1,
      HasTangentWassersteinGradAt (fun ν ↦ (G ν : EReal))
        (pushforwardMeasure μ ((1 - t) • S + t • T)) (gG t)) :
    IsRelConvexAlongCurve α F G μ S T ↔
      IsConvexAlongCurve (fun ν ↦ F ν - α * G ν) μ S T := by
  have h12 : IsConvexAlongCurve (fun ν ↦ F ν - α * G ν) μ S T ↔
      ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
        0 ≤ gateauxBregmanDiv (pullbackReal (fun ν ↦ F ν - α * G ν) μ)
          ((1 - t₂) • S + t₂ • T) ((1 - t₁) • S + t₁ • T) :=
    (tfae_convexAlongCurve_firstOrder (F := fun ν ↦ F ν - α * G ν)
      fun t ht ↦ HasTangentWassersteinGradAt.sub_mul α (hF t ht) (hG t ht)).out 1 2
  rw [h12, isRelConvexAlongCurve_iff]
  have hpb : pullbackReal (fun ν ↦ F ν - α * G ν) μ =
      fun U ↦ pullbackReal F μ U - α * pullbackReal G μ U := funext fun _ ↦ rfl
  have hdiv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) :
      gateauxBregmanDiv (pullbackReal (fun ν ↦ F ν - α * G ν) μ)
        ((1 - t) • S + t • T) ((1 - s) • S + s • T) =
        gateauxBregmanDiv (pullbackReal F μ) ((1 - t) • S + t • T) ((1 - s) • S + s • T) -
          α * gateauxBregmanDiv (pullbackReal G μ)
            ((1 - t) • S + t • T) ((1 - s) • S + s • T) := by
    rw [hpb]
    exact gateauxBregmanDiv_sub_mul_right α
      (hasFDerivAt_pullbackReal (hG s hs)).hasGateauxDerivAt.gateauxDifferentiableAt
      (hasFDerivAt_pullbackReal (hF s hs)).hasGateauxDerivAt.gateauxDifferentiableAt
      ((1 - t) • S + t • T)
  exact ⟨fun h t₁ ht₁ t₂ ht₂ ↦ by rw [hdiv t₁ ht₁ t₂]; linarith [h t₂ ht₂ t₁ ht₁],
    fun h s hs t ht ↦ by have h' := h t ht s hs; rw [hdiv t ht s] at h'; linarith⟩

/-- **Relative smoothness equivalence along a curve** (`prop:relative_convexity_wasserstein`,
`background_wasserstein.tex:220-226`): `F` is `β`-smooth relative to `G` along
`t ↦ ((1 - t) • S + t • T)_# μ` iff `β * G - F` is convex along that curve. -/
theorem isRelSmoothAlongCurve_iff_convexAlongCurve_sub {β : ℝ}
    {F G : WassersteinSpace 2 E → ℝ} {μ : WassersteinSpace 2 E}
    {S T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    {gF gG : (t : ℝ) → Lp E 2 ((pushforwardMeasure μ ((1 - t) • S + t • T) :
      ProbabilityMeasure E) : Measure E)}
    (hF : ∀ t ∈ Icc (0 : ℝ) 1,
      HasTangentWassersteinGradAt (fun ν ↦ (F ν : EReal))
        (pushforwardMeasure μ ((1 - t) • S + t • T)) (gF t))
    (hG : ∀ t ∈ Icc (0 : ℝ) 1,
      HasTangentWassersteinGradAt (fun ν ↦ (G ν : EReal))
        (pushforwardMeasure μ ((1 - t) • S + t • T)) (gG t)) :
    IsRelSmoothAlongCurve β F G μ S T ↔
      IsConvexAlongCurve (fun ν ↦ β * G ν - F ν) μ S T := by
  have h12 : IsConvexAlongCurve (fun ν ↦ β * G ν - F ν) μ S T ↔
      ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
        0 ≤ gateauxBregmanDiv (pullbackReal (fun ν ↦ β * G ν - F ν) μ)
          ((1 - t₂) • S + t₂ • T) ((1 - t₁) • S + t₁ • T) :=
    (tfae_convexAlongCurve_firstOrder (F := fun ν ↦ β * G ν - F ν)
      fun t ht ↦ HasTangentWassersteinGradAt.smul_sub β (hG t ht) (hF t ht)).out 1 2
  rw [h12, isRelSmoothAlongCurve_iff]
  have hpb : pullbackReal (fun ν ↦ β * G ν - F ν) μ =
      fun U ↦ β * pullbackReal G μ U - pullbackReal F μ U := funext fun _ ↦ rfl
  have hdiv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) :
      gateauxBregmanDiv (pullbackReal (fun ν ↦ β * G ν - F ν) μ)
        ((1 - t) • S + t • T) ((1 - s) • S + s • T) =
        β * gateauxBregmanDiv (pullbackReal G μ) ((1 - t) • S + t • T) ((1 - s) • S + s • T) -
          gateauxBregmanDiv (pullbackReal F μ) ((1 - t) • S + t • T) ((1 - s) • S + s • T) := by
    rw [hpb]
    exact gateauxBregmanDiv_sub_mul β
      (hasFDerivAt_pullbackReal (hG s hs)).hasGateauxDerivAt.gateauxDifferentiableAt
      (hasFDerivAt_pullbackReal (hF s hs)).hasGateauxDerivAt.gateauxDifferentiableAt
      ((1 - t) • S + t • T)
  exact ⟨fun h t₁ ht₁ t₂ ht₂ ↦ by rw [hdiv t₁ ht₁ t₂]; linarith [h t₂ ht₂ t₁ ht₁],
    fun h s hs t ht ↦ by have h' := h t ht s hs; rw [hdiv t ht s] at h'; linarith⟩

end CurveConvexityEquiv

end ConvexityAndRelativeConvexity

end Papers.arxiv_2406_08938
