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

public import Papers.arxiv_2406_08938.BregmanL2
public import Papers.arxiv_2406_08938.WassersteinCalculus
public import Papers.arxiv_2406_08938.WassersteinDistGrad
public import TauCeti.MeasureTheory.OptimalTransport.Brenier

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Explicit Wasserstein Bregman Divergences and Interaction Mirror Descent

Explicit Bregman divergence formulas and relative convexity/smoothness lifting on $L^2(\mu)$ for
potential energies (`lemma:d_v`, `prop:convexity_V`), interaction energies (`lemma:d_w`,
`prop:convexity_W`), and squared Wasserstein-2 distance (`lemma:bregman_w2`), together with the
first-order update characterization for interaction-energy mirror descent (`eq:md_interaction`,
`eq:md_interaction_bis`).

## Main declarations

* `Papers.«arxiv-2406.08938».gateauxBregmanDiv_integral_potential`,
  `Papers.«arxiv-2406.08938».isRelConvexOn_integral_potential`,
  `Papers.«arxiv-2406.08938».isRelSmoothOn_integral_potential`: `lemma:d_v` and
  `prop:convexity_V`.
* `Papers.«arxiv-2406.08938».gateauxBregmanDiv_integral_interaction`,
  `Papers.«arxiv-2406.08938».isRelConvexOn_integral_interaction`,
  `Papers.«arxiv-2406.08938».isRelSmoothOn_integral_interaction`: `lemma:d_w` and
  `prop:convexity_W`.
* `Papers.«arxiv-2406.08938».md_interaction_step_iff`,
  `Papers.«arxiv-2406.08938».md_interaction_half_norm_sq_iff`: first-order updates for
  interaction-energy mirror descent (`eq:md_interaction`, `eq:md_interaction_bis`).
* `Papers.«arxiv-2406.08938».gateauxBregmanDiv_half_wassersteinDist_sq`,
  `Papers.«arxiv-2406.08938».exists_gateauxBregmanDiv_half_wassersteinDist_sq`: Bregman divergence
  of $\frac{1}{2}W_2^2(\cdot, \rho)$ (`lemma:bregman_w2`).

## Source correspondence

Read against `arXiv:2406.08938`:
* `appendix/mirror_descent.tex` (`\label{eq:md_interaction}`, `\label{eq:md_interaction_bis}`,
  L140–158): `md_interaction_step_iff`, `md_interaction_half_norm_sq_iff`.
* `appendix/relative_convexity.tex` (`\label{prop:convexity_V}`, `\label{prop:convexity_W}`):
  `isRelConvexOn_integral_potential`, `isRelSmoothOn_integral_potential`,
  `isRelConvexOn_integral_interaction`, `isRelSmoothOn_integral_interaction`.
* `appendix/add_results.tex` (`\label{lemma:d_v}`, `\label{lemma:d_w}`,
  `\label{lemma:bregman_w2}`, L101–170): `gateauxBregmanDiv_integral_potential`,
  `gateauxBregmanDiv_integral_interaction`, `gateauxBregmanDiv_half_wassersteinDist_sq`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti Topology
open scoped ENNReal Gradient InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2406_08938

section BregmanDivergenceFormulas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [CompleteSpace E]

omit [MeasurableSpace E] [CompleteSpace E] in
private lemma memLp_integrable_inner_prod {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ := by
  have hf2 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hg2 := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  refine (hf2.add hg2).mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [abs_real_inner_le_norm (f x) (g x), sq_nonneg (‖f x‖ - ‖g x‖)]

/-- **Bregman divergence of potential energy** (`lemma:d_v`, `appendix/add_results.tex:101–115`):
`D_{φ_μ^V}(T, S) = ∫ D_V(T x, S x) dμ(x)`. -/
theorem gateauxBregmanDiv_integral_potential {μ : Measure E}
    {V : E → ℝ} (hV_diff : Differentiable ℝ V) (T S : Lp E 2 μ)
    (hVT : Integrable (fun x ↦ V (T x)) μ) (hVS : Integrable (fun x ↦ V (S x)) μ)
    (hgradS : MemLp (fun x ↦ gradient V (S x)) 2 μ)
    (hgrad_eq : gateauxGrad (fun R : Lp E 2 μ ↦ ∫ x, V (R x) ∂μ) S =
      hgradS.toLp (fun x ↦ gradient V (S x))) :
    gateauxBregmanDiv (fun R : Lp E 2 μ ↦ ∫ x, V (R x) ∂μ) T S =
      ∫ x, gateauxBregmanDiv V (T x) (S x) ∂μ := by
  have hint_inner : ⟪hgradS.toLp (fun x ↦ gradient V (S x)), T - S⟫_ℝ =
      ∫ x, ⟪gradient V (S x), T x - S x⟫_ℝ ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hgradS.coeFn_toLp, Lp.coeFn_sub T S] with x hx1 hx2
    rw [hx1, hx2, Pi.sub_apply]
  have hdiff_mem : MemLp (fun x ↦ T x - S x) 2 μ := (Lp.memLp T).sub (Lp.memLp S)
  have hint_all : (∫ x, V (T x) ∂μ) - (∫ x, V (S x) ∂μ) -
      ∫ x, ⟪gradient V (S x), T x - S x⟫_ℝ ∂μ =
      ∫ x, (V (T x) - V (S x) - ⟪gradient V (S x), T x - S x⟫_ℝ) ∂μ := by
    have hs1 := (integral_sub hVT hVS).symm
    have hs2 := (integral_sub (hVT.sub hVS) (memLp_integrable_inner_prod hgradS hdiff_mem)).symm
    dsimp only [Pi.sub_apply] at hs1 hs2
    rw [hs1, hs2]
  rw [gateauxBregmanDiv_def, hgrad_eq, hint_inner, hint_all]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [gateauxBregmanDiv_def, gateauxGrad_eq_gradient hV_diff.differentiableAt]

/-- **Relative convexity lifting for potential energies** (`prop:convexity_V`,
`appendix/relative_convexity.tex:156–175`): `V` `α`-convex relative to `U` implies `φ_μ^V`
`α`-convex relative to `φ_μ^U`. -/
theorem isRelConvexOn_integral_potential {μ : Measure E}
    {V U : E → ℝ} {α : ℝ} (hV_diff : Differentiable ℝ V) (hU_diff : Differentiable ℝ U)
    (hrel : ∀ x y : E, α * gateauxBregmanDiv U x y ≤ gateauxBregmanDiv V x y)
    (hV_int : ∀ R : Lp E 2 μ, Integrable (fun x ↦ V (R x)) μ)
    (hU_int : ∀ R : Lp E 2 μ, Integrable (fun x ↦ U (R x)) μ)
    (hV_grad : ∀ R : Lp E 2 μ, ∃ g : MemLp (fun x ↦ gradient V (R x)) 2 μ,
      gateauxGrad (fun Q : Lp E 2 μ ↦ ∫ x, V (Q x) ∂μ) R = g.toLp _)
    (hU_grad : ∀ R : Lp E 2 μ, ∃ g : MemLp (fun x ↦ gradient U (R x)) 2 μ,
      gateauxGrad (fun Q : Lp E 2 μ ↦ ∫ x, U (Q x) ∂μ) R = g.toLp _) :
    IsRelConvexOn Set.univ α
      (fun R : Lp E 2 μ ↦ ∫ x, U (R x) ∂μ) (fun R : Lp E 2 μ ↦ ∫ x, V (R x) ∂μ) := by
  intro T _ S _
  obtain ⟨gV, hgV⟩ := hV_grad S
  obtain ⟨gU, hgU⟩ := hU_grad S
  rw [gateauxBregmanDiv_integral_potential hV_diff T S (hV_int T) (hV_int S) gV hgV,
    gateauxBregmanDiv_integral_potential hU_diff T S (hU_int T) (hU_int S) gU hgU,
    ← integral_const_mul]
  have hdiff_mem : MemLp (fun x ↦ T x - S x) 2 μ := (Lp.memLp T).sub (Lp.memLp S)
  have hU_breg : Integrable (fun x ↦ gateauxBregmanDiv U (T x) (S x)) μ := by
    have heq : (fun x ↦ gateauxBregmanDiv U (T x) (S x)) =
        fun x ↦ U (T x) - U (S x) - ⟪gradient U (S x), T x - S x⟫_ℝ := funext fun x ↦ by
      rw [gateauxBregmanDiv_def, gateauxGrad_eq_gradient hU_diff.differentiableAt]
    rw [heq]
    exact ((hU_int T).sub (hU_int S)).sub (memLp_integrable_inner_prod gU hdiff_mem)
  have hV_breg : Integrable (fun x ↦ gateauxBregmanDiv V (T x) (S x)) μ := by
    have heq : (fun x ↦ gateauxBregmanDiv V (T x) (S x)) =
        fun x ↦ V (T x) - V (S x) - ⟪gradient V (S x), T x - S x⟫_ℝ := funext fun x ↦ by
      rw [gateauxBregmanDiv_def, gateauxGrad_eq_gradient hV_diff.differentiableAt]
    rw [heq]
    exact ((hV_int T).sub (hV_int S)).sub (memLp_integrable_inner_prod gV hdiff_mem)
  exact integral_mono (hU_breg.const_mul α) hV_breg fun x ↦ hrel (T x) (S x)

/-- **Relative smoothness lifting for potential energies** (`prop:convexity_V`,
`appendix/relative_convexity.tex:156–175`): `V` `β`-smooth relative to `U` implies `φ_μ^V`
`β`-smooth relative to `φ_μ^U`. -/
theorem isRelSmoothOn_integral_potential {μ : Measure E}
    {V U : E → ℝ} {β : ℝ} (hV_diff : Differentiable ℝ V) (hU_diff : Differentiable ℝ U)
    (hrel : ∀ x y : E, gateauxBregmanDiv V x y ≤ β * gateauxBregmanDiv U x y)
    (hV_int : ∀ R : Lp E 2 μ, Integrable (fun x ↦ V (R x)) μ)
    (hU_int : ∀ R : Lp E 2 μ, Integrable (fun x ↦ U (R x)) μ)
    (hV_grad : ∀ R : Lp E 2 μ, ∃ g : MemLp (fun x ↦ gradient V (R x)) 2 μ,
      gateauxGrad (fun Q : Lp E 2 μ ↦ ∫ x, V (Q x) ∂μ) R = g.toLp _)
    (hU_grad : ∀ R : Lp E 2 μ, ∃ g : MemLp (fun x ↦ gradient U (R x)) 2 μ,
      gateauxGrad (fun Q : Lp E 2 μ ↦ ∫ x, U (Q x) ∂μ) R = g.toLp _) :
    IsRelSmoothOn Set.univ β
      (fun R : Lp E 2 μ ↦ ∫ x, U (R x) ∂μ) (fun R : Lp E 2 μ ↦ ∫ x, V (R x) ∂μ) := by
  intro T _ S _
  obtain ⟨gV, hgV⟩ := hV_grad S
  obtain ⟨gU, hgU⟩ := hU_grad S
  rw [gateauxBregmanDiv_integral_potential hV_diff T S (hV_int T) (hV_int S) gV hgV,
    gateauxBregmanDiv_integral_potential hU_diff T S (hU_int T) (hU_int S) gU hgU,
    ← integral_const_mul]
  have hdiff_mem : MemLp (fun x ↦ T x - S x) 2 μ := (Lp.memLp T).sub (Lp.memLp S)
  have hU_breg : Integrable (fun x ↦ gateauxBregmanDiv U (T x) (S x)) μ := by
    have heq : (fun x ↦ gateauxBregmanDiv U (T x) (S x)) =
        fun x ↦ U (T x) - U (S x) - ⟪gradient U (S x), T x - S x⟫_ℝ := funext fun x ↦ by
      rw [gateauxBregmanDiv_def, gateauxGrad_eq_gradient hU_diff.differentiableAt]
    rw [heq]
    exact ((hU_int T).sub (hU_int S)).sub (memLp_integrable_inner_prod gU hdiff_mem)
  have hV_breg : Integrable (fun x ↦ gateauxBregmanDiv V (T x) (S x)) μ := by
    have heq : (fun x ↦ gateauxBregmanDiv V (T x) (S x)) =
        fun x ↦ V (T x) - V (S x) - ⟪gradient V (S x), T x - S x⟫_ℝ := funext fun x ↦ by
      rw [gateauxBregmanDiv_def, gateauxGrad_eq_gradient hV_diff.differentiableAt]
    rw [heq]
    exact ((hV_int T).sub (hV_int S)).sub (memLp_integrable_inner_prod gV hdiff_mem)
  exact integral_mono hV_breg (hU_breg.const_mul β) fun x ↦ hrel (T x) (S x)

/-- **Bregman divergence of interaction energy** (`lemma:d_w`, `appendix/add_results.tex:119–147`):
for `W` even (`W (-z) = W z`) and differentiable,
`D_{φ_μ^W}(T, S) = (1 / 2) * ∬ D_W(T x - T x', S x - S x') dμ(x) dμ(x')`. -/
theorem gateauxBregmanDiv_integral_interaction {μ : Measure E} [IsProbabilityMeasure μ]
    {W : E → ℝ} (hW_even : ∀ z : E, W (-z) = W z) (hW_diff : Differentiable ℝ W)
    (T S : Lp E 2 μ)
    (hWT : Integrable (fun p : E × E ↦ W (T p.1 - T p.2)) (μ.prod μ))
    (hWS : Integrable (fun p : E × E ↦ W (S p.1 - S p.2)) (μ.prod μ))
    (hslice : ∀ x : E, Integrable (fun y ↦ gradient W (S x - S y)) μ)
    (hprod_int : Integrable (fun p : E × E ↦ ⟪gradient W (S p.1 - S p.2), T p.1 - S p.1⟫_ℝ)
      (μ.prod μ))
    (hgradS : MemLp (fun x ↦ ∫ y, gradient W (S x - S y) ∂μ) 2 μ)
    (hgrad_eq : gateauxGrad (fun R : Lp E 2 μ ↦
        (1 / 2 : ℝ) * ∫ p : E × E, W (R p.1 - R p.2) ∂(μ.prod μ)) S =
      hgradS.toLp (fun x ↦ ∫ y, gradient W (S x - S y) ∂μ)) :
    gateauxBregmanDiv (fun R : Lp E 2 μ ↦
        (1 / 2 : ℝ) * ∫ p : E × E, W (R p.1 - R p.2) ∂(μ.prod μ)) T S =
      (1 / 2 : ℝ) * ∫ p : E × E,
        gateauxBregmanDiv W (T p.1 - T p.2) (S p.1 - S p.2) ∂(μ.prod μ) := by
  have hodd : ∀ z : E, gradient W (-z) = -gradient W z := fun z ↦ by
    have hcomp := (hW_diff (-z)).hasFDerivAt.comp z (hasFDerivAt_id z).neg
    have hf1 : HasFDerivAt (fun w ↦ W (-w)) (-(fderiv ℝ W (-z))) z := by
      refine hcomp.congr_fderiv ?_
      ext v; simp
    have hf2 : HasFDerivAt W (fderiv ℝ W z) z := (hW_diff z).hasFDerivAt
    rw [funext hW_even] at hf1
    have hfeq : fderiv ℝ W z = -(fderiv ℝ W (-z)) := hf2.unique hf1
    rw [gradient, gradient, hfeq, map_neg, neg_neg]
  have hinner1 : ⟪hgradS.toLp (fun x ↦ ∫ y, gradient W (S x - S y) ∂μ), T - S⟫_ℝ =
      ∫ p : E × E, ⟪gradient W (S p.1 - S p.2), T p.1 - S p.1⟫_ℝ ∂(μ.prod μ) := by
    rw [L2.inner_def, integral_prod _ hprod_int]
    refine integral_congr_ae ?_
    filter_upwards [hgradS.coeFn_toLp, Lp.coeFn_sub T S] with x hx1 hx2
    rw [hx1, hx2, Pi.sub_apply, real_inner_comm]
    have hc := ((innerSL ℝ (T x - S x)).integral_comp_comm (hslice x)).symm
    simpa only [innerSL_apply_apply, real_inner_comm (T x - S x)] using hc
  have hhae : (fun p : E × E ↦ -⟪gradient W (S p.1 - S p.2), T p.2 - S p.2⟫_ℝ) =
      fun p : E × E ↦
        ⟪gradient W (S (MeasurableEquiv.prodComm p).1 - S (MeasurableEquiv.prodComm p).2),
          T (MeasurableEquiv.prodComm p).1 - S (MeasurableEquiv.prodComm p).1⟫_ℝ :=
    funext fun p ↦ by
      simp only [MeasurableEquiv.prodComm, MeasurableEquiv.coe_mk, Equiv.prodComm_apply,
        Prod.fst_swap, Prod.snd_swap,
        show S p.2 - S p.1 = -(S p.1 - S p.2) by abel, hodd, inner_neg_left]
  have hmp_swap : MeasurePreserving (MeasurableEquiv.prodComm : E × E ≃ᵐ E × E)
      (μ.prod μ) (μ.prod μ) := Measure.measurePreserving_swap
  have hprod_int2 : Integrable (fun p : E × E ↦ -⟪gradient W (S p.1 - S p.2), T p.2 - S p.2⟫_ℝ)
      (μ.prod μ) := by
    rw [hhae]
    exact hmp_swap.integrable_comp_of_integrable hprod_int
  have hswap : ∫ p : E × E, -⟪gradient W (S p.1 - S p.2), T p.2 - S p.2⟫_ℝ ∂(μ.prod μ) =
      ∫ p : E × E, ⟪gradient W (S p.1 - S p.2), T p.1 - S p.1⟫_ℝ ∂(μ.prod μ) := by
    rw [hhae]
    exact hmp_swap.integral_comp'
      (fun p : E × E ↦ ⟪gradient W (S p.1 - S p.2), T p.1 - S p.1⟫_ℝ)
  have hpt : (fun p : E × E ↦ ⟪gradient W (S p.1 - S p.2), T p.1 - S p.1⟫_ℝ +
      -⟪gradient W (S p.1 - S p.2), T p.2 - S p.2⟫_ℝ) =
      fun p : E × E ↦ ⟪gradient W (S p.1 - S p.2), (T p.1 - T p.2) - (S p.1 - S p.2)⟫_ℝ :=
    funext fun p ↦ by
      rw [← sub_eq_add_neg, ← inner_sub_right]
      congr 1; abel
  have hsymm_inner : ⟪hgradS.toLp (fun x ↦ ∫ y, gradient W (S x - S y) ∂μ), T - S⟫_ℝ =
      (1 / 2 : ℝ) * ∫ p : E × E,
        ⟪gradient W (S p.1 - S p.2), (T p.1 - T p.2) - (S p.1 - S p.2)⟫_ℝ ∂(μ.prod μ) := by
    have hadd := integral_add hprod_int hprod_int2
    change ∫ p : E × E, (⟪gradient W (S p.1 - S p.2), T p.1 - S p.1⟫_ℝ +
      -⟪gradient W (S p.1 - S p.2), T p.2 - S p.2⟫_ℝ) ∂(μ.prod μ) = _ at hadd
    rw [hpt, hswap, ← hinner1] at hadd
    linarith
  have hprod_diff : Integrable (fun p : E × E ↦
      ⟪gradient W (S p.1 - S p.2), (T p.1 - T p.2) - (S p.1 - S p.2)⟫_ℝ) (μ.prod μ) :=
    hpt ▸ hprod_int.add hprod_int2
  have hsub_all : (∫ p : E × E, W (T p.1 - T p.2) ∂(μ.prod μ)) -
      (∫ p : E × E, W (S p.1 - S p.2) ∂(μ.prod μ)) -
      (∫ p : E × E, ⟪gradient W (S p.1 - S p.2), (T p.1 - T p.2) - (S p.1 - S p.2)⟫_ℝ
        ∂(μ.prod μ)) =
      ∫ p : E × E, gateauxBregmanDiv W (T p.1 - T p.2) (S p.1 - S p.2) ∂(μ.prod μ) := by
    have hint1 := (integral_sub hWT hWS).symm
    have hint2 := (integral_sub (hWT.sub hWS) hprod_diff).symm
    dsimp only [Pi.sub_apply] at hint1 hint2
    rw [hint1, hint2]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only
    rw [gateauxBregmanDiv_def, gateauxGrad_eq_gradient hW_diff.differentiableAt]
  rw [gateauxBregmanDiv_def, hgrad_eq, hsymm_inner, ← mul_sub, ← mul_sub, hsub_all]

/-- **Relative convexity lifting for interaction energies** (`prop:convexity_W`,
`appendix/relative_convexity.tex:186–200`): `W` `α`-convex relative to `K` implies `φ_μ^W`
`α`-convex relative to `φ_μ^K`. -/
theorem isRelConvexOn_integral_interaction {μ : Measure E} [IsProbabilityMeasure μ]
    {W K : E → ℝ} {α : ℝ} (hW_even : ∀ z : E, W (-z) = W z) (hK_even : ∀ z : E, K (-z) = K z)
    (hW_diff : Differentiable ℝ W) (hK_diff : Differentiable ℝ K)
    (hrel : ∀ x y : E, α * gateauxBregmanDiv K x y ≤ gateauxBregmanDiv W x y)
    (hW_int : ∀ R : Lp E 2 μ, Integrable (fun p : E × E ↦ W (R p.1 - R p.2)) (μ.prod μ))
    (hK_int : ∀ R : Lp E 2 μ, Integrable (fun p : E × E ↦ K (R p.1 - R p.2)) (μ.prod μ))
    (hW_slice : ∀ (R : Lp E 2 μ) (x : E), Integrable (fun y ↦ gradient W (R x - R y)) μ)
    (hK_slice : ∀ (R : Lp E 2 μ) (x : E), Integrable (fun y ↦ gradient K (R x - R y)) μ)
    (hW_prod : ∀ T S : Lp E 2 μ,
      Integrable (fun p : E × E ↦ ⟪gradient W (S p.1 - S p.2), T p.1 - S p.1⟫_ℝ) (μ.prod μ))
    (hK_prod : ∀ T S : Lp E 2 μ,
      Integrable (fun p : E × E ↦ ⟪gradient K (S p.1 - S p.2), T p.1 - S p.1⟫_ℝ) (μ.prod μ))
    (hW_breg : ∀ T S : Lp E 2 μ,
      Integrable (fun p : E × E ↦ gateauxBregmanDiv W (T p.1 - T p.2) (S p.1 - S p.2)) (μ.prod μ))
    (hK_breg : ∀ T S : Lp E 2 μ,
      Integrable (fun p : E × E ↦ gateauxBregmanDiv K (T p.1 - T p.2) (S p.1 - S p.2)) (μ.prod μ))
    (hW_grad : ∀ R : Lp E 2 μ, ∃ g : MemLp (fun x ↦ ∫ y, gradient W (R x - R y) ∂μ) 2 μ,
      gateauxGrad (fun Q : Lp E 2 μ ↦
        (1 / 2 : ℝ) * ∫ p : E × E, W (Q p.1 - Q p.2) ∂(μ.prod μ)) R = g.toLp _)
    (hK_grad : ∀ R : Lp E 2 μ, ∃ g : MemLp (fun x ↦ ∫ y, gradient K (R x - R y) ∂μ) 2 μ,
      gateauxGrad (fun Q : Lp E 2 μ ↦
        (1 / 2 : ℝ) * ∫ p : E × E, K (Q p.1 - Q p.2) ∂(μ.prod μ)) R = g.toLp _) :
    IsRelConvexOn Set.univ α
      (fun R : Lp E 2 μ ↦ (1 / 2 : ℝ) * ∫ p : E × E, K (R p.1 - R p.2) ∂(μ.prod μ))
      (fun R : Lp E 2 μ ↦ (1 / 2 : ℝ) * ∫ p : E × E, W (R p.1 - R p.2) ∂(μ.prod μ)) := by
  intro T _ S _
  obtain ⟨gW, hgW⟩ := hW_grad S
  obtain ⟨gK, hgK⟩ := hK_grad S
  rw [gateauxBregmanDiv_integral_interaction hW_even hW_diff T S
      (hW_int T) (hW_int S) (hW_slice S) (hW_prod T S) gW hgW,
    gateauxBregmanDiv_integral_interaction hK_even hK_diff T S
      (hK_int T) (hK_int S) (hK_slice S) (hK_prod T S) gK hgK,
    ← mul_assoc, mul_comm α (1 / 2 : ℝ), mul_assoc, ← integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (integral_mono ((hK_breg T S).const_mul α) (hW_breg T S) fun p ↦
      hrel (T p.1 - T p.2) (S p.1 - S p.2))
    (by norm_num : (0 : ℝ) ≤ 1 / 2)

/-- **Relative smoothness lifting for interaction energies** (`prop:convexity_W`,
`appendix/relative_convexity.tex:186–200`): `W` `β`-smooth relative to `K` implies `φ_μ^W`
`β`-smooth relative to `φ_μ^K`. -/
theorem isRelSmoothOn_integral_interaction {μ : Measure E} [IsProbabilityMeasure μ]
    {W K : E → ℝ} {β : ℝ} (hW_even : ∀ z : E, W (-z) = W z) (hK_even : ∀ z : E, K (-z) = K z)
    (hW_diff : Differentiable ℝ W) (hK_diff : Differentiable ℝ K)
    (hrel : ∀ x y : E, gateauxBregmanDiv W x y ≤ β * gateauxBregmanDiv K x y)
    (hW_int : ∀ R : Lp E 2 μ, Integrable (fun p : E × E ↦ W (R p.1 - R p.2)) (μ.prod μ))
    (hK_int : ∀ R : Lp E 2 μ, Integrable (fun p : E × E ↦ K (R p.1 - R p.2)) (μ.prod μ))
    (hW_slice : ∀ (R : Lp E 2 μ) (x : E), Integrable (fun y ↦ gradient W (R x - R y)) μ)
    (hK_slice : ∀ (R : Lp E 2 μ) (x : E), Integrable (fun y ↦ gradient K (R x - R y)) μ)
    (hW_prod : ∀ T S : Lp E 2 μ,
      Integrable (fun p : E × E ↦ ⟪gradient W (S p.1 - S p.2), T p.1 - S p.1⟫_ℝ) (μ.prod μ))
    (hK_prod : ∀ T S : Lp E 2 μ,
      Integrable (fun p : E × E ↦ ⟪gradient K (S p.1 - S p.2), T p.1 - S p.1⟫_ℝ) (μ.prod μ))
    (hW_breg : ∀ T S : Lp E 2 μ,
      Integrable (fun p : E × E ↦ gateauxBregmanDiv W (T p.1 - T p.2) (S p.1 - S p.2)) (μ.prod μ))
    (hK_breg : ∀ T S : Lp E 2 μ,
      Integrable (fun p : E × E ↦ gateauxBregmanDiv K (T p.1 - T p.2) (S p.1 - S p.2)) (μ.prod μ))
    (hW_grad : ∀ R : Lp E 2 μ, ∃ g : MemLp (fun x ↦ ∫ y, gradient W (R x - R y) ∂μ) 2 μ,
      gateauxGrad (fun Q : Lp E 2 μ ↦
        (1 / 2 : ℝ) * ∫ p : E × E, W (Q p.1 - Q p.2) ∂(μ.prod μ)) R = g.toLp _)
    (hK_grad : ∀ R : Lp E 2 μ, ∃ g : MemLp (fun x ↦ ∫ y, gradient K (R x - R y) ∂μ) 2 μ,
      gateauxGrad (fun Q : Lp E 2 μ ↦
        (1 / 2 : ℝ) * ∫ p : E × E, K (Q p.1 - Q p.2) ∂(μ.prod μ)) R = g.toLp _) :
    IsRelSmoothOn Set.univ β
      (fun R : Lp E 2 μ ↦ (1 / 2 : ℝ) * ∫ p : E × E, K (R p.1 - R p.2) ∂(μ.prod μ))
      (fun R : Lp E 2 μ ↦ (1 / 2 : ℝ) * ∫ p : E × E, W (R p.1 - R p.2) ∂(μ.prod μ)) := by
  intro T _ S _
  obtain ⟨gW, hgW⟩ := hW_grad S
  obtain ⟨gK, hgK⟩ := hK_grad S
  rw [gateauxBregmanDiv_integral_interaction hW_even hW_diff T S
      (hW_int T) (hW_int S) (hW_slice S) (hW_prod T S) gW hgW,
    gateauxBregmanDiv_integral_interaction hK_even hK_diff T S
      (hK_int T) (hK_int S) (hK_slice S) (hK_prod T S) gK hgK,
    ← mul_assoc, mul_comm β (1 / 2 : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← integral_const_mul]
  exact integral_mono (hW_breg T S) ((hK_breg T S).const_mul β) fun p ↦
    hrel (T p.1 - T p.2) (S p.1 - S p.2)

omit [MeasurableSpace E] in
private lemma gateauxBregmanDiv_min_iff_gateauxGrad_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → ℝ}
    (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_diff : ∀ T : H, GateauxDifferentiableAt ℝ φ T)
    (T₀ gF T_next : H) (τ : ℝ) :
    IsMinOn (fun T ↦ gateauxBregmanDiv φ T T₀ + τ * ⟪gF, T - T₀⟫_ℝ) Set.univ T_next ↔
      gateauxGrad φ T_next = gateauxGrad φ T₀ - τ • gF := by
  let J : H → ℝ := fun T ↦ gateauxBregmanDiv φ T T₀ + τ * ⟪gF, T - T₀⟫_ℝ
  have hdiff : ∀ T : H, HasGateauxDerivAt J
      (innerSL ℝ (gateauxGrad φ T - gateauxGrad φ T₀ + τ • gF)) T := fun T v ↦ by
    have h1 := hasGateauxDerivAt_innerSL_gateauxGrad (hφ_diff T) v
    have hexp : (fun t : ℝ ↦ J (T + t • v)) =
        fun t : ℝ ↦ J T + t * ⟪gateauxGrad φ T - gateauxGrad φ T₀ + τ • gF, v⟫_ℝ -
          t * ⟪gateauxGrad φ T, v⟫_ℝ + (φ (T + t • v) - φ T) := funext fun t ↦ by
      dsimp only [J]
      rw [gateauxBregmanDiv_def, gateauxBregmanDiv_def, add_sub_right_comm, add_sub_right_comm,
        inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        inner_add_left, inner_sub_left, real_inner_smul_left]
      ring
    change HasDerivAt (fun t : ℝ ↦ J (T + t • v))
      ((innerSL ℝ (gateauxGrad φ T - gateauxGrad φ T₀ + τ • gF)) v) 0
    rw [hexp, innerSL_apply_apply]
    have hd1 := (((hasDerivAt_id (0 : ℝ)).mul_const
      ⟪gateauxGrad φ T - gateauxGrad φ T₀ + τ • gF, v⟫_ℝ).const_add (J T)).sub
      ((hasDerivAt_id (0 : ℝ)).mul_const ⟪gateauxGrad φ T, v⟫_ℝ)
    have hd2 : HasDerivAt (fun t : ℝ ↦ φ (T + t • v) - φ T) ⟪gateauxGrad φ T, v⟫_ℝ 0 := by
      simpa only [innerSL_apply_apply] using h1.sub_const (φ T)
    exact (hd1.add hd2).congr_deriv (by simp)
  constructor
  · intro hmin
    have h0 : gateauxGrad J T_next = 0 :=
      gateauxGrad_eq_zero_of_isLocalExtr (Or.inl (hmin.isLocalMin Filter.univ_mem))
    have hg0 : gateauxGrad J T_next = gateauxGrad φ T_next - gateauxGrad φ T₀ + τ • gF :=
      gateauxGrad_eq_of_hasGateauxDerivAt (hdiff T_next)
    rw [hg0] at h0
    calc gateauxGrad φ T_next
        = (gateauxGrad φ T_next - gateauxGrad φ T₀ + τ • gF) +
            (gateauxGrad φ T₀ - τ • gF) := by abel
      _ = gateauxGrad φ T₀ - τ • gF := by rw [h0, zero_add]
  · intro hgrad T _
    have hnonneg : 0 ≤ gateauxBregmanDiv φ T T_next :=
      (convexOn_iff_gateauxBregmanDiv_nonneg hφ_diff).1 hφ_conv T T_next
    have h3pt := gateauxBregmanDiv_three_point φ T T_next T₀
    have hid : τ * ⟪gF, T - T₀⟫_ℝ - τ * ⟪gF, T_next - T₀⟫_ℝ = τ * ⟪gF, T - T_next⟫_ℝ := by
      rw [← mul_sub, ← inner_sub_right]; congr 2; abel
    have hsm : ⟪(τ • gF : H), T - T_next⟫_ℝ = τ * ⟪gF, T - T_next⟫_ℝ := real_inner_smul_left _ _ _
    have hsub_t : gateauxBregmanDiv φ T T_next = J T - J T_next := by
      have hsub_eq : gateauxGrad φ T_next - gateauxGrad φ T₀ = -(τ • gF) := by rw [hgrad]; abel
      rw [hsub_eq, inner_neg_left, hsm] at h3pt
      dsimp only [J]
      linarith [hid]
    change J T_next ≤ J T
    linarith

end BregmanDivergenceFormulas

section InteractionMirrorDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

/-- **Interaction mirror descent first-order update** (`eq:md_interaction`,
`appendix/mirror_descent.tex:140–143`): for an interaction Bregman potential
`φ_μ^W(R) = (1 / 2) * ∬ W(R x - R y) d(μ ⊗ μ)`, `T_{k+1}` solves the mirror step
`argmin_{T ∈ L²(μ)} D_{φ_μ^W}(T, id) + τ ⟪gF, T - id⟫` iff
`(∇ W ⋆ (T_{k+1})_# μ) ∘ T_{k+1} = ∇ W ⋆ μ - τ gF` `μ`-a.e. -/
theorem md_interaction_step_iff {μ : WassersteinSpace 2 E}
    {W : E → ℝ} (_hW_diff : Differentiable ℝ W)
    (hφ_conv : ConvexOn ℝ Set.univ (fun R : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) ↦
      (1 / 2 : ℝ) * ∫ p : E × E, W (R p.1 - R p.2)
        ∂(((μ : ProbabilityMeasure E) : Measure E).prod
          ((μ : ProbabilityMeasure E) : Measure E))))
    (hφ_diff : ∀ R : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E),
      GateauxDifferentiableAt ℝ (fun Q : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) ↦
        (1 / 2 : ℝ) * ∫ p : E × E, W (Q p.1 - Q p.2)
          ∂(((μ : ProbabilityMeasure E) : Measure E).prod
            ((μ : ProbabilityMeasure E) : Measure E))) R)
    (hW_grad : ∀ R : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E),
      ∃ g : MemLp (fun x ↦ ∫ y, gradient W (R x - R y)
          ∂((μ : ProbabilityMeasure E) : Measure E))
          2 ((μ : ProbabilityMeasure E) : Measure E),
        gateauxGrad (fun Q : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) ↦
          (1 / 2 : ℝ) * ∫ p : E × E, W (Q p.1 - Q p.2)
            ∂(((μ : ProbabilityMeasure E) : Measure E).prod
              ((μ : ProbabilityMeasure E) : Measure E))) R = g.toLp _)
    (gF : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) (τ : ℝ)
    (T_next : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    IsMinOn (fun T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) ↦
        gateauxBregmanDiv (fun Q : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) ↦
          (1 / 2 : ℝ) * ∫ p : E × E, W (Q p.1 - Q p.2)
            ∂(((μ : ProbabilityMeasure E) : Measure E).prod
              ((μ : ProbabilityMeasure E) : Measure E))) T (idLp μ) +
          τ * ⟪gF, T - idLp μ⟫_ℝ)
      Set.univ T_next ↔
      (fun x ↦ ∫ y, gradient W (T_next x - y)
          ∂((pushforwardMeasure μ T_next : ProbabilityMeasure E) : Measure E))
        =ᵐ[((μ : ProbabilityMeasure E) : Measure E)]
      (fun x ↦ (∫ y, gradient W (x - y) ∂((μ : ProbabilityMeasure E) : Measure E)) -
        τ • gF x) := by
  let μm := ((μ : ProbabilityMeasure E) : Measure E)
  let φ_W : Lp E 2 μm → ℝ := fun Q ↦ (1 / 2 : ℝ) * ∫ p : E × E, W (Q p.1 - Q p.2) ∂(μm.prod μm)
  rw [gateauxBregmanDiv_min_iff_gateauxGrad_eq hφ_conv hφ_diff (idLp μ) gF T_next τ]
  obtain ⟨gT, hgT⟩ := hW_grad T_next
  obtain ⟨gid, hgid⟩ := hW_grad (idLp μ)
  have hgT' : ((gateauxGrad φ_W T_next : Lp E 2 μm) : E → E) =ᵐ[μm]
      fun x ↦ ∫ y, gradient W (T_next x - T_next y) ∂μm := by
    rw [hgT]; exact gT.coeFn_toLp
  have hgid' : ((gateauxGrad φ_W (idLp μ) : Lp E 2 μm) : E → E) =ᵐ[μm]
      fun x ↦ ∫ y, gradient W (idLp μ x - idLp μ y) ∂μm := by
    rw [hgid]; exact gid.coeFn_toLp
  have hT_ae : ((gateauxGrad φ_W T_next : Lp E 2 μm) : E → E) =ᵐ[μm]
      fun x ↦ ∫ y, gradient W (T_next x - y)
        ∂((pushforwardMeasure μ T_next : ProbabilityMeasure E) : Measure E) := by
    filter_upwards [hgT'] with x hx
    rw [hx, coe_pushforwardMeasure]
    have hm : AEStronglyMeasurable (fun y ↦ gradient W (T_next x - y))
        (μm.map T_next) :=
      ((measurable_gradient W).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    exact (integral_map (Lp.aestronglyMeasurable T_next).aemeasurable hm).symm
  have hid_ae : ((gateauxGrad φ_W (idLp μ) : Lp E 2 μm) : E → E) =ᵐ[μm]
      fun x ↦ ∫ y, gradient W (x - y) ∂μm := by
    filter_upwards [hgid', idLp_ae_eq μ] with x hx hix
    rw [hx, hix, id_eq]
    refine integral_congr_ae ?_
    filter_upwards [idLp_ae_eq μ] with y hiy
    rw [hiy, id_eq]
  have h_sub_ae : ((gateauxGrad φ_W (idLp μ) - τ • gF : Lp E 2 μm) : E → E) =ᵐ[μm]
      fun x ↦ (∫ y, gradient W (x - y) ∂μm) - τ • gF x := by
    filter_upwards [Lp.coeFn_sub (gateauxGrad φ_W (idLp μ)) (τ • gF),
      Lp.coeFn_smul τ gF, hid_ae] with x hx1 hx2 hx3
    rw [hx1, Pi.sub_apply, hx2, Pi.smul_apply, hx3]
  constructor
  · intro h
    filter_upwards [hT_ae, h_sub_ae] with x hx1 hx2
    have h' : ((gateauxGrad φ_W T_next : Lp E 2 μm) : E → E) x =
        ((gateauxGrad φ_W (idLp μ) - τ • gF : Lp E 2 μm) : E → E) x := by rw [h]
    rw [← hx1, ← hx2, h']
  · intro h
    apply Lp.ext_iff.2
    filter_upwards [hT_ae, h_sub_ae, h] with x hx1 hx2 hx3
    exact (hx1.trans hx3).trans hx2.symm

/-- **Quadratic interaction mirror descent update** (`eq:md_interaction_bis`,
`appendix/mirror_descent.tex:145–148`): for `W(z) = (1 / 2) * ‖z‖^2`, the mirror step
minimizes `D_{φ_μ^W}(T, id) + τ ⟪gF, T - id⟫` iff
`T_{k+1} x - m((T_{k+1})_# μ) = x - m(μ) - τ gF x` `μ`-a.e., without extra regularity
hypotheses. -/
theorem md_interaction_half_norm_sq_iff {μ : WassersteinSpace 2 E}
    (gF : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) (τ : ℝ)
    (T_next : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    IsMinOn (fun T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) ↦
        gateauxBregmanDiv (fun Q : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) ↦
          (1 / 2 : ℝ) * ∫ p : E × E, ((1 / 2 : ℝ) * ‖Q p.1 - Q p.2‖ ^ 2)
            ∂(((μ : ProbabilityMeasure E) : Measure E).prod
              ((μ : ProbabilityMeasure E) : Measure E))) T (idLp μ) +
          τ * ⟪gF, T - idLp μ⟫_ℝ)
      Set.univ T_next ↔
      (fun x ↦ T_next x -
          ∫ z, z ∂((pushforwardMeasure μ T_next : ProbabilityMeasure E) : Measure E))
        =ᵐ[((μ : ProbabilityMeasure E) : Measure E)]
      (fun x ↦ (x - ∫ y, y ∂((μ : ProbabilityMeasure E) : Measure E)) - τ • gF x) := by
  let μm := ((μ : ProbabilityMeasure E) : Measure E)
  let φ_W : Lp E 2 μm → ℝ := fun Q ↦
    (1 / 2 : ℝ) * ∫ p : E × E, ((1 / 2 : ℝ) * ‖Q p.1 - Q p.2‖ ^ 2) ∂(μm.prod μm)
  let meanConst : Lp E 2 μm → Lp E 2 μm :=
    fun Q ↦ (memLp_const (p := 2) (μ := μm) (∫ y, Q y ∂μm)).toLp (fun _ ↦ ∫ y, Q y ∂μm)
  have hquad : ∀ S v : Lp E 2 μm, ∀ t : ℝ,
      φ_W (S + t • v) = φ_W S + t * ⟪S - meanConst S, v⟫_ℝ + t ^ 2 * φ_W v := by
    intro S v t
    have hS_int : Integrable (S : E → E) μm := (Lp.memLp S).integrable one_le_two
    have hS1 : MemLp (fun p : E × E ↦ S p.1) 2 (μm.prod μm) :=
      (Lp.memLp S).comp_measurePreserving measurePreserving_fst
    have hS2 : MemLp (fun p : E × E ↦ S p.2) 2 (μm.prod μm) :=
      (Lp.memLp S).comp_measurePreserving measurePreserving_snd
    have hv1 : MemLp (fun p : E × E ↦ v p.1) 2 (μm.prod μm) :=
      (Lp.memLp v).comp_measurePreserving measurePreserving_fst
    have hv2 : MemLp (fun p : E × E ↦ v p.2) 2 (μm.prod μm) :=
      (Lp.memLp v).comp_measurePreserving measurePreserving_snd
    have hSdiff : MemLp (fun p : E × E ↦ S p.1 - S p.2) 2 (μm.prod μm) := hS1.sub hS2
    have hvdiff : MemLp (fun p : E × E ↦ v p.1 - v p.2) 2 (μm.prod μm) := hv1.sub hv2
    have hSS_int : Integrable (fun p : E × E ↦ ‖S p.1 - S p.2‖ ^ 2) (μm.prod μm) :=
      (memLp_two_iff_integrable_sq_norm hSdiff.aestronglyMeasurable).1 hSdiff
    have hvv_int : Integrable (fun p : E × E ↦ ‖v p.1 - v p.2‖ ^ 2) (μm.prod μm) :=
      (memLp_two_iff_integrable_sq_norm hvdiff.aestronglyMeasurable).1 hvdiff
    have hSv_int : Integrable (fun p : E × E ↦ ⟪S p.1 - S p.2, v p.1 - v p.2⟫_ℝ) (μm.prod μm) :=
      memLp_integrable_inner_prod hSdiff hvdiff
    have hSv1_int : Integrable (fun p : E × E ↦ ⟪S p.1 - S p.2, v p.1⟫_ℝ) (μm.prod μm) :=
      memLp_integrable_inner_prod hSdiff hv1
    have hSv2_int : Integrable (fun p : E × E ↦ -⟪S p.1 - S p.2, v p.2⟫_ℝ) (μm.prod μm) :=
      (memLp_integrable_inner_prod hSdiff hv2).neg
    have hae_add : ((S + t • v : Lp E 2 μm) : E → E) =ᵐ[μm] fun x ↦ S x + t • v x := by
      filter_upwards [Lp.coeFn_add S (t • v), Lp.coeFn_smul t v] with x hx1 hx2
      rw [hx1, Pi.add_apply, hx2, Pi.smul_apply]
    have hae_prod : (fun p : E × E ↦ (1 / 2 : ℝ) *
          ‖(S + t • v) p.1 - (S + t • v) p.2‖ ^ 2) =ᵐ[μm.prod μm]
        fun p : E × E ↦ (1 / 2 : ℝ) * ‖S p.1 - S p.2‖ ^ 2 +
          t * ⟪S p.1 - S p.2, v p.1 - v p.2⟫_ℝ +
          t ^ 2 * ((1 / 2 : ℝ) * ‖v p.1 - v p.2‖ ^ 2) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hae_add,
        Measure.quasiMeasurePreserving_snd.ae_eq_comp hae_add] with p hp1 hp2
      simp only [Function.comp_apply] at hp1 hp2
      rw [hp1, hp2]
      have hd : (S p.1 + t • v p.1) - (S p.2 + t • v p.2) =
          (S p.1 - S p.2) + t • (v p.1 - v p.2) := by module
      rw [hd, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right]
      ring
    have hswap_eq : ∫ p : E × E, -⟪S p.1 - S p.2, v p.2⟫_ℝ ∂(μm.prod μm) =
        ∫ p : E × E, ⟪S p.1 - S p.2, v p.1⟫_ℝ ∂(μm.prod μm) := by
      have hhae : (fun p : E × E ↦ -⟪S p.1 - S p.2, v p.2⟫_ℝ) =
          fun p : E × E ↦
            ⟪S (MeasurableEquiv.prodComm p).1 - S (MeasurableEquiv.prodComm p).2,
              v (MeasurableEquiv.prodComm p).1⟫_ℝ := funext fun p ↦ by
        simp only [MeasurableEquiv.prodComm, MeasurableEquiv.coe_mk, Equiv.prodComm_apply,
          Prod.fst_swap, Prod.snd_swap, ← inner_neg_left, neg_sub]
      rw [hhae]
      exact (Measure.measurePreserving_swap (μ := μm) (ν := μm)).integral_comp'
        (fun p : E × E ↦ ⟪S p.1 - S p.2, v p.1⟫_ℝ)
    have hsymm : ∫ p : E × E, ⟪S p.1 - S p.2, v p.1 - v p.2⟫_ℝ ∂(μm.prod μm) =
        2 * ∫ p : E × E, ⟪S p.1 - S p.2, v p.1⟫_ℝ ∂(μm.prod μm) := by
      have hpt : (fun p : E × E ↦ ⟪S p.1 - S p.2, v p.1 - v p.2⟫_ℝ) =
          fun p : E × E ↦ ⟪S p.1 - S p.2, v p.1⟫_ℝ + -⟪S p.1 - S p.2, v p.2⟫_ℝ :=
        funext fun p ↦ by rw [inner_sub_right, sub_eq_add_neg]
      rw [hpt, integral_add hSv1_int hSv2_int, hswap_eq]; ring
    have hprod_inner : ∫ p : E × E, ⟪S p.1 - S p.2, v p.1⟫_ℝ ∂(μm.prod μm) =
        ⟪S - meanConst S, v⟫_ℝ := by
      rw [integral_prod _ hSv1_int, L2.inner_def]
      have hae_x : (fun x ↦ ∫ y, ⟪S x - S y, v x⟫_ℝ ∂μm) =ᵐ[μm]
          fun x ↦ ⟪(S - meanConst S : Lp E 2 μm) x, v x⟫_ℝ := by
        filter_upwards [Lp.coeFn_sub S (meanConst S),
          (memLp_const (p := 2) (μ := μm) (∫ y, S y ∂μm)).coeFn_toLp] with x hx1 hx2
        rw [hx1, Pi.sub_apply, hx2]
        have hsub_y : (fun y ↦ ⟪S x - S y, v x⟫_ℝ) =
            fun y ↦ ⟪v x, S x - S y⟫_ℝ := funext fun y ↦ real_inner_comm _ _
        have hc' : ∫ y, ⟪v x, S x - S y⟫_ℝ ∂μm = ⟪v x, ∫ y, (S x - S y) ∂μm⟫_ℝ :=
          (innerSL ℝ (v x)).integral_comp_comm ((integrable_const (S x)).sub hS_int)
        rw [hsub_y, hc', real_inner_comm, integral_sub (integrable_const (S x)) hS_int,
          integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      exact integral_congr_ae hae_x
    have ha1 := integral_add
      ((hSS_int.const_mul (1 / 2 : ℝ)).add (hSv_int.const_mul t))
      ((hvv_int.const_mul (1 / 2 : ℝ)).const_mul (t ^ 2))
    have ha2 := integral_add (hSS_int.const_mul (1 / 2 : ℝ)) (hSv_int.const_mul t)
    dsimp only [φ_W]
    rw [integral_congr_ae hae_prod]
    dsimp only [Pi.add_apply] at ha1 ha2
    rw [ha1, ha2, integral_const_mul, integral_const_mul, integral_const_mul, hsymm, hprod_inner]
    ring
  have hgd : ∀ S : Lp E 2 μm, HasGateauxDerivAt φ_W (innerSL ℝ (S - meanConst S)) S :=
    fun S v ↦ by
      change HasDerivAt (fun t : ℝ ↦ φ_W (S + t • v)) ((innerSL ℝ (S - meanConst S)) v) 0
      rw [show (fun t : ℝ ↦ φ_W (S + t • v)) =
            fun t : ℝ ↦ φ_W S + t * ⟪S - meanConst S, v⟫_ℝ + t ^ 2 * φ_W v from
          funext (hquad S v), innerSL_apply_apply]
      have hd := (((hasDerivAt_id (0 : ℝ)).mul_const ⟪S - meanConst S, v⟫_ℝ).const_add
        (φ_W S)).add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (φ_W v))
      exact hd.congr_deriv (by simp)
  have hφ_diff : ∀ S : Lp E 2 μm, GateauxDifferentiableAt ℝ φ_W S :=
    fun S ↦ (hgd S).gateauxDifferentiableAt
  have hφ_conv : ConvexOn ℝ Set.univ φ_W := by
    refine (convexOn_iff_gateauxBregmanDiv_nonneg hφ_diff).2 fun T S ↦ ?_
    have hq := hquad S (T - S) 1
    rw [one_smul, add_sub_cancel, one_mul, one_pow, one_mul] at hq
    rw [gateauxBregmanDiv_def, gateauxGrad_eq_of_hasGateauxDerivAt (hgd S), hq]
    have hnn : 0 ≤ φ_W (T - S) := by
      dsimp only [φ_W]
      exact mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ by positivity)
    linarith
  have hgrad_eq : ∀ S : Lp E 2 μm, gateauxGrad φ_W S = S - meanConst S :=
    fun S ↦ gateauxGrad_eq_of_hasGateauxDerivAt (hgd S)
  rw [gateauxBregmanDiv_min_iff_gateauxGrad_eq hφ_conv hφ_diff (idLp μ) gF T_next τ,
    hgrad_eq T_next, hgrad_eq (idLp μ)]
  have hm_T : ∫ y, T_next y ∂μm =
      ∫ z, z ∂((pushforwardMeasure μ T_next : ProbabilityMeasure E) : Measure E) := by
    rw [coe_pushforwardMeasure]
    exact (integral_map (Lp.aestronglyMeasurable T_next).aemeasurable
      aestronglyMeasurable_id).symm
  have hm_id : ∫ y, idLp μ y ∂μm = ∫ y, y ∂μm :=
    integral_congr_ae (idLp_ae_eq μ)
  have hT_ae : ((T_next - meanConst T_next : Lp E 2 μm) : E → E) =ᵐ[μm]
      fun x ↦ T_next x -
        ∫ z, z ∂((pushforwardMeasure μ T_next : ProbabilityMeasure E) : Measure E) := by
    filter_upwards [Lp.coeFn_sub T_next (meanConst T_next),
      (memLp_const (p := 2) (μ := μm) (∫ y, T_next y ∂μm)).coeFn_toLp] with x hx1 hx2
    rw [hx1, Pi.sub_apply, hx2, hm_T]
  have hid_ae : (((idLp μ - meanConst (idLp μ)) - τ • gF : Lp E 2 μm) : E → E) =ᵐ[μm]
      fun x ↦ (x - ∫ y, y ∂μm) - τ • gF x := by
    filter_upwards [Lp.coeFn_sub (idLp μ - meanConst (idLp μ)) (τ • gF),
      Lp.coeFn_sub (idLp μ) (meanConst (idLp μ)),
      (memLp_const (p := 2) (μ := μm) (∫ y, idLp μ y ∂μm)).coeFn_toLp,
      Lp.coeFn_smul τ gF, idLp_ae_eq μ] with x hx1 hx2 hx3 hx4 hx5
    rw [hx1, Pi.sub_apply, hx2, Pi.sub_apply, hx3, hm_id, hx4, Pi.smul_apply, hx5, id_eq]
  constructor
  · intro h
    filter_upwards [hT_ae, hid_ae] with x hx1 hx2
    have h' : ((T_next - meanConst T_next : Lp E 2 μm) : E → E) x =
        (((idLp μ - meanConst (idLp μ)) - τ • gF : Lp E 2 μm) : E → E) x := by rw [h]
    rw [← hx1, ← hx2, h']
  · intro h
    apply Lp.ext_iff.2
    filter_upwards [hT_ae, hid_ae, h] with x hx1 hx2 hx3
    exact (hx1.trans hx3).trans hx2.symm

end InteractionMirrorDescent

section HalfWassersteinDistBregman

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

private lemma compLp_idLp_eq {μ : WassersteinSpace 2 E}
    (S : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    compLp μ S (idLp (pushforwardMeasure μ S)) = S := by
  apply Lp.ext
  have hmp := (measurePreserving_mk_pushforward S).quasiMeasurePreserving
  filter_upwards [compLp_ae_eq μ S (idLp (pushforwardMeasure μ S)),
    hmp.ae_eq_comp (idLp_ae_eq (pushforwardMeasure μ S)),
    (Lp.aestronglyMeasurable S).aemeasurable.ae_eq_mk] with x hx1 hx2 hx3
  simp only [Function.comp_apply, id_eq] at hx2
  calc (compLp μ S (idLp (pushforwardMeasure μ S)) : E → E) x
      = (idLp (pushforwardMeasure μ S)) (S x) := hx1
    _ = (idLp (pushforwardMeasure μ S)) ((Lp.aestronglyMeasurable S).aemeasurable.mk S x) := by
        rw [hx3]
    _ = (Lp.aestronglyMeasurable S).aemeasurable.mk S x := hx2
    _ = S x := hx3.symm

omit [FiniteDimensional ℝ E] in
private lemma compLp_sub {μ : WassersteinSpace 2 E}
    (S : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E))
    (g₁ g₂ : Lp E 2 ((pushforwardMeasure μ S : ProbabilityMeasure E) : Measure E)) :
    compLp μ S (g₁ - g₂) = compLp μ S g₁ - compLp μ S g₂ := by
  apply Lp.ext
  have hmp := (measurePreserving_mk_pushforward S).quasiMeasurePreserving
  filter_upwards [compLp_ae_eq μ S (g₁ - g₂), compLp_ae_eq μ S g₁, compLp_ae_eq μ S g₂,
    Lp.coeFn_sub (compLp μ S g₁) (compLp μ S g₂),
    hmp.ae_eq_comp (Lp.coeFn_sub g₁ g₂),
    (Lp.aestronglyMeasurable S).aemeasurable.ae_eq_mk] with x h12 h1 h2 hs hg hmk
  simp only [Function.comp_apply, Pi.sub_apply] at hg
  calc (compLp μ S (g₁ - g₂) : E → E) x
      = (g₁ - g₂) (S x) := h12
    _ = (g₁ - g₂) ((Lp.aestronglyMeasurable S).aemeasurable.mk S x) := by rw [hmk]
    _ = g₁ ((Lp.aestronglyMeasurable S).aemeasurable.mk S x) -
          g₂ ((Lp.aestronglyMeasurable S).aemeasurable.mk S x) := hg
    _ = g₁ (S x) - g₂ (S x) := by rw [← hmk]
    _ = ((compLp μ S g₁ - compLp μ S g₂ : Lp E 2 _) : E → E) x := by
        rw [hs, Pi.sub_apply, h1, h2]

private lemma half_dist_sq_eq_half_norm_sub_sq {μ ρ : WassersteinSpace 2 E}
    (T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E))
    {T_opt : Lp E 2 ((pushforwardMeasure μ T : ProbabilityMeasure E) : Measure E)}
    (hT_opt : IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
      (graphPlan (T_opt : E → E) ((pushforwardMeasure μ T : ProbabilityMeasure E) : Measure E))
      ((pushforwardMeasure μ T : ProbabilityMeasure E) : Measure E)
      ((ρ : ProbabilityMeasure E) : Measure E)) :
    (1 / 2 : ℝ) * dist (pushforwardMeasure μ T) ρ ^ 2 =
      (1 / 2 : ℝ) * ‖compLp μ T T_opt - T‖ ^ 2 := by
  let μm := ((μ : ProbabilityMeasure E) : Measure E)
  let νm := ((pushforwardMeasure μ T : ProbabilityMeasure E) : Measure E)
  have h1 : dist (pushforwardMeasure μ T) ρ ^ 2 =
      ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂(graphPlan (T_opt : E → E) νm) :=
    TauCeti.WassersteinSpace.dist_sq_eq_integral hT_opt
  have h2 : ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂(graphPlan (T_opt : E → E) νm) =
      ∫ y : E, ‖y - T_opt y‖ ^ 2 ∂νm :=
    integral_graphPlan (Lp.aestronglyMeasurable T_opt).aemeasurable
      ((continuous_fst.sub continuous_snd).norm.pow 2).aestronglyMeasurable
  have h3 : ∫ y : E, ‖y - T_opt y‖ ^ 2 ∂νm = ∫ x : E, ‖T x - T_opt (T x)‖ ^ 2 ∂μm := by
    have hmeas : Measurable
        (fun y : E ↦ ‖y - (Lp.aestronglyMeasurable T_opt).aemeasurable.mk T_opt y‖ ^ 2) :=
      (measurable_id.sub
        (Lp.aestronglyMeasurable T_opt).aemeasurable.measurable_mk).norm.pow_const 2
    have hm_ν : AEStronglyMeasurable (fun y : E ↦ ‖y - T_opt y‖ ^ 2) νm :=
      hmeas.aestronglyMeasurable.congr
        ((Lp.aestronglyMeasurable T_opt).aemeasurable.ae_eq_mk.symm.mono fun y hy ↦
          congrArg (fun z ↦ ‖y - z‖ ^ 2) hy)
    rw [show νm = μm.map T from coe_pushforwardMeasure μ T] at hm_ν ⊢
    exact integral_map (Lp.aestronglyMeasurable T).aemeasurable hm_ν
  have h4 : ∫ x : E, ‖T x - T_opt (T x)‖ ^ 2 ∂μm = ‖compLp μ T T_opt - T‖ ^ 2 := by
    have hnorm : ‖compLp μ T T_opt - T‖ ^ 2 = ∫ x : E, ‖(compLp μ T T_opt - T) x‖ ^ 2 ∂μm := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (.of_forall fun x ↦ real_inner_self_eq_norm_sq _)
    rw [hnorm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (compLp μ T T_opt) T, compLp_ae_eq μ T T_opt] with x hx1 hx2
    rw [hx1, Pi.sub_apply, hx2, norm_sub_rev]
  rw [h1, h2, h3, h4]

/-- **Bregman divergence of `(1 / 2) W_2^2(T_# μ, ρ)`** (`lemma:bregman_w2`,
`appendix/add_results.tex:151–170`): for `φ(ν) = (1 / 2) W₂²(ν, ρ)` and Brenier optimal transport
maps `T_opt` from `T_# μ` to `ρ` and `S_opt` from `S_# μ` to `ρ` (with `S_# μ ≪ volume`),
`D_{φ_μ}(T, S) = (1 / 2) ‖T_opt ∘ T - S_opt ∘ S - (T - S)‖_{L²(μ)}^2 +
⟪S_opt ∘ S - S, T_opt ∘ T - S_opt ∘ S⟫_{L²(μ)}`. -/
theorem gateauxBregmanDiv_half_wassersteinDist_sq
    {μ ρ : WassersteinSpace 2 E} (T S : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E))
    (hS_ac : ((pushforwardMeasure μ S : ProbabilityMeasure E) : Measure E) ≪ volume)
    {T_opt : Lp E 2 ((pushforwardMeasure μ T : ProbabilityMeasure E) : Measure E)}
    (hT_opt : IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
      (graphPlan (T_opt : E → E) ((pushforwardMeasure μ T : ProbabilityMeasure E) : Measure E))
      ((pushforwardMeasure μ T : ProbabilityMeasure E) : Measure E)
      ((ρ : ProbabilityMeasure E) : Measure E))
    {S_opt : Lp E 2 ((pushforwardMeasure μ S : ProbabilityMeasure E) : Measure E)}
    (hS_opt : IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
      (graphPlan (S_opt : E → E) ((pushforwardMeasure μ S : ProbabilityMeasure E) : Measure E))
      ((pushforwardMeasure μ S : ProbabilityMeasure E) : Measure E)
      ((ρ : ProbabilityMeasure E) : Measure E)) :
    gateauxBregmanDiv (pullbackReal (fun ν ↦ (1 / 2 : ℝ) * dist ν ρ ^ 2) μ) T S =
      (1 / 2 : ℝ) * ‖(compLp μ T T_opt - compLp μ S S_opt) - (T - S)‖ ^ 2 +
        ⟪compLp μ S S_opt - S, compLp μ T T_opt - compLp μ S S_opt⟫_ℝ := by
  let T_map := compLp μ T T_opt
  let S_map := compLp μ S S_opt
  have hgrad_S : gateauxGrad (pullbackReal (fun ν ↦ (1 / 2 : ℝ) * dist ν ρ ^ 2) μ) S =
      S - S_map := by
    have hg := hasTangentWassersteinGradAt_half_dist_sq hS_ac hS_opt
    rw [gateauxGrad_pullbackReal hg, compLp_sub, compLp_idLp_eq S]
  have h1 := norm_sub_sq_real T_map T
  have h2 := norm_sub_sq_real S_map S
  have h3 := norm_sub_sq_real (T_map - S_map) (T - S)
  have h4 := norm_sub_sq_real T_map S_map
  have h5 := norm_sub_sq_real T S
  have hi3 : ⟪T_map - S_map, T - S⟫_ℝ =
      ⟪T_map, T⟫_ℝ - ⟪T_map, S⟫_ℝ - ⟪S_map, T⟫_ℝ + ⟪S_map, S⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
  have hi_grad : ⟪S - S_map, T - S⟫_ℝ =
      ⟪T, S⟫_ℝ - ⟪S, S⟫_ℝ - ⟪S_map, T⟫_ℝ + ⟪S_map, S⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm S T]
    ring
  have hi_rhs : ⟪S_map - S, T_map - S_map⟫_ℝ =
      ⟪T_map, S_map⟫_ℝ - ⟪S_map, S_map⟫_ℝ - ⟪T_map, S⟫_ℝ + ⟪S_map, S⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm S_map T_map, real_inner_comm S T_map, real_inner_comm S S_map]
    ring
  have hss : ⟪S, S⟫_ℝ = ‖S‖ ^ 2 := real_inner_self_eq_norm_sq S
  have hsm : ⟪S_map, S_map⟫_ℝ = ‖S_map‖ ^ 2 := real_inner_self_eq_norm_sq S_map
  rw [gateauxBregmanDiv_def, pullbackReal_apply, pullbackReal_apply,
    half_dist_sq_eq_half_norm_sub_sq T hT_opt, half_dist_sq_eq_half_norm_sub_sq S hS_opt,
    hgrad_S]
  linarith

/-- Existence version of `gateauxBregmanDiv_half_wassersteinDist_sq` (`lemma:bregman_w2`,
`appendix/add_results.tex:151–170`) when both `T_# μ ≪ volume` and `S_# μ ≪ volume`. -/
theorem exists_gateauxBregmanDiv_half_wassersteinDist_sq
    {μ ρ : WassersteinSpace 2 E} (T S : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E))
    (hT_ac : ((pushforwardMeasure μ T : ProbabilityMeasure E) : Measure E) ≪ volume)
    (hS_ac : ((pushforwardMeasure μ S : ProbabilityMeasure E) : Measure E) ≪ volume) :
    ∃ (T_opt : Lp E 2 ((pushforwardMeasure μ T : ProbabilityMeasure E) : Measure E))
      (S_opt : Lp E 2 ((pushforwardMeasure μ S : ProbabilityMeasure E) : Measure E)),
      IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
        (graphPlan (T_opt : E → E) ((pushforwardMeasure μ T : ProbabilityMeasure E) : Measure E))
        ((pushforwardMeasure μ T : ProbabilityMeasure E) : Measure E)
        ((ρ : ProbabilityMeasure E) : Measure E) ∧
      IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
        (graphPlan (S_opt : E → E) ((pushforwardMeasure μ S : ProbabilityMeasure E) : Measure E))
        ((pushforwardMeasure μ S : ProbabilityMeasure E) : Measure E)
        ((ρ : ProbabilityMeasure E) : Measure E) ∧
      gateauxBregmanDiv (pullbackReal (fun ν ↦ (1 / 2 : ℝ) * dist ν ρ ^ 2) μ) T S =
        (1 / 2 : ℝ) * ‖(compLp μ T T_opt - compLp μ S S_opt) - (T - S)‖ ^ 2 +
          ⟪compLp μ S S_opt - S, compLp μ T T_opt - compLp μ S S_opt⟫_ℝ := by
  obtain ⟨T_opt, -, hT_opt, -⟩ := exists_hasTangentWassersteinGradAt_half_dist_sq
    (pushforwardMeasure μ T) ρ hT_ac
  obtain ⟨S_opt, -, hS_opt, -⟩ := exists_hasTangentWassersteinGradAt_half_dist_sq
    (pushforwardMeasure μ S) ρ hS_ac
  exact ⟨T_opt, S_opt, hT_opt, hS_opt,
    gateauxBregmanDiv_half_wassersteinDist_sq T S hS_ac hT_opt hS_opt⟩

end HalfWassersteinDistBregman

end Papers.arxiv_2406_08938
