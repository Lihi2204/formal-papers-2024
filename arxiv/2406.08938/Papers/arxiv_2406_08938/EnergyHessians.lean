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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Papers.arxiv_2406_08938.WassersteinHessian
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InteractionEnergy
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.PotentialEnergy

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Moments.Variance

/-!
# Wasserstein Hessians of Potential and Interaction Energies

Closed-form acceleration-free Wasserstein Hessian operators and second-derivative formulas for
potential energies (`example:hessian_potential`) and interaction energies
(`example:hessian_interaction`), interaction-vs-potential Hessian comparison
(`appendix/relative_convexity.tex`), and the $x^4$ strict convexity counterexample
(`background_wasserstein.tex:216`).

## Main declarations

* `Papers.«arxiv-2406.08938».hessianPotentialOp`,
  `Papers.«arxiv-2406.08938».hasAccFreeHessianAt_potentialEnergy`: potential energy Hessian
  (`example:hessian_potential`).
* `Papers.«arxiv-2406.08938».hessianInteractionOp`,
  `Papers.«arxiv-2406.08938».hasAccFreeHessianAt_interactionEnergy`: interaction energy Hessian
  (`example:hessian_interaction`).
* `Papers.«arxiv-2406.08938».hessianComparison_interaction_potential_iff`,
  `Papers.«arxiv-2406.08938».isRelSmoothAlongCurve_quadraticInteraction_potential`: interaction-vs-
  potential Hessian comparison and relative smoothness (`appendix/relative_convexity.tex:224-236`).
* `Papers.«arxiv-2406.08938».strictConvexOn_potentialEnergy_pow_four_dirac`,
  `Papers.«arxiv-2406.08938».hasAccFreeHessianAt_potentialEnergy_pow_four_dirac_zero`: strict
  convexity without positive second derivative at $t = 0$ (`background_wasserstein.tex:216`).

## Source correspondence

Read against `arXiv:2406.08938`:
`appendix/background_wasserstein.tex` (L139–156, L216), `appendix/relative_convexity.tex`
(L214–237).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti Topology
open scoped ENNReal Gradient InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2406_08938

section HessianPotentialAndComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Bounded Hessian `‖fderiv ℝ (gradient V) x‖ ≤ M` implies linear gradient growth
`‖gradient V x‖ ≤ C * (1 + ‖x‖)`. -/
theorem norm_gradient_le_of_fderiv_gradient_le {V : E → ℝ} {M : ℝ}
    (hV₂ : Differentiable ℝ (gradient V)) (hVM : ∀ x : E, ‖fderiv ℝ (gradient V) x‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖gradient V x‖ ≤ C * (1 + ‖x‖) := by
  have hM0 : 0 ≤ M := (norm_nonneg (fderiv ℝ (gradient V) 0)).trans (hVM 0)
  let C := max ‖gradient V 0‖ M
  refine ⟨C, le_max_of_le_right hM0, fun x ↦ ?_⟩
  have hlip := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun w _ ↦ hV₂ w)
    (fun w _ ↦ hVM w) (mem_univ 0) (mem_univ x)
  rw [sub_zero] at hlip
  calc ‖gradient V x‖ = ‖gradient V 0 + (gradient V x - gradient V 0)‖ := by abel_nf
    _ ≤ ‖gradient V 0‖ + ‖gradient V x - gradient V 0‖ := norm_add_le _ _
    _ ≤ ‖gradient V 0‖ + M * ‖x‖ := add_le_add le_rfl hlip
    _ ≤ C * 1 + C * ‖x‖ := add_le_add ((le_max_left _ _).trans_eq (mul_one C).symm)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    _ = C * (1 + ‖x‖) := by ring

private lemma integrable_fderiv_grad_inner {μ : Measure E} {V : E → ℝ} {M : ℝ}
    (hVM : ∀ z : E, ‖fderiv ℝ (gradient V) z‖ ≤ M) (T v : Lp E 2 μ) :
    Integrable (fun x ↦ ⟪fderiv ℝ (gradient V) (T x) (v x), v x⟫_ℝ) μ := by
  have hfd : AEStronglyMeasurable (fun x ↦ fderiv ℝ (gradient V) (T x)) μ :=
    ((measurable_fderiv ℝ (gradient V)).comp_aemeasurable
      (Lp.aestronglyMeasurable T).aemeasurable).aestronglyMeasurable
  refine ((l2_sq_norm_integrable v).const_mul M).mono'
    (aesm_real_inner (aesm_clm_apply hfd (Lp.aestronglyMeasurable v)) (Lp.aestronglyMeasurable v))
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  have h := (ContinuousLinearMap.le_opNorm (fderiv ℝ (gradient V) (T x)) (v x)).trans
    (mul_le_mul_of_nonneg_right (hVM (T x)) (norm_nonneg (v x)))
  nlinarith [abs_real_inner_le_norm (fderiv ℝ (gradient V) (T x) (v x)) (v x), norm_nonneg (v x)]

omit [BorelSpace E] in
/-- Pointwise integrability of `x ↦ V ((S + t • v) x)` for a potential with bounded Hessian
(`example:hessian_potential`). -/
theorem integrable_comp_add_smul_potential {μ : WassersteinSpace 2 E} {V : E → ℝ} {M : ℝ}
    (hV₁ : Differentiable ℝ V) (hV₂ : Differentiable ℝ (gradient V))
    (hVM : ∀ x : E, ‖fderiv ℝ (gradient V) x‖ ≤ M)
    (S v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) (t : ℝ) :
    Integrable (fun x ↦ V ((S + t • v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) x))
      ((μ : ProbabilityMeasure E) : Measure E) := by
  obtain ⟨C, _, hC⟩ := norm_gradient_le_of_fderiv_gradient_le hV₂ hVM
  exact TauCeti.integrable_comp_of_norm_gradient_le hV₁ hC (Lp.memLp (S + t • v))

omit [BorelSpace E] in
/-- First derivative of potential energy along `S + s • v` (`example:hessian_potential`,
`background_wasserstein.tex:140-145`). -/
theorem hasDerivAt_integral_potential_add_smul {μ : WassersteinSpace 2 E} {V : E → ℝ} {M : ℝ}
    (hV₁ : Differentiable ℝ V) (hV₂ : Differentiable ℝ (gradient V))
    (hVM : ∀ x : E, ‖fderiv ℝ (gradient V) x‖ ≤ M)
    (S v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ ∫ x, V ((S + s • v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) x)
        ∂((μ : ProbabilityMeasure E) : Measure E))
      (∫ x, ⟪gradient V ((S + t • v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) x),
        v x⟫_ℝ ∂((μ : ProbabilityMeasure E) : Measure E)) t := by
  obtain ⟨C, hC0, hC⟩ := norm_gradient_le_of_fderiv_gradient_le hV₂ hVM
  have hcongr_lhs : (fun s : ℝ ↦ ∫ x, V ((S + s • v : Lp E 2 _) x)
      ∂((μ : ProbabilityMeasure E) : Measure E)) = fun s : ℝ ↦ ∫ x, V (S x + s • v x)
        ∂((μ : ProbabilityMeasure E) : Measure E) := funext fun s ↦
    integral_congr_ae ((add_smul_ae_eq S v s).mono fun _ hx ↦ by dsimp at hx ⊢; erw [hx])
  have hcongr_rhs : ∫ x, ⟪gradient V ((S + t • v : Lp E 2 _) x), v x⟫_ℝ
      ∂((μ : ProbabilityMeasure E) : Measure E) = ∫ x, ⟪gradient V (S x + t • v x), v x⟫_ℝ
        ∂((μ : ProbabilityMeasure E) : Measure E) :=
    integral_congr_ae ((add_smul_ae_eq S v t).mono fun _ hx ↦ by dsimp at hx ⊢; erw [hx])
  rw [hcongr_lhs, hcongr_rhs]
  exact hasDerivAt_integral_comp_add_smul_memLp hV₁ hV₂.continuous hC0 hC
    (Lp.memLp S) (Lp.memLp v) t

/-- Second derivative of potential energy along `S + s • v` (`example:hessian_potential`,
`background_wasserstein.tex:140-145`). -/
theorem hasDerivAt_integral_inner_gradient_add_smul {μ : WassersteinSpace 2 E} {V : E → ℝ} {M : ℝ}
    (hV₂ : Differentiable ℝ (gradient V)) (hVM : ∀ x : E, ‖fderiv ℝ (gradient V) x‖ ≤ M)
    (S v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        ∫ x, ⟪gradient V ((S + s • v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) x),
          v x⟫_ℝ ∂((μ : ProbabilityMeasure E) : Measure E))
      (∫ x, ⟪fderiv ℝ (gradient V)
        ((S + t • v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) x) (v x), v x⟫_ℝ
        ∂((μ : ProbabilityMeasure E) : Measure E)) t := by
  obtain ⟨C, hC0, hC⟩ := norm_gradient_le_of_fderiv_gradient_le hV₂ hVM
  have hcongr_lhs : (fun s : ℝ ↦ ∫ x, ⟪gradient V ((S + s • v : Lp E 2 _) x), v x⟫_ℝ
      ∂((μ : ProbabilityMeasure E) : Measure E)) = fun s : ℝ ↦
        ∫ x, ⟪gradient V (S x + s • v x), v x⟫_ℝ ∂((μ : ProbabilityMeasure E) : Measure E) :=
    funext fun s ↦
      integral_congr_ae ((add_smul_ae_eq S v s).mono fun _ hx ↦ by dsimp at hx ⊢; erw [hx])
  have hcongr_rhs : ∫ x, ⟪fderiv ℝ (gradient V) ((S + t • v : Lp E 2 _) x) (v x), v x⟫_ℝ
      ∂((μ : ProbabilityMeasure E) : Measure E) = ∫ x, ⟪fderiv ℝ (gradient V) (S x + t • v x)
        (v x), v x⟫_ℝ ∂((μ : ProbabilityMeasure E) : Measure E) :=
    integral_congr_ae ((add_smul_ae_eq S v t).mono fun _ hx ↦ by dsimp at hx ⊢; erw [hx])
  rw [hcongr_lhs, hcongr_rhs]
  exact hasDerivAt_integral_inner_grad_add_smul_memLp hV₂ hVM hC0 hC
    (Lp.memLp S) (Lp.memLp v) (Lp.memLp v) t

/-- Acceleration-free Hessian operator `v ↦ (x ↦ ∇² V (T x) (v x))` on `Lp E 2 μ`. -/
def hessianPotentialOp {μ : WassersteinSpace 2 E} (V : E → ℝ) {M : ℝ}
    (hVM : ∀ x : E, ‖fderiv ℝ (gradient V) x‖ ≤ M)
    (T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) →L[ℝ]
      Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) :=
  mulOpLp ((μ : ProbabilityMeasure E) : Measure E) (fun x ↦ fderiv ℝ (gradient V) (T x))
    ((measurable_fderiv ℝ (gradient V)).comp_aemeasurable
      (Lp.aestronglyMeasurable T).aemeasurable).aestronglyMeasurable
    ((norm_nonneg (fderiv ℝ (gradient V) 0)).trans (hVM 0)) (.of_forall fun x ↦ hVM (T x))

/-- Inner product of `hessianPotentialOp` with `v` equals the expected Hessian quadratic form. -/
theorem inner_hessianPotentialOp {μ : WassersteinSpace 2 E} {V : E → ℝ} {M : ℝ}
    (hVM : ∀ x : E, ‖fderiv ℝ (gradient V) x‖ ≤ M)
    (T v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    ⟪hessianPotentialOp V hVM T v, v⟫_ℝ =
      ∫ x, ⟪fderiv ℝ (gradient V) (T x) (v x), v x⟫_ℝ
        ∂((μ : ProbabilityMeasure E) : Measure E) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulOpLp ((measurable_fderiv ℝ (gradient V)).comp_aemeasurable
      (Lp.aestronglyMeasurable T).aemeasurable).aestronglyMeasurable
      ((norm_nonneg (fderiv ℝ (gradient V) 0)).trans (hVM 0))
      (.of_forall fun x ↦ hVM (T x)) v] with x hx
  erw [hx]; rfl

/-- Potential energy satisfies `HasAccFreeHessianAt` with `hessianPotentialOp`
(`example:hessian_potential`). -/
theorem hasAccFreeHessianAt_potentialEnergy {μ : WassersteinSpace 2 E} {V : E → ℝ} {M : ℝ}
    (hV₁ : Differentiable ℝ V) (hV₂ : Differentiable ℝ (gradient V))
    (hVM : ∀ x : E, ‖fderiv ℝ (gradient V) x‖ ≤ M)
    (S v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) (t : ℝ) :
    HasAccFreeHessianAt
      (fun ν : WassersteinSpace 2 E ↦
        (TauCeti.potentialEnergy V ((ν : ProbabilityMeasure E) : Measure E)).toReal)
      μ S v t (hessianPotentialOp V hVM (S + t • v)) := by
  have hpe (s : ℝ) :
      (TauCeti.potentialEnergy V ((pushforwardMeasure μ (S + s • v) : ProbabilityMeasure E) :
        Measure E)).toReal = ∫ x, V ((S + s • v : Lp E 2 _) x)
          ∂((μ : ProbabilityMeasure E) : Measure E) :=
    potentialEnergy_pushforward_eq hV₁.continuous
      (integrable_comp_add_smul_potential hV₁ hV₂ hVM S v s)
  simp only [hasAccFreeHessianAt_iff, hpe]
  refine ⟨fun s ↦ ∫ x, ⟪gradient V ((S + s • v : Lp E 2 _) x), v x⟫_ℝ
      ∂((μ : ProbabilityMeasure E) : Measure E),
    .of_forall fun s ↦ hasDerivAt_integral_potential_add_smul hV₁ hV₂ hVM S v s, ?_⟩
  rw [inner_hessianPotentialOp]; exact hasDerivAt_integral_inner_gradient_add_smul hV₂ hVM S v t

/-- `ContDiff ℝ 2 V` version of `hasAccFreeHessianAt_potentialEnergy`. -/
theorem hasAccFreeHessianAt_potentialEnergy_of_contDiff {μ : WassersteinSpace 2 E} {V : E → ℝ}
    {M : ℝ} (hV : ContDiff ℝ (2 : ℕ) V) (hVM : ∀ x : E, ‖fderiv ℝ (gradient V) x‖ ≤ M)
    (S v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) (t : ℝ) :
    HasAccFreeHessianAt
      (fun ν : WassersteinSpace 2 E ↦
        (TauCeti.potentialEnergy V ((ν : ProbabilityMeasure E) : Measure E)).toReal)
      μ S v t (hessianPotentialOp V hVM (S + t • v)) :=
  hasAccFreeHessianAt_potentialEnergy (hV.differentiable (by norm_num))
    ((hV.gradient_right (m := 1) (by norm_num)).differentiable (by norm_num)) hVM S v t

end HessianPotentialAndComparison

section HessianInteraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Gradient of an even differentiable function is odd: `∇W(-z) = -∇W(z)`. -/
theorem gradient_neg_of_even {W : E → ℝ} (hW : Differentiable ℝ W)
    (hW_even : ∀ z : E, W (-z) = W z) (z : E) : gradient W (-z) = -gradient W z := by
  have h1 := (hW (-z)).hasFDerivAt.comp z (-ContinuousLinearMap.id ℝ E).hasFDerivAt
  have h2 : HasFDerivAt (fun x ↦ W (-x)) (fderiv ℝ W z) z := by
    simpa only [hW_even] using (hW z).hasFDerivAt
  refine ext_inner_right ℝ fun u ↦ ?_
  have hc := DFunLike.congr_fun (h1.unique h2) u
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
    ← toDual_gradient, InnerProductSpace.toDual_apply_apply, map_neg] at hc
  rw [inner_neg_left]; linarith

omit [BorelSpace E] in
/-- Product integrability of `(x, y) ↦ W ((S + t • v) x - (S + t • v) y)` on `μ ⊗ μ`
(`example:hessian_interaction`). -/
theorem integrable_comp_sub_interaction {μ : WassersteinSpace 2 E} {W : E → ℝ} {M : ℝ}
    (hW₁ : Differentiable ℝ W) (hW₂ : Differentiable ℝ (gradient W))
    (hWM : ∀ z : E, ‖fderiv ℝ (gradient W) z‖ ≤ M)
    (S v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) (t : ℝ) :
    Integrable (fun p : E × E ↦
      W ((S + t • v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) p.1 -
        (S + t • v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) p.2))
      (((μ : ProbabilityMeasure E) : Measure E).prod ((μ : ProbabilityMeasure E) : Measure E)) := by
  obtain ⟨C, _, hC⟩ := norm_gradient_le_of_fderiv_gradient_le hW₂ hWM
  exact TauCeti.integrable_comp_of_norm_gradient_le hW₁ hC
    (((Lp.memLp (S + t • v)).comp_fst _).sub ((Lp.memLp (S + t • v)).comp_snd _))

omit [MeasurableSpace E] [BorelSpace E] in
private lemma fderiv_half_norm_sq_gradient (x : E) :
    gradient (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x = x ∧
      fderiv ℝ (gradient (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)) x =
        ContinuousLinearMap.id ℝ E := by
  have hg : gradient (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) = id := by
    ext z; simpa [one_div] using (TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) 0 z).gradient
  refine ⟨by rw [hg, id_eq], ?_⟩; rw [hg, fderiv_id]

omit [BorelSpace E] in
private lemma integrable_gradient_sub_slice {μ : Measure E} [IsProbabilityMeasure μ]
    {W : E → ℝ} {C : ℝ} (hW₂ : Differentiable ℝ (gradient W))
    (hC : ∀ z : E, ‖gradient W z‖ ≤ C * (1 + ‖z‖)) {T : Lp E 2 μ} (hC0 : 0 ≤ C) (x : E) :
    Integrable (fun y ↦ gradient W (T x - T y)) μ := by
  have hm := hW₂.continuous.comp_aestronglyMeasurable
    ((aestronglyMeasurable_const (b := T x)).sub (Lp.aestronglyMeasurable T))
  refine (((integrable_const (1 + ‖T x‖)).add ((Lp.memLp T).integrable one_le_two).norm).const_mul
    C).mono' hm (.of_forall fun y ↦ ?_)
  dsimp only [Pi.add_apply]
  exact (hC (T x - T y)).trans
    (mul_le_mul_of_nonneg_left (by linarith [norm_sub_le (T x) (T y)]) hC0)

omit [BorelSpace E] in
private lemma integrable_inner_gradient_sub_prod {μ : Measure E} [IsProbabilityMeasure μ]
    {W : E → ℝ} {C : ℝ} (hW₂ : Differentiable ℝ (gradient W))
    (hC : ∀ z : E, ‖gradient W z‖ ≤ C * (1 + ‖z‖)) (hC0 : 0 ≤ C) (T v : Lp E 2 μ) :
    Integrable (fun p : E × E ↦ ⟪gradient W (T p.1 - T p.2), v p.1⟫_ℝ) (μ.prod μ) := by
  have hm := aesm_real_inner (hW₂.continuous.comp_aestronglyMeasurable
    ((Lp.aestronglyMeasurable T).comp_fst.sub (Lp.aestronglyMeasurable T).comp_snd))
    (Lp.aestronglyMeasurable v).comp_fst
  have hdom : Integrable (fun p : E × E ↦
      C * (‖v p.1‖ + (‖T p.1‖ ^ 2 + ‖v p.1‖ ^ 2) / 2 + (‖T p.2‖ ^ 2 + ‖v p.1‖ ^ 2) / 2))
      (μ.prod μ) :=
    (((((Lp.memLp v).comp_fst μ).integrable one_le_two).norm.add
      (((l2_sq_norm_integrable T).comp_fst μ |>.add
        ((l2_sq_norm_integrable v).comp_fst μ)).div_const 2)).add
      (((l2_sq_norm_integrable T).comp_snd μ |>.add
        ((l2_sq_norm_integrable v).comp_fst μ)).div_const 2)).const_mul C
  refine hdom.mono' hm (.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs]
  have h1 := mul_le_mul_of_nonneg_right ((hC (T p.1 - T p.2)).trans
    (mul_le_mul_of_nonneg_left
      (by linarith [norm_sub_le (T p.1) (T p.2)] : 1 + ‖T p.1 - T p.2‖ ≤ 1 + ‖T p.1‖ + ‖T p.2‖)
      hC0))
    (norm_nonneg (v p.1))
  refine (abs_real_inner_le_norm _ _).trans (h1.trans ?_); rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (by nlinarith [sq_nonneg (‖T p.1‖ - ‖v p.1‖), sq_nonneg (‖T p.2‖ - ‖v p.1‖)]) hC0

omit [BorelSpace E] in
private lemma integral_inner_interaction_fubini {μ : Measure E} [IsProbabilityMeasure μ]
    {W : E → ℝ} {C : ℝ} (hW₂ : Differentiable ℝ (gradient W))
    (hC : ∀ z : E, ‖gradient W z‖ ≤ C * (1 + ‖z‖)) (hC0 : 0 ≤ C) (T v : Lp E 2 μ) :
    ∫ x, ⟪∫ y, gradient W (T x - T y) ∂μ, v x⟫_ℝ ∂μ =
      ∫ p : E × E, ⟪gradient W (T p.1 - T p.2), v p.1⟫_ℝ ∂(μ.prod μ) := by
  rw [integral_prod _ (integrable_inner_gradient_sub_prod hW₂ hC hC0 T v)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have hcomm := (innerSL ℝ (v x)).integral_comp_comm
    (integrable_gradient_sub_slice hW₂ hC (T := T) hC0 x)
  simpa only [innerSL_apply_apply, real_inner_comm] using hcomm.symm

private lemma integrable_fderiv_grad_prod_inner {μ : Measure E} [IsProbabilityMeasure μ]
    (W : E → ℝ) {M : ℝ} (hWM : ∀ z : E, ‖fderiv ℝ (gradient W) z‖ ≤ M) (T v : Lp E 2 μ) :
    Integrable (fun p : E × E ↦ ⟪fderiv ℝ (gradient W) (T p.1 - T p.2) (v p.1 - v p.2),
      v p.1⟫_ℝ) (μ.prod μ) := by
  have hM0 : 0 ≤ M := (norm_nonneg (fderiv ℝ (gradient W) 0)).trans (hWM 0)
  have hfd_meas : AEStronglyMeasurable (fun p : E × E ↦ fderiv ℝ (gradient W) (T p.1 - T p.2))
      (μ.prod μ) :=
    ((measurable_fderiv ℝ (gradient W)).comp_aemeasurable
      ((Lp.aestronglyMeasurable T).comp_fst.aemeasurable.sub
        (Lp.aestronglyMeasurable T).comp_snd.aemeasurable)).aestronglyMeasurable
  have hm := aesm_real_inner (aesm_clm_apply hfd_meas ((Lp.aestronglyMeasurable v).comp_fst.sub
    (Lp.aestronglyMeasurable v).comp_snd)) (Lp.aestronglyMeasurable v).comp_fst
  have hv1_sq := (l2_sq_norm_integrable v).comp_fst μ
  have hv2_sq := (l2_sq_norm_integrable v).comp_snd μ
  refine ((hv1_sq.add ((hv2_sq.add hv1_sq).div_const 2)).const_mul M).mono' hm
    (.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs]
  have h1 := (ContinuousLinearMap.le_opNorm
    (fderiv ℝ (gradient W) (T p.1 - T p.2)) (v p.1 - v p.2)).trans
    (mul_le_mul_of_nonneg_right (hWM _) (norm_nonneg _))
  have h2 : ‖v p.1 - v p.2‖ * ‖v p.1‖ ≤ ‖v p.1‖ ^ 2 + (‖v p.2‖ ^ 2 + ‖v p.1‖ ^ 2) / 2 := by
    nlinarith [norm_sub_le (v p.1) (v p.2), sq_nonneg (‖v p.2‖ - ‖v p.1‖), norm_nonneg (v p.1)]
  have h3 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (v p.1))
  dsimp only [Pi.add_apply]
  nlinarith [abs_real_inner_le_norm (fderiv ℝ (gradient W) (T p.1 - T p.2) (v p.1 - v p.2))
    (v p.1), hM0]

private lemma integrable_fderiv_grad_slice {μ : Measure E} {W : E → ℝ} {M : ℝ}
    [IsProbabilityMeasure μ] (hWM : ∀ z : E, ‖fderiv ℝ (gradient W) z‖ ≤ M)
    (T : Lp E 2 μ) (x : E) :
    Integrable (fun y ↦ fderiv ℝ (gradient W) (T x - T y)) μ :=
  (integrable_const M).mono'
    ((measurable_fderiv ℝ (gradient W)).comp_aemeasurable
      (aemeasurable_const.sub (Lp.aestronglyMeasurable T).aemeasurable)).aestronglyMeasurable
    (.of_forall fun _ ↦ hWM _)

private lemma integrable_fderiv_grad_apply_v {μ : Measure E} [IsProbabilityMeasure μ]
    {W : E → ℝ} {M : ℝ} (hWM : ∀ z : E, ‖fderiv ℝ (gradient W) z‖ ≤ M)
    (T v : Lp E 2 μ) (x : E) :
    Integrable (fun y ↦ fderiv ℝ (gradient W) (T x - T y) (v y)) μ := by
  have hm := aesm_clm_apply (integrable_fderiv_grad_slice hWM T x).aestronglyMeasurable
    (Lp.aestronglyMeasurable v)
  refine ((((Lp.memLp v).integrable one_le_two).norm).const_mul M).mono' hm (.of_forall fun y ↦ ?_)
  exact (ContinuousLinearMap.le_opNorm _ (v y)).trans
    (mul_le_mul_of_nonneg_right (hWM _) (norm_nonneg _))

omit [BorelSpace E] in
/-- First derivative of interaction energy `(1 / 2) * ∫∫ W ((S + s • v) x - (S + s • v) y) dμ dμ`
(`example:hessian_interaction`, `background_wasserstein.tex:147-156`). -/
theorem hasDerivAt_integral_interaction_add_smul {μ : WassersteinSpace 2 E} {W : E → ℝ} {M : ℝ}
    (hW_even : ∀ z : E, W (-z) = W z) (hW₁ : Differentiable ℝ W)
    (hW₂ : Differentiable ℝ (gradient W)) (hWM : ∀ z : E, ‖fderiv ℝ (gradient W) z‖ ≤ M)
    (S v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ (1 / 2 : ℝ) *
        ∫ p : E × E, W ((S + s • v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) p.1 -
          (S + s • v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) p.2)
          ∂(((μ : ProbabilityMeasure E) : Measure E).prod
            ((μ : ProbabilityMeasure E) : Measure E)))
      (∫ x, ⟪∫ y, gradient W ((S + t • v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) x -
        (S + t • v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) y)
        ∂((μ : ProbabilityMeasure E) : Measure E), v x⟫_ℝ
        ∂((μ : ProbabilityMeasure E) : Measure E)) t := by
  obtain ⟨C, hC0, hC⟩ := norm_gradient_le_of_fderiv_gradient_le hW₂ hWM
  have hcongr_lhs :
      (fun s : ℝ ↦ (1 / 2 : ℝ) *
        ∫ p : E × E, W ((S + s • v : Lp E 2 _) p.1 - (S + s • v : Lp E 2 _) p.2)
          ∂(((μ : ProbabilityMeasure E) : Measure E).prod
            ((μ : ProbabilityMeasure E) : Measure E))) =
        fun s : ℝ ↦ (1 / 2 : ℝ) *
          ∫ p : E × E, W ((S p.1 + s • v p.1) - (S p.2 + s • v p.2))
            ∂(((μ : ProbabilityMeasure E) : Measure E).prod
              ((μ : ProbabilityMeasure E) : Measure E)) := by
    ext s; congr 1
    exact integral_congr_ae ((prod_sub_add_smul_ae_eq S v s).mono fun _ hp ↦ by
      dsimp at hp ⊢; erw [hp])
  rw [hcongr_lhs]
  have hA : MemLp (fun p : E × E ↦ S p.1 - S p.2) 2
      (((μ : ProbabilityMeasure E) : Measure E).prod ((μ : ProbabilityMeasure E) : Measure E)) :=
    ((Lp.memLp S).comp_fst _).sub ((Lp.memLp S).comp_snd _)
  have hB : MemLp (fun p : E × E ↦ v p.1 - v p.2) 2
      (((μ : ProbabilityMeasure E) : Measure E).prod ((μ : ProbabilityMeasure E) : Measure E)) :=
    ((Lp.memLp v).comp_fst _).sub ((Lp.memLp v).comp_snd _)
  have hbase := hasDerivAt_integral_comp_add_smul_memLp hW₁ hW₂.continuous hC0 hC hA hB t
  have hbase_eq : (fun s : ℝ ↦ ∫ p : E × E, W ((S p.1 - S p.2) + s • (v p.1 - v p.2))
        ∂(((μ : ProbabilityMeasure E) : Measure E).prod
          ((μ : ProbabilityMeasure E) : Measure E))) =
      fun s : ℝ ↦ ∫ p : E × E, W ((S p.1 + s • v p.1) - (S p.2 + s • v p.2))
        ∂(((μ : ProbabilityMeasure E) : Measure E).prod
          ((μ : ProbabilityMeasure E) : Measure E)) :=
    funext fun s ↦ by congr 1; ext p; congr 1; module
  rw [hbase_eq] at hbase
  have hderiv := hbase.const_mul (1 / 2 : ℝ)
  have hderiv_eq : (1 / 2 : ℝ) * ∫ p : E × E,
        ⟪gradient W ((S p.1 - S p.2) + t • (v p.1 - v p.2)), v p.1 - v p.2⟫_ℝ
          ∂(((μ : ProbabilityMeasure E) : Measure E).prod
            ((μ : ProbabilityMeasure E) : Measure E)) =
      ∫ x, ⟪∫ y, gradient W ((S + t • v : Lp E 2 _) x - (S + t • v : Lp E 2 _) y)
          ∂((μ : ProbabilityMeasure E) : Measure E), v x⟫_ℝ
        ∂((μ : ProbabilityMeasure E) : Measure E) := by
    rw [integral_inner_interaction_fubini hW₂ hC hC0 (S + t • v) v]
    have heq_f' : ∫ p : E × E,
          ⟪gradient W ((S p.1 - S p.2) + t • (v p.1 - v p.2)), v p.1 - v p.2⟫_ℝ
            ∂(((μ : ProbabilityMeasure E) : Measure E).prod
              ((μ : ProbabilityMeasure E) : Measure E)) =
        ∫ p : E × E, ⟪gradient W ((S + t • v : Lp E 2 _) p.1 - (S + t • v : Lp E 2 _) p.2),
          v p.1 - v p.2⟫_ℝ ∂(((μ : ProbabilityMeasure E) : Measure E).prod
            ((μ : ProbabilityMeasure E) : Measure E)) := by
      refine integral_congr_ae ((prod_sub_add_smul_ae_eq S v t).symm.mono fun p hp ↦ ?_)
      dsimp at hp ⊢
      rw [show (S p.1 - S p.2) + t • (v p.1 - v p.2) = (S p.1 + t • v p.1) - (S p.2 + t • v p.2) by
        module]; erw [hp]
    rw [heq_f']
    have h1_int := integrable_inner_gradient_sub_prod hW₂ hC hC0 (S + t • v) v
    have hneg : (fun p : E × E ↦
        ⟪gradient W ((S + t • v : Lp E 2 _) p.1 - (S + t • v : Lp E 2 _) p.2), v p.2⟫_ℝ) =
        fun p : E × E ↦ -⟪gradient W ((S + t • v : Lp E 2 _) p.swap.1 -
          (S + t • v : Lp E 2 _) p.swap.2), v p.swap.1⟫_ℝ := funext fun p ↦ by
      simp only [Prod.fst_swap, Prod.snd_swap,
        ← neg_sub ((S + t • v : Lp E 2 _) p.1) ((S + t • v : Lp E 2 _) p.2),
        gradient_neg_of_even hW₁ hW_even, inner_neg_left, neg_neg]
    have hmp_sw := Measure.measurePreserving_swap
      (μ := ((μ : ProbabilityMeasure E) : Measure E))
      (ν := ((μ : ProbabilityMeasure E) : Measure E))
    have hme := (MeasurableEquiv.prodComm (α := E) (β := E)).measurableEmbedding
    have h2_int : Integrable (fun p : E × E ↦
        ⟪gradient W ((S + t • v : Lp E 2 _) p.1 - (S + t • v : Lp E 2 _) p.2), v p.2⟫_ℝ)
        (((μ : ProbabilityMeasure E) : Measure E).prod
          ((μ : ProbabilityMeasure E) : Measure E)) :=
      hneg ▸ ((hmp_sw.integrable_comp_emb hme).2 h1_int).neg
    have hswap : ∫ p : E × E,
        ⟪gradient W ((S + t • v : Lp E 2 _) p.1 - (S + t • v : Lp E 2 _) p.2), v p.2⟫_ℝ
        ∂(((μ : ProbabilityMeasure E) : Measure E).prod
          ((μ : ProbabilityMeasure E) : Measure E)) =
        -∫ p : E × E,
          ⟪gradient W ((S + t • v : Lp E 2 _) p.1 - (S + t • v : Lp E 2 _) p.2), v p.1⟫_ℝ
          ∂(((μ : ProbabilityMeasure E) : Measure E).prod
            ((μ : ProbabilityMeasure E) : Measure E)) := by
      rw [hneg, integral_neg]; congr 1
      exact hmp_sw.integral_comp hme (fun p : E × E ↦
        ⟪gradient W ((S + t • v : Lp E 2 _) p.1 - (S + t • v : Lp E 2 _) p.2), v p.1⟫_ℝ)
    have hsplit : (fun p : E × E ↦
        ⟪gradient W ((S + t • v : Lp E 2 _) p.1 - (S + t • v : Lp E 2 _) p.2),
          v p.1 - v p.2⟫_ℝ) =
        fun p : E × E ↦
          ⟪gradient W ((S + t • v : Lp E 2 _) p.1 - (S + t • v : Lp E 2 _) p.2), v p.1⟫_ℝ -
          ⟪gradient W ((S + t • v : Lp E 2 _) p.1 - (S + t • v : Lp E 2 _) p.2), v p.2⟫_ℝ :=
      funext fun p ↦ inner_sub_right _ _ _
    rw [hsplit, integral_sub h1_int h2_int, hswap]; ring
  rwa [hderiv_eq] at hderiv

/-- Second derivative of interaction energy along `S + s • v` (`example:hessian_interaction`,
`background_wasserstein.tex:147-156`). -/
theorem hasDerivAt_integral_inner_interaction_add_smul {μ : WassersteinSpace 2 E} {W : E → ℝ}
    {M : ℝ} (hW₂ : Differentiable ℝ (gradient W)) (hWM : ∀ z : E, ‖fderiv ℝ (gradient W) z‖ ≤ M)
    (S v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ ∫ x, ⟪∫ y, gradient W
        ((S + s • v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) x -
          (S + s • v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) y)
        ∂((μ : ProbabilityMeasure E) : Measure E), v x⟫_ℝ
        ∂((μ : ProbabilityMeasure E) : Measure E))
      (∫ p : E × E, ⟪fderiv ℝ (gradient W)
        ((S + t • v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) p.1 -
          (S + t • v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) p.2)
        (v p.1 - v p.2), v p.1⟫_ℝ
        ∂(((μ : ProbabilityMeasure E) : Measure E).prod
          ((μ : ProbabilityMeasure E) : Measure E))) t := by
  obtain ⟨C, hC0, hC⟩ := norm_gradient_le_of_fderiv_gradient_le hW₂ hWM
  have hcongr_lhs :
      (fun s : ℝ ↦ ∫ x, ⟪∫ y, gradient W ((S + s • v : Lp E 2 _) x -
        (S + s • v : Lp E 2 _) y) ∂((μ : ProbabilityMeasure E) : Measure E), v x⟫_ℝ
        ∂((μ : ProbabilityMeasure E) : Measure E)) =
        fun s : ℝ ↦ ∫ p : E × E, ⟪gradient W ((S p.1 - S p.2) + s • (v p.1 - v p.2)),
          v p.1⟫_ℝ ∂(((μ : ProbabilityMeasure E) : Measure E).prod
            ((μ : ProbabilityMeasure E) : Measure E)) := by
    ext s
    rw [integral_inner_interaction_fubini hW₂ hC hC0 (S + s • v) v]
    refine integral_congr_ae ((prod_sub_add_smul_ae_eq S v s).mono fun p hp ↦ ?_)
    dsimp at hp ⊢
    rw [show (S p.1 - S p.2) + s • (v p.1 - v p.2) = (S p.1 + s • v p.1) - (S p.2 + s • v p.2) by
      module]; erw [hp]
  have hcongr_rhs :
      ∫ p : E × E, ⟪fderiv ℝ (gradient W) ((S + t • v : Lp E 2 _) p.1 -
          (S + t • v : Lp E 2 _) p.2) (v p.1 - v p.2), v p.1⟫_ℝ
        ∂(((μ : ProbabilityMeasure E) : Measure E).prod
          ((μ : ProbabilityMeasure E) : Measure E)) =
        ∫ p : E × E, ⟪fderiv ℝ (gradient W) ((S p.1 - S p.2) + t • (v p.1 - v p.2))
          (v p.1 - v p.2), v p.1⟫_ℝ ∂(((μ : ProbabilityMeasure E) : Measure E).prod
            ((μ : ProbabilityMeasure E) : Measure E)) := by
    refine integral_congr_ae ((prod_sub_add_smul_ae_eq S v t).mono fun p hp ↦ ?_)
    dsimp at hp ⊢
    rw [show (S p.1 - S p.2) + t • (v p.1 - v p.2) = (S p.1 + t • v p.1) - (S p.2 + t • v p.2) by
      module]; erw [hp]
  rw [hcongr_lhs, hcongr_rhs]
  exact hasDerivAt_integral_inner_grad_add_smul_memLp hW₂ hWM hC0 hC
    (((Lp.memLp S).comp_fst _).sub ((Lp.memLp S).comp_snd _))
    (((Lp.memLp v).comp_fst _).sub ((Lp.memLp v).comp_snd _)) ((Lp.memLp v).comp_fst _) t

/-- Operator identity for the interaction energy Hessian (`example:hessian_interaction`,
`background_wasserstein.tex:150-154`): pairing
`(∫ y, ∇² W (T x - T y) dμ)(v x) - ∫ y, ∇² W (T x - T y) (v y) dμ` with `v x` yields
`∫∫ ⟪∇² W (T x - T y)(v x - v y), v x⟫ dμ dμ`. -/
theorem integral_inner_hessianInteraction_eq {μ : Measure E} [IsProbabilityMeasure μ]
    {W : E → ℝ} {M : ℝ} (hWM : ∀ z : E, ‖fderiv ℝ (gradient W) z‖ ≤ M) (T v : Lp E 2 μ) :
    ∫ x, ⟪(∫ y, fderiv ℝ (gradient W) (T x - T y) ∂μ) (v x) -
        ∫ y, fderiv ℝ (gradient W) (T x - T y) (v y) ∂μ, v x⟫_ℝ ∂μ =
      ∫ p : E × E, ⟪fderiv ℝ (gradient W) (T p.1 - T p.2) (v p.1 - v p.2), v p.1⟫_ℝ
        ∂(μ.prod μ) := by
  rw [integral_prod _ (integrable_fderiv_grad_prod_inner W hWM T v)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  have hfd_slice := integrable_fderiv_grad_slice hWM T x
  have hfd_vy := integrable_fderiv_grad_apply_v hWM T v x
  have hfd_vx : Integrable (fun y ↦ fderiv ℝ (gradient W) (T x - T y) (v x)) μ :=
    (ContinuousLinearMap.applyₗ E (RingHom.id ℝ) (v x)).integrable_comp hfd_slice
  have happly : (∫ y, fderiv ℝ (gradient W) (T x - T y) ∂μ) (v x) =
      ∫ y, fderiv ℝ (gradient W) (T x - T y) (v x) ∂μ :=
    ((ContinuousLinearMap.applyₗ E (RingHom.id ℝ) (v x)).integral_comp_comm hfd_slice).symm
  rw [happly, ← integral_sub hfd_vx hfd_vy,
    show (fun y ↦ fderiv ℝ (gradient W) (T x - T y) (v x) -
      fderiv ℝ (gradient W) (T x - T y) (v y)) =
      fun y ↦ fderiv ℝ (gradient W) (T x - T y) (v x - v y) from
      funext fun _ ↦ (map_sub _ _ _).symm]
  have hcomm := (innerSL ℝ (v x)).integral_comp_comm
    ((hfd_vx.sub hfd_vy).congr (.of_forall fun y ↦ (map_sub _ (v x) (v y)).symm))
  simpa only [innerSL_apply_apply, real_inner_comm] using hcomm.symm

/-- Interaction-energy Hessian operator on `Lp E 2 μ` (`example:hessian_interaction`,
`background_wasserstein.tex:150`). -/
def hessianInteractionOp {μ : WassersteinSpace 2 E} (W : E → ℝ) {M : ℝ}
    (_hW₂ : Differentiable ℝ (gradient W)) (hWM : ∀ z : E, ‖fderiv ℝ (gradient W) z‖ ≤ M)
    (T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) →L[ℝ]
      Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) :=
  let hM0 : 0 ≤ M := (norm_nonneg (fderiv ℝ (gradient W) 0)).trans (hWM 0)
  accFreeHessianOp ((μ : ProbabilityMeasure E) : Measure E) (C₂ := M)
    (fun x ↦ ∫ y, fderiv ℝ (gradient W) (T x - T y) ∂((μ : ProbabilityMeasure E) : Measure E))
    (fun x y ↦ -fderiv ℝ (gradient W) (T x - T y))
    (by
      have hfd : AEStronglyMeasurable (fun p : E × E ↦ fderiv ℝ (gradient W) (T p.1 - T p.2))
          (((μ : ProbabilityMeasure E) : Measure E).prod
            ((μ : ProbabilityMeasure E) : Measure E)) :=
        ((measurable_fderiv ℝ (gradient W)).comp_aemeasurable
          ((Lp.aestronglyMeasurable T).comp_fst.aemeasurable.sub
            (Lp.aestronglyMeasurable T).comp_snd.aemeasurable)).aestronglyMeasurable
      exact hfd.integral_prod_right')
    ((((measurable_fderiv ℝ (gradient W)).neg).comp_aemeasurable
      ((Lp.aestronglyMeasurable T).comp_fst.aemeasurable.sub
        (Lp.aestronglyMeasurable T).comp_snd.aemeasurable)).aestronglyMeasurable)
    hM0
    (fun x ↦ (norm_integral_le_integral_norm _).trans <| by
      have hm : AEStronglyMeasurable (fun y ↦ ‖fderiv ℝ (gradient W) (T x - T y)‖)
          ((μ : ProbabilityMeasure E) : Measure E) :=
        ((measurable_fderiv ℝ (gradient W)).comp_aemeasurable (aemeasurable_const.sub
          (Lp.aestronglyMeasurable T).aemeasurable)).norm.aestronglyMeasurable
      have hint : Integrable (fun y ↦ ‖fderiv ℝ (gradient W) (T x - T y)‖)
          ((μ : ProbabilityMeasure E) : Measure E) :=
        (integrable_const M).mono' hm (.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hWM _)
      calc ∫ y, ‖fderiv ℝ (gradient W) (T x - T y)‖ ∂((μ : ProbabilityMeasure E) : Measure E)
          ≤ ∫ _, M ∂((μ : ProbabilityMeasure E) : Measure E) :=
            integral_mono hint (integrable_const M) fun _ ↦ hWM _
        _ = M := by simp)
    (fun _ _ ↦ by rw [norm_neg]; exact hWM _)

/-- Inner product of `hessianInteractionOp` with `v` equals the double integral in
`example:hessian_interaction`. -/
theorem inner_hessianInteractionOp {μ : WassersteinSpace 2 E} {W : E → ℝ} {M : ℝ}
    (hW₂ : Differentiable ℝ (gradient W)) (hWM : ∀ z : E, ‖fderiv ℝ (gradient W) z‖ ≤ M)
    (T v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    ⟪hessianInteractionOp W hW₂ hWM T v, v⟫_ℝ =
      ∫ p : E × E, ⟪fderiv ℝ (gradient W) (T p.1 - T p.2) (v p.1 - v p.2), v p.1⟫_ℝ
        ∂(((μ : ProbabilityMeasure E) : Measure E).prod
          ((μ : ProbabilityMeasure E) : Measure E)) := by
  dsimp only [hessianInteractionOp]
  erw [inner_accFreeHessianOp, ← integral_inner_hessianInteraction_eq hWM T v]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have hneg : (fun y ↦ (-fderiv ℝ (gradient W) (T x - T y)) (v y)) =
      fun y ↦ -(fderiv ℝ (gradient W) (T x - T y) (v y)) := funext fun _ ↦ by simp
  simp_rw [hneg]
  rw [integral_neg, neg_add_eq_sub]

/-- Interaction energy satisfies `HasAccFreeHessianAt` with `hessianInteractionOp`
(`example:hessian_interaction`). -/
theorem hasAccFreeHessianAt_interactionEnergy {μ : WassersteinSpace 2 E} {W : E → ℝ} {M : ℝ}
    (hW_even : ∀ z : E, W (-z) = W z) (hW₁ : Differentiable ℝ W)
    (hW₂ : Differentiable ℝ (gradient W)) (hWM : ∀ z : E, ‖fderiv ℝ (gradient W) z‖ ≤ M)
    (S v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) (t : ℝ) :
    HasAccFreeHessianAt
      (fun ν : WassersteinSpace 2 E ↦
        (TauCeti.interactionEnergy (fun p : E × E ↦ W (p.1 - p.2))
          ((ν : ProbabilityMeasure E) : Measure E)).toReal)
      μ S v t (hessianInteractionOp W hW₂ hWM (S + t • v)) := by
  have hie (s : ℝ) :
      (TauCeti.interactionEnergy (fun p : E × E ↦ W (p.1 - p.2))
        ((pushforwardMeasure μ (S + s • v) : ProbabilityMeasure E) : Measure E)).toReal =
        (1 / 2 : ℝ) * ∫ p : E × E,
          W ((S + s • v : Lp E 2 _) p.1 - (S + s • v : Lp E 2 _) p.2)
          ∂(((μ : ProbabilityMeasure E) : Measure E).prod
            ((μ : ProbabilityMeasure E) : Measure E)) :=
    interactionEnergy_pushforward_eq hW₁.continuous
      (integrable_comp_sub_interaction hW₁ hW₂ hWM S v s)
  simp only [hasAccFreeHessianAt_iff, hie]
  refine ⟨fun s ↦ ∫ x, ⟪∫ y, gradient W ((S + s • v : Lp E 2 _) x -
      (S + s • v : Lp E 2 _) y) ∂((μ : ProbabilityMeasure E) : Measure E), v x⟫_ℝ
      ∂((μ : ProbabilityMeasure E) : Measure E),
    .of_forall fun s ↦ hasDerivAt_integral_interaction_add_smul hW_even hW₁ hW₂ hWM S v s, ?_⟩
  rw [inner_hessianInteractionOp]
  exact hasDerivAt_integral_inner_interaction_add_smul hW₂ hWM S v t

end HessianInteraction

section RelativeHessianComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Equivalence of the interaction-vs-potential Hessian comparison inequality
(`appendix/relative_convexity.tex:229-233`). -/
theorem hessianComparison_interaction_potential_iff {μ : Measure E} [IsProbabilityMeasure μ]
    {W V : E → ℝ} {MW MV : ℝ}
    (hWM : ∀ z : E, ‖fderiv ℝ (gradient W) z‖ ≤ MW)
    (hVM : ∀ z : E, ‖fderiv ℝ (gradient V) z‖ ≤ MV)
    (T v : Lp E 2 μ) (β : ℝ) :
    (∫ p : E × E, ⟪fderiv ℝ (gradient W) (T p.1 - T p.2) (v p.1 - v p.2), v p.1⟫_ℝ
        ∂(μ.prod μ) ≤
      β * ∫ x, ⟪fderiv ℝ (gradient V) (T x) (v x), v x⟫_ℝ ∂μ) ↔
      ∫ x, ⟪v x, ∫ y, ((fderiv ℝ (gradient W) (T x - T y) - β • fderiv ℝ (gradient V) (T x))
        (v x) - fderiv ℝ (gradient W) (T x - T y) (v y)) ∂μ⟫_ℝ ∂μ ≤ 0 := by
  have hMW0 : 0 ≤ MW := (norm_nonneg (fderiv ℝ (gradient W) 0)).trans (hWM 0)
  have hV_int := integrable_fderiv_grad_inner hVM T v
  have hW_int : Integrable (fun x ↦
      ⟪(∫ y, fderiv ℝ (gradient W) (T x - T y) ∂μ) (v x) -
        ∫ y, fderiv ℝ (gradient W) (T x - T y) (v y) ∂μ, v x⟫_ℝ) μ := by
    have hfd : AEStronglyMeasurable (fun p : E × E ↦ fderiv ℝ (gradient W) (T p.1 - T p.2))
        (μ.prod μ) :=
      ((measurable_fderiv ℝ (gradient W)).comp_aemeasurable
        ((Lp.aestronglyMeasurable T).comp_fst.aemeasurable.sub
          (Lp.aestronglyMeasurable T).comp_snd.aemeasurable)).aestronglyMeasurable
    have hm1 := aesm_clm_apply hfd.integral_prod_right' (Lp.aestronglyMeasurable v)
    have hm2 := aestronglyMeasurable_integral_apply
      (K := fun x y ↦ fderiv ℝ (gradient W) (T x - T y)) hfd (Lp.aestronglyMeasurable v)
    have hv_norm : Integrable (fun y ↦ ‖v y‖) μ := ((Lp.memLp v).integrable one_le_two).norm
    refine ((hv_norm.const_mul (MW * ∫ y, ‖v y‖ ∂μ)).add
      ((l2_sq_norm_integrable v).const_mul MW)).mono'
      (aesm_real_inner (hm1.sub hm2) (Lp.aestronglyMeasurable v)) (.of_forall fun x ↦ ?_)
    have hbd_int : ‖∫ y, fderiv ℝ (gradient W) (T x - T y) ∂μ‖ ≤ MW := by
      refine (norm_integral_le_integral_norm _).trans ?_
      calc ∫ y, ‖fderiv ℝ (gradient W) (T x - T y)‖ ∂μ ≤ ∫ _, MW ∂μ :=
            integral_mono (integrable_fderiv_grad_slice hWM T x).norm
              (integrable_const MW) fun _ ↦ hWM _
        _ = MW := by simp
    have hbd_vy : ‖∫ y, fderiv ℝ (gradient W) (T x - T y) (v y) ∂μ‖ ≤ MW * ∫ y, ‖v y‖ ∂μ := by
      refine (norm_integral_le_integral_norm _).trans ?_; rw [← integral_const_mul]
      exact integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (hv_norm.const_mul MW)
        (.of_forall fun y ↦ (ContinuousLinearMap.le_opNorm _ (v y)).trans
          (mul_le_mul_of_nonneg_right (hWM _) (norm_nonneg _)))
    have hbd_sub := (norm_sub_le _ _).trans
      (add_le_add ((ContinuousLinearMap.le_opNorm _ (v x)).trans
        (mul_le_mul_of_nonneg_right hbd_int (norm_nonneg _))) hbd_vy)
    rw [Real.norm_eq_abs]
    have hmul := mul_le_mul_of_nonneg_right hbd_sub (norm_nonneg (v x))
    dsimp only [Pi.add_apply]
    linarith [abs_real_inner_le_norm
      ((∫ y, fderiv ℝ (gradient W) (T x - T y) ∂μ) (v x) -
        ∫ y, fderiv ℝ (gradient W) (T x - T y) (v y) ∂μ) (v x)]
  rw [← integral_inner_hessianInteraction_eq hWM T v, ← integral_const_mul, ← sub_nonpos,
    ← integral_sub hW_int (hV_int.const_mul β)]
  have heq : (fun x ↦
      ⟪(∫ y, fderiv ℝ (gradient W) (T x - T y) ∂μ) (v x) -
          ∫ y, fderiv ℝ (gradient W) (T x - T y) (v y) ∂μ, v x⟫_ℝ -
        β * ⟪fderiv ℝ (gradient V) (T x) (v x), v x⟫_ℝ) =
      fun x ↦ ⟪v x, ∫ y, ((fderiv ℝ (gradient W) (T x - T y) - β • fderiv ℝ (gradient V) (T x))
        (v x) - fderiv ℝ (gradient W) (T x - T y) (v y)) ∂μ⟫_ℝ := funext fun x ↦ by
    have hfd_slice := integrable_fderiv_grad_slice hWM T x
    have hfd_vx : Integrable (fun y ↦ fderiv ℝ (gradient W) (T x - T y) (v x)) μ :=
      (ContinuousLinearMap.applyₗ E (RingHom.id ℝ) (v x)).integrable_comp hfd_slice
    have hfd_vy := integrable_fderiv_grad_apply_v hWM T v x
    have happly : (∫ y, fderiv ℝ (gradient W) (T x - T y) ∂μ) (v x) =
        ∫ y, fderiv ℝ (gradient W) (T x - T y) (v x) ∂μ :=
      ((ContinuousLinearMap.applyₗ E (RingHom.id ℝ) (v x)).integral_comp_comm hfd_slice).symm
    have hconst : ∫ _ : E, (β • fderiv ℝ (gradient V) (T x)) (v x) ∂μ =
        β • fderiv ℝ (gradient V) (T x) (v x) := by simp
    have hsub_in : (fun y ↦ (fderiv ℝ (gradient W) (T x - T y) -
        β • fderiv ℝ (gradient V) (T x)) (v x) - fderiv ℝ (gradient W) (T x - T y) (v y)) =
        fun y ↦ (fderiv ℝ (gradient W) (T x - T y) (v x) -
          fderiv ℝ (gradient W) (T x - T y) (v y)) -
          (β • fderiv ℝ (gradient V) (T x)) (v x) := funext fun _ ↦ by
      simp only [sub_apply]; abel
    rw [hsub_in, integral_sub
        (f := fun y ↦ fderiv ℝ (gradient W) (T x - T y) (v x) -
          fderiv ℝ (gradient W) (T x - T y) (v y))
        (g := fun _ ↦ (β • fderiv ℝ (gradient V) (T x)) (v x))
        (hfd_vx.sub hfd_vy) (integrable_const _),
      integral_sub hfd_vx hfd_vy, hconst, ← happly, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_smul_right]
    rw [real_inner_comm ((∫ y, fderiv ℝ (gradient W) (T x - T y) ∂μ) (v x)) (v x),
      real_inner_comm (∫ y, fderiv ℝ (gradient W) (T x - T y) (v y) ∂μ) (v x),
      real_inner_comm (fderiv ℝ (gradient V) (T x) (v x)) (v x)]
  rw [heq]

/-- Quadratic interaction kernel `W(x) = (1 / 2) ‖x‖²` Hessian comparison
(`appendix/relative_convexity.tex:236`): if `⟪v x, v x⟫_ℝ ≤ β * ⟪∇² V (T x) (v x), v x⟫_ℝ`,
then `⟪H_W v, v⟫_ℝ ≤ β * ⟪H_V v, v⟫_ℝ`. -/
theorem quadraticInteraction_hessian_le_potential {μ : WassersteinSpace 2 E}
    {V : E → ℝ} {M : ℝ} (hVM : ∀ z : E, ‖fderiv ℝ (gradient V) z‖ ≤ M)
    (T v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) {β : ℝ}
    (hcoer : ∀ x : E, ⟪v x, v x⟫_ℝ ≤ β * ⟪fderiv ℝ (gradient V) (T x) (v x), v x⟫_ℝ) :
    ⟪hessianInteractionOp (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
        (by
          have : gradient (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) = id :=
            funext fun z ↦ (fderiv_half_norm_sq_gradient z).1
          rw [this]; exact differentiable_id)
        (M := 1)
        (fun z ↦ by rw [(fderiv_half_norm_sq_gradient z).2]; exact ContinuousLinearMap.norm_id_le)
        T v, v⟫_ℝ ≤
      β * ⟪hessianPotentialOp V hVM T v, v⟫_ℝ := by
  rw [inner_hessianInteractionOp, inner_hessianPotentialOp]
  have hid : (fun p : E × E ↦ ⟪fderiv ℝ (gradient (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2))
      (T p.1 - T p.2) (v p.1 - v p.2), v p.1⟫_ℝ) =
      fun p : E × E ↦ ⟪v p.1 - v p.2, v p.1⟫_ℝ := funext fun p ↦ by
    rw [(fderiv_half_norm_sq_gradient _).2, ContinuousLinearMap.id_apply]
  rw [hid]
  have hvv_int : Integrable (fun x ↦ ⟪v x, v x⟫_ℝ) ((μ : ProbabilityMeasure E) : Measure E) :=
    (l2_sq_norm_integrable v).congr (.of_forall fun x ↦ (real_inner_self_eq_norm_sq (v x)).symm)
  have hv21 : Integrable (fun p : E × E ↦ ⟪v p.2, v p.1⟫_ℝ)
      (((μ : ProbabilityMeasure E) : Measure E).prod ((μ : ProbabilityMeasure E) : Measure E)) := by
    have hm := aesm_real_inner (Lp.aestronglyMeasurable v).comp_snd
      (Lp.aestronglyMeasurable v).comp_fst
    refine ((((l2_sq_norm_integrable v).comp_fst _).add
      ((l2_sq_norm_integrable v).comp_snd _)).div_const 2).mono' hm (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
    nlinarith [abs_real_inner_le_norm (v p.2) (v p.1), sq_nonneg (‖v p.1‖ - ‖v p.2‖)]
  have hint_mean : ∫ p : E × E, ⟪v p.2, v p.1⟫_ℝ
        ∂(((μ : ProbabilityMeasure E) : Measure E).prod
          ((μ : ProbabilityMeasure E) : Measure E)) =
      ‖∫ x, v x ∂((μ : ProbabilityMeasure E) : Measure E)‖ ^ 2 := by
    rw [integral_prod _ hv21, ← real_inner_self_eq_norm_sq]
    have hv_int : Integrable v ((μ : ProbabilityMeasure E) : Measure E) :=
      (Lp.memLp v).integrable one_le_two
    have hrow : (fun x ↦ ∫ y, ⟪v y, v x⟫_ℝ ∂((μ : ProbabilityMeasure E) : Measure E)) =
        fun x ↦ ⟪∫ y, v y ∂((μ : ProbabilityMeasure E) : Measure E), v x⟫_ℝ := funext fun x ↦ by
      have hcomm := (innerSL ℝ (v x)).integral_comp_comm hv_int
      simp only [innerSL_apply_apply] at hcomm
      have hflip : ∫ y, ⟪v y, v x⟫_ℝ ∂((μ : ProbabilityMeasure E) : Measure E) =
          ∫ y, ⟪v x, v y⟫_ℝ ∂((μ : ProbabilityMeasure E) : Measure E) :=
        integral_congr_ae (.of_forall fun y ↦ real_inner_comm (v x) (v y))
      rw [hflip, hcomm, real_inner_comm]
    rw [hrow]
    have hcomm2 :=
      (innerSL ℝ (∫ y, v y ∂((μ : ProbabilityMeasure E) : Measure E))).integral_comp_comm hv_int
    simpa only [innerSL_apply_apply] using hcomm2
  have hfst : ∫ p : E × E, ⟪v p.1, v p.1⟫_ℝ
        ∂(((μ : ProbabilityMeasure E) : Measure E).prod
          ((μ : ProbabilityMeasure E) : Measure E)) =
      ∫ x, ⟪v x, v x⟫_ℝ ∂((μ : ProbabilityMeasure E) : Measure E) := by
    rw [integral_prod _ (hvv_int.comp_fst _)]; simp
  have hw_le : ∫ p : E × E, ⟪v p.1 - v p.2, v p.1⟫_ℝ
        ∂(((μ : ProbabilityMeasure E) : Measure E).prod
          ((μ : ProbabilityMeasure E) : Measure E)) ≤
      ∫ x, ⟪v x, v x⟫_ℝ ∂((μ : ProbabilityMeasure E) : Measure E) := by
    rw [show (fun p : E × E ↦ ⟪v p.1 - v p.2, v p.1⟫_ℝ) =
        fun p : E × E ↦ ⟪v p.1, v p.1⟫_ℝ - ⟪v p.2, v p.1⟫_ℝ from
      funext fun _ ↦ inner_sub_left _ _ _, integral_sub (hvv_int.comp_fst _) hv21,
      hfst, hint_mean]
    linarith [sq_nonneg ‖∫ x, v x ∂((μ : ProbabilityMeasure E) : Measure E)‖]
  refine hw_le.trans ?_; rw [← integral_const_mul]
  exact integral_mono hvv_int ((integrable_fderiv_grad_inner hVM T v).const_mul β) hcoer

private lemma hasFDerivAt_pullbackReal_potential {μ : WassersteinSpace 2 E} {V : E → ℝ} {M : ℝ}
    (hV₁ : Differentiable ℝ V) (hV₂ : Differentiable ℝ (gradient V))
    (hVM : ∀ x : E, ‖fderiv ℝ (gradient V) x‖ ≤ M)
    (U : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    ∃ g : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E),
      HasFDerivAt (pullbackReal (fun ν : WassersteinSpace 2 E ↦
        (TauCeti.potentialEnergy V ((ν : ProbabilityMeasure E) : Measure E)).toReal) μ)
        (innerSL ℝ g) U ∧
      (g : E → E) =ᵐ[((μ : ProbabilityMeasure E) : Measure E)] fun x ↦ gradient V (U x) := by
  obtain ⟨C, hC0, hC⟩ := norm_gradient_le_of_fderiv_gradient_le hV₂ hVM
  have hM0 : 0 ≤ M := (norm_nonneg (fderiv ℝ (gradient V) 0)).trans (hVM 0)
  have hg_mem : MemLp (fun x ↦ gradient V (U x)) 2 ((μ : ProbabilityMeasure E) : Measure E) := by
    refine (((memLp_const (1 : ℝ)).add (Lp.memLp U).norm).const_mul C).mono'
      (hV₂.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable U))
      (.of_forall fun x ↦ (hC (U x)).trans (mul_le_mul_of_nonneg_left (by simp [Pi.add_apply]) hC0))
  let g := hg_mem.toLp (fun x ↦ gradient V (U x))
  refine ⟨g, ?_, hg_mem.coeFn_toLp⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E))
    (div_pos hε (by linarith : (0 : ℝ) < M + 1))] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hpe (R : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
      pullbackReal (fun ν ↦
        (TauCeti.potentialEnergy V ((ν : ProbabilityMeasure E) : Measure E)).toReal) μ R =
        ∫ x, V (R x) ∂((μ : ProbabilityMeasure E) : Measure E) := by
    rw [pullbackReal_apply]
    exact potentialEnergy_pushforward_eq hV₁.continuous
      (TauCeti.integrable_comp_of_norm_gradient_le hV₁ hC (Lp.memLp R))
  rw [hpe (U + h), hpe U, innerSL_apply_apply, L2.inner_def]
  have hint_U := TauCeti.integrable_comp_of_norm_gradient_le hV₁ hC (Lp.memLp U)
  have hint_Uh := TauCeti.integrable_comp_of_norm_gradient_le hV₁ hC (Lp.memLp (U + h))
  have hint_g : Integrable (fun x ↦ ⟪g x, h x⟫_ℝ) ((μ : ProbabilityMeasure E) : Measure E) :=
    MeasureTheory.L2.integrable_inner g h
  have hsub1 := (integral_sub hint_Uh hint_U).symm
  have hsub2 := (integral_sub (hint_Uh.sub hint_U) hint_g).symm
  dsimp only [Pi.sub_apply] at hsub1 hsub2
  rw [hsub1, hsub2]
  have hpt (x y : E) : |V y - V x - ⟪gradient V x, y - x⟫_ℝ| ≤ M * ‖y - x‖ ^ 2 := by
    let φ : E → ℝ := fun z ↦ V z - V x - ⟪gradient V x, z - x⟫_ℝ
    have hφ_fderiv (z : E) : HasFDerivAt φ (fderiv ℝ V z - fderiv ℝ V x) z := by
      have heq2 : (innerSL ℝ (gradient V x)).comp (ContinuousLinearMap.id ℝ E) = fderiv ℝ V x := by
        ext w; simp
      convert ((hV₁ z).hasFDerivAt.sub_const (V x)).sub
        ((innerSL ℝ (gradient V x)).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x)) using 1
      · ext w; simp [φ]
      · ext w; simp [heq2]
    have hbound (z : E) : ‖fderiv ℝ V z - fderiv ℝ V x‖ ≤ M * ‖z - x‖ := by
      have hgrad_sub : ‖fderiv ℝ V z - fderiv ℝ V x‖ = ‖gradient V z - gradient V x‖ := by
        rw [← (InnerProductSpace.toDual ℝ E).symm.norm_map (fderiv ℝ V z - fderiv ℝ V x),
          map_sub, gradient, gradient]
      rw [hgrad_sub]
      exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun w _ ↦ hV₂ w)
        (fun w _ ↦ hVM w) (mem_univ x) (mem_univ z)
    have hmean := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hφ_fderiv z).differentiableAt) (fun z hz ↦ by
        rw [(hφ_fderiv z).fderiv]
        exact (hbound z).trans (mul_le_mul_of_nonneg_left
          (by simpa only [dist_eq_norm] using Metric.mem_closedBall.1 hz) hM0))
      (Metric.mem_closedBall_self (norm_nonneg _)) (Metric.mem_closedBall.2 (by rw [dist_eq_norm]))
    rw [show φ x = 0 by simp [φ], sub_zero, Real.norm_eq_abs] at hmean; linarith [hmean]
  have hdiff_ae : (fun x ↦ V ((U + h) x) - V (U x) - ⟪g x, h x⟫_ℝ) =ᵐ[
      ((μ : ProbabilityMeasure E) : Measure E)]
      fun x ↦ V (U x + h x) - V (U x) - ⟪gradient V (U x), (U x + h x) - U x⟫_ℝ := by
    filter_upwards [Lp.coeFn_add U h, hg_mem.coeFn_toLp] with x hadd hg
    rw [hadd, Pi.add_apply, hg, add_sub_cancel_left]
  rw [Real.norm_eq_abs, integral_congr_ae hdiff_ae]
  have hmeas_diff := ((hint_Uh.sub hint_U).sub hint_g).congr hdiff_ae
  calc |∫ x, (V (U x + h x) - V (U x) - ⟪gradient V (U x), (U x + h x) - U x⟫_ℝ)
        ∂((μ : ProbabilityMeasure E) : Measure E)|
      ≤ ∫ x, |V (U x + h x) - V (U x) - ⟪gradient V (U x), (U x + h x) - U x⟫_ℝ|
          ∂((μ : ProbabilityMeasure E) : Measure E) := abs_integral_le_integral_abs
    _ ≤ ∫ x, M * ‖h x‖ ^ 2 ∂((μ : ProbabilityMeasure E) : Measure E) :=
        integral_mono hmeas_diff.abs ((l2_sq_norm_integrable h).const_mul M) fun x ↦ by
          simpa only [add_sub_cancel_left] using hpt (U x) (U x + h x)
    _ = M * ‖h‖ ^ 2 := by rw [integral_const_mul, l2_norm_sq_eq]
    _ ≤ ε * ‖h‖ := by
        have hm1 : M / (M + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
        have hM_le : M * ‖h‖ ≤ ε := calc
          M * ‖h‖ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hh.le hM0
          _ = ε * (M / (M + 1)) := by ring
          _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hm1 hε.le
          _ = ε := mul_one ε
        calc M * ‖h‖ ^ 2 = (M * ‖h‖) * ‖h‖ := by ring
          _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hM_le (norm_nonneg _)

private lemma hasFDerivAt_pullbackReal_quadraticInteraction {μ : WassersteinSpace 2 E}
    (U : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    ∃ g : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E),
      HasFDerivAt (pullbackReal (fun ν : WassersteinSpace 2 E ↦
        (TauCeti.interactionEnergy (fun p : E × E ↦ (1 / 2 : ℝ) * ‖p.1 - p.2‖ ^ 2)
          ((ν : ProbabilityMeasure E) : Measure E)).toReal) μ)
        (innerSL ℝ g) U ∧
      (g : E → E) =ᵐ[((μ : ProbabilityMeasure E) : Measure E)] fun x ↦ U x - ∫ y, U y ∂((μ :
        ProbabilityMeasure E) : Measure E) := by
  let meanU : E := ∫ y, U y ∂((μ : ProbabilityMeasure E) : Measure E)
  let g_mem : MemLp (fun x ↦ U x - meanU) 2 ((μ : ProbabilityMeasure E) : Measure E) :=
    (Lp.memLp U).sub (memLp_const meanU)
  let g := g_mem.toLp (fun x ↦ U x - meanU)
  refine ⟨g, ?_, g_mem.coeFn_toLp⟩
  let meanCLM : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) →L[ℝ] E :=
    LinearMap.mkContinuous
      { toFun := fun R ↦ ∫ x, R x ∂((μ : ProbabilityMeasure E) : Measure E)
        map_add' := fun R₁ R₂ ↦ by
          rw [integral_congr_ae (Lp.coeFn_add R₁ R₂)]
          exact integral_add ((Lp.memLp R₁).integrable one_le_two)
            ((Lp.memLp R₂).integrable one_le_two)
        map_smul' := fun c R ↦ by
          change ∫ x, (c • R : Lp E 2 _) x ∂((μ : ProbabilityMeasure E) : Measure E) =
            c • ∫ x, R x ∂((μ : ProbabilityMeasure E) : Measure E)
          rw [integral_congr_ae (Lp.coeFn_smul c R)]; simp [integral_smul] }
      1 fun R ↦ by
        change ‖∫ x, R x ∂((μ : ProbabilityMeasure E) : Measure E)‖ ≤ 1 * ‖R‖
        rw [one_mul]
        calc ‖∫ x, R x ∂((μ : ProbabilityMeasure E) : Measure E)‖
            ≤ ∫ x, ‖R x‖ ∂((μ : ProbabilityMeasure E) : Measure E) :=
              norm_integral_le_integral_norm _
          _ ≤ Real.sqrt (∫ x, ‖R x‖ ^ 2 ∂((μ : ProbabilityMeasure E) : Measure E)) :=
              integral_le_sqrt_integral_sq (Lp.memLp R).norm
          _ = ‖R‖ := by rw [l2_norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]
  have hformula (R : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
      pullbackReal (fun ν : WassersteinSpace 2 E ↦
        (TauCeti.interactionEnergy (fun p : E × E ↦ (1 / 2 : ℝ) * ‖p.1 - p.2‖ ^ 2)
          ((ν : ProbabilityMeasure E) : Measure E)).toReal) μ R =
        (1 / 2 : ℝ) * ‖R‖ ^ 2 - (1 / 2 : ℝ) * ‖meanCLM R‖ ^ 2 := by
    rw [pullbackReal_apply,
      interactionEnergy_pushforward_eq (W := fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
        (continuous_const.mul (continuous_norm.pow 2))
        ((MeasureTheory.MemLp.integrable_norm_sub_sq_prod (Lp.memLp R)).const_mul (1 / 2 : ℝ)),
      integral_const_mul, TauCeti.integral_norm_sub_sq_prod (Lp.memLp R), probReal_univ, one_mul,
      l2_norm_sq_eq]
    change (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (2 * (‖R‖ ^ 2 - ‖meanCLM R‖ ^ 2))) = _
    ring
  rw [show pullbackReal (fun ν : WassersteinSpace 2 E ↦
      (TauCeti.interactionEnergy (fun p : E × E ↦ (1 / 2 : ℝ) * ‖p.1 - p.2‖ ^ 2)
        ((ν : ProbabilityMeasure E) : Measure E)).toReal) μ =
      fun R ↦ (1 / 2 : ℝ) * ‖R‖ ^ 2 - (1 / 2 : ℝ) * ‖meanCLM R‖ ^ 2 from funext hformula]
  have h1 : HasFDerivAt (fun R : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) ↦
      (1 / 2 : ℝ) * ‖R‖ ^ 2) (innerSL ℝ U) U := by
    refine (((hasFDerivAt_id U).norm_sq).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext h; simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, nsmul_eq_mul, smul_eq_mul, id_eq]; ring
  have h2 : HasFDerivAt (fun R : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) ↦
      (1 / 2 : ℝ) * ‖meanCLM R‖ ^ 2) ((innerSL ℝ (meanCLM U)).comp meanCLM) U := by
    refine ((meanCLM.hasFDerivAt.norm_sq).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext h; simp only [smul_apply, ContinuousLinearMap.comp_apply, nsmul_eq_mul, smul_eq_mul]; ring
  have hlin : innerSL ℝ U - (innerSL ℝ (meanCLM U)).comp meanCLM = innerSL ℝ g := by
    ext h
    simp only [sub_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    have hmean_inner : ⟪meanCLM U, meanCLM h⟫_ℝ =
        ∫ x, ⟪meanU, h x⟫_ℝ ∂((μ : ProbabilityMeasure E) : Measure E) := by
      have hcomm := (innerSL ℝ meanU).integral_comp_comm ((Lp.memLp h).integrable one_le_two)
      simp only [innerSL_apply_apply] at hcomm; exact hcomm.symm
    have hint_Uh : Integrable (fun x ↦ ⟪U x, h x⟫_ℝ) ((μ : ProbabilityMeasure E) : Measure E) :=
      MeasureTheory.L2.integrable_inner U h
    have hint_mh : Integrable (fun x ↦ ⟪meanU, h x⟫_ℝ) ((μ : ProbabilityMeasure E) : Measure E) :=
      ((innerSL ℝ meanU).integrable_comp ((Lp.memLp h).integrable one_le_two)).congr
        (.of_forall fun _ ↦ by simp)
    rw [hmean_inner, L2.inner_def, L2.inner_def, ← integral_sub hint_Uh hint_mh]
    exact integral_congr_ae
      (g_mem.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx, inner_sub_left])
  exact hlin ▸ h1.sub h2

/-- Relative smoothness of the quadratic interaction energy relative to a $C^2$ potential energy
along `(1 - t) • S + t • T` (`appendix/relative_convexity.tex:224-236`). -/
theorem isRelSmoothAlongCurve_quadraticInteraction_potential {μ : WassersteinSpace 2 E}
    {V : E → ℝ} {MV : ℝ} (hV₁ : Differentiable ℝ V) (hV₂ : Differentiable ℝ (gradient V))
    (hVM : ∀ x : E, ‖fderiv ℝ (gradient V) x‖ ≤ MV)
    (S T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) {β : ℝ}
    (hcoer : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : E,
      ⟪(T - S) x, (T - S) x⟫_ℝ ≤
        β * ⟪fderiv ℝ (gradient V) ((S + s • (T - S) : Lp E 2
          ((μ : ProbabilityMeasure E) : Measure E)) x) ((T - S) x), (T - S) x⟫_ℝ) :
    IsRelSmoothAlongCurve β
      (fun ν : WassersteinSpace 2 E ↦
        (TauCeti.interactionEnergy (fun p : E × E ↦ (1 / 2 : ℝ) * ‖p.1 - p.2‖ ^ 2)
          ((ν : ProbabilityMeasure E) : Measure E)).toReal)
      (fun ν : WassersteinSpace 2 E ↦
        (TauCeti.potentialEnergy V ((ν : ProbabilityMeasure E) : Measure E)).toReal)
      μ S T := by
  let F_W : WassersteinSpace 2 E → ℝ := fun ν ↦
    (TauCeti.interactionEnergy (fun p : E × E ↦ (1 / 2 : ℝ) * ‖p.1 - p.2‖ ^ 2)
      ((ν : ProbabilityMeasure E) : Measure E)).toReal
  let G_V : WassersteinSpace 2 E → ℝ := fun ν ↦
    (TauCeti.potentialEnergy V ((ν : ProbabilityMeasure E) : Measure E)).toReal
  let v := T - S
  let T_s : ℝ → Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) := fun s ↦ (1 - s) • S + s • T
  have hTs_eq (s : ℝ) : T_s s = S + s • v := by simp only [T_s, v]; module
  let W_q : E → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  have hW₁ : Differentiable ℝ W_q := fun z ↦
    (((hasFDerivAt_id z).norm_sq).const_mul _).differentiableAt
  have hW₂ : Differentiable ℝ (gradient W_q) := by
    have : gradient W_q = id := funext fun z ↦ (fderiv_half_norm_sq_gradient z).1
    rw [this]; exact differentiable_id
  have hWM : ∀ z : E, ‖fderiv ℝ (gradient W_q) z‖ ≤ 1 := fun z ↦ by
    rw [(fderiv_half_norm_sq_gradient z).2]; exact ContinuousLinearMap.norm_id_le
  have hW_even : ∀ z : E, W_q (-z) = W_q z := fun z ↦ by simp [W_q]
  let φ : ℝ → ℝ := fun s ↦
    β * G_V (pushforwardMeasure μ (T_s s)) - F_W (pushforwardMeasure μ (T_s s))
  let φ' : ℝ → ℝ := fun s ↦
    β * ∫ x, ⟪gradient V ((T_s s) x), v x⟫_ℝ ∂((μ : ProbabilityMeasure E) : Measure E) -
      ∫ x, ⟪∫ y, gradient W_q ((T_s s) x - (T_s s) y) ∂((μ : ProbabilityMeasure E) : Measure E),
        v x⟫_ℝ ∂((μ : ProbabilityMeasure E) : Measure E)
  let φ'' : ℝ → ℝ := fun s ↦
    β * ⟪hessianPotentialOp V hVM (T_s s) v, v⟫_ℝ -
      ⟪hessianInteractionOp W_q hW₂ hWM (T_s s) v, v⟫_ℝ
  have hφ_deriv (s : ℝ) : HasDerivAt φ (φ' s) s := by
    have hV_s := hasDerivAt_integral_potential_add_smul hV₁ hV₂ hVM S v s
    have hW_s := hasDerivAt_integral_interaction_add_smul hW_even hW₁ hW₂ hWM S v s
    have hpe_r : (fun r ↦ β * G_V (pushforwardMeasure μ (T_s r))) =
        fun r ↦ β * ∫ x, V ((S + r • v : Lp E 2 _) x)
          ∂((μ : ProbabilityMeasure E) : Measure E) := funext fun r ↦ by
      dsimp only [G_V]; rw [hTs_eq, potentialEnergy_pushforward_eq hV₁.continuous
        (integrable_comp_add_smul_potential hV₁ hV₂ hVM S v r)]
    have hie_r : (fun r ↦ F_W (pushforwardMeasure μ (T_s r))) =
        fun r ↦ (1 / 2 : ℝ) * ∫ p : E × E,
          W_q ((S + r • v : Lp E 2 _) p.1 - (S + r • v : Lp E 2 _) p.2)
          ∂(((μ : ProbabilityMeasure E) : Measure E).prod
            ((μ : ProbabilityMeasure E) : Measure E)) :=
      funext fun r ↦ by
        dsimp only [F_W]; rw [hTs_eq]
        exact interactionEnergy_pushforward_eq (W := W_q) hW₁.continuous
          (integrable_comp_sub_interaction hW₁ hW₂ hWM S v r)
    have h1 : HasDerivAt (fun r ↦ β * G_V (pushforwardMeasure μ (T_s r)))
        (β * ∫ x, ⟪gradient V ((T_s s) x), v x⟫_ℝ
          ∂((μ : ProbabilityMeasure E) : Measure E)) s := by
      rw [hpe_r]; simpa only [hTs_eq] using hV_s.const_mul β
    have h2 : HasDerivAt (fun r ↦ F_W (pushforwardMeasure μ (T_s r)))
        (∫ x, ⟪∫ y, gradient W_q ((T_s s) x - (T_s s) y)
          ∂((μ : ProbabilityMeasure E) : Measure E), v x⟫_ℝ
          ∂((μ : ProbabilityMeasure E) : Measure E)) s := by
      rw [hie_r]; simpa only [hTs_eq] using hW_s
    exact h1.sub h2
  have hφ'_deriv (s : ℝ) : HasDerivAt φ' (φ'' s) s := by
    have hV2 := hasDerivAt_integral_inner_gradient_add_smul hV₂ hVM S v s
    have hW2 := hasDerivAt_integral_inner_interaction_add_smul hW₂ hWM S v s
    simp only [φ', φ'', hTs_eq, inner_hessianPotentialOp, inner_hessianInteractionOp]
    exact (hV2.const_mul β).sub hW2
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) φ :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
      (fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hφ_deriv s).hasDerivWithinAt) (fun s _ ↦ (hφ'_deriv s).hasDerivWithinAt)
      (fun s hs ↦ by
        have hle := quadraticInteraction_hessian_le_potential hVM (T_s s) v
          (by simpa only [hTs_eq] using hcoer s (interior_subset hs))
        dsimp only [φ'']; linarith)
  intro s hs t ht
  obtain ⟨gG, hgG, _⟩ := hasFDerivAt_pullbackReal_potential hV₁ hV₂ hVM (T_s t)
  obtain ⟨gF, hgF, _⟩ := hasFDerivAt_pullbackReal_quadraticInteraction (T_s t)
  have hgrad_G := gateauxGrad_eq_of_hasGateauxDerivAt hgG.hasGateauxDerivAt
  have hgrad_F := gateauxGrad_eq_of_hasGateauxDerivAt hgF.hasGateauxDerivAt
  have hpb_deriv : HasDerivAt φ ⟪β • gG - gF, v⟫_ℝ t := by
    have hline : HasDerivAt (fun r : ℝ ↦ T_s r) v t := by
      simpa only [← hTs_eq] using hasDerivAt_add_smul_pt S v t
    convert ((hgG.const_mul β).comp_hasDerivAt t hline).sub (hgF.comp_hasDerivAt t hline) using 1
    · rfl
    · simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_sub_left, real_inner_smul_left]
  have hφ'_eq : φ' t = ⟪β • gG - gF, v⟫_ℝ := (hφ_deriv t).unique hpb_deriv
  have hbreg_nonneg : 0 ≤ φ s - φ t - (s - t) * φ' t := by
    rcases lt_trichotomy t s with hlt | rfl | hgt
    · have hs' := hconv.le_slope_of_hasDerivAt ht hs hlt (hφ_deriv t)
      rw [slope_def_field, le_div_iff₀ (sub_pos.2 hlt)] at hs'; linarith
    · simp
    · have hs' := hconv.slope_le_of_hasDerivAt hs ht hgt (hφ_deriv t)
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 hgt)] at hs'; linarith
  have hsub_st : T_s s - T_s t = (s - t) • v := by simp only [T_s, v]; module
  rw [gateauxBregmanDiv_def, gateauxBregmanDiv_def, hgrad_F, hgrad_G, pullbackReal_apply,
    pullbackReal_apply, hsub_st, real_inner_smul_right, real_inner_smul_right]
  rw [hφ'_eq, inner_sub_left, real_inner_smul_left] at hbreg_nonneg
  dsimp only [φ, G_V, F_W, T_s] at hbreg_nonneg
  simp only [pullbackReal_apply]
  linarith

end RelativeHessianComparison

section StrictConvexityCounterexample

private lemma strictConvexOn_pow_four : StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 4) :=
  Even.strictConvexOn_pow (by decide : Even 4) (by norm_num)

private lemma hasDerivAt_pow_four (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * x ^ 3) x :=
  ((hasDerivAt_id' x).pow 4).congr_deriv (by norm_num)

private lemma hasDerivAt_deriv_pow_four (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 4 * t ^ 3) (12 * x ^ 2) x := by
  refine (((hasDerivAt_id' x).pow 3).const_mul (4 : ℝ)).congr_deriv ?_
  norm_num; ring

/-- Dirac mass at `0` in `WassersteinSpace 2 ℝ`. -/
def diracWassersteinZero : WassersteinSpace 2 ℝ :=
  WassersteinSpace.mk (MeasureTheory.diracProba 0) <| by
    have heq : ((MeasureTheory.diracProba (0 : ℝ) : ProbabilityMeasure ℝ) : Measure ℝ) =
        Measure.dirac 0 :=
      Measure.ext fun s hs ↦
        (MeasureTheory.diracProba_toMeasure_apply' (0 : ℝ) hs).trans
          (Measure.dirac_apply' (0 : ℝ) hs).symm
    exact heq.symm ▸ TauCeti.hasFiniteMoment_dirac 2 0

/-- Underlying measure of `diracWassersteinZero` is `Measure.dirac 0`. -/
@[simp]
theorem coe_diracWassersteinZero :
    ((diracWassersteinZero : ProbabilityMeasure ℝ) : Measure ℝ) = Measure.dirac 0 := by
  rw [diracWassersteinZero, WassersteinSpace.coe_mk]
  ext s hs
  exact (MeasureTheory.diracProba_toMeasure_apply' (0 : ℝ) hs).trans
    (Measure.dirac_apply' (0 : ℝ) hs).symm

/-- Potential energy of `V(x) = x ^ 4` along `(1 - t) • id + t • c` pushed forward from `δ₀`
equals `(t * c) ^ 4` (`background_wasserstein.tex:216`). -/
theorem potentialEnergy_pow_four_dirac (c t : ℝ) :
    (TauCeti.potentialEnergy (fun x : ℝ ↦ x ^ 4)
      ((pushforwardMeasure diracWassersteinZero
        ((1 - t) • idLp diracWassersteinZero +
          t • (memLp_const (p := 2) (μ := ((diracWassersteinZero : ProbabilityMeasure ℝ) :
            Measure ℝ)) c).toLp (fun _ ↦ c)) : ProbabilityMeasure ℝ) : Measure ℝ)).toReal =
      (t * c) ^ 4 := by
  let T₁ := (memLp_const (p := 2) (μ := ((diracWassersteinZero : ProbabilityMeasure ℝ) :
    Measure ℝ)) c).toLp (fun _ : ℝ ↦ c)
  let R := (1 - t) • idLp diracWassersteinZero + t • T₁
  have h0 : ∀ᵐ x ∂((diracWassersteinZero : ProbabilityMeasure ℝ) : Measure ℝ), x = (0 : ℝ) := by
    rw [ae_iff, coe_diracWassersteinZero]
    have hset : {x : ℝ | ¬x = 0} = ({(0 : ℝ)} : Set ℝ)ᶜ := by ext x; simp
    rw [hset, Measure.dirac_apply' (0 : ℝ) (isClosed_singleton (x := (0 : ℝ))).measurableSet.compl,
      Set.indicator_of_notMem (by simp)]
  have hR_ae : (R : ℝ → ℝ) =ᵐ[((diracWassersteinZero : ProbabilityMeasure ℝ) : Measure ℝ)]
      fun _ ↦ t * c := by
    filter_upwards [Lp.coeFn_add ((1 - t) • idLp diracWassersteinZero) (t • T₁),
      Lp.coeFn_smul (1 - t) (idLp diracWassersteinZero), Lp.coeFn_smul t T₁,
      idLp_ae_eq diracWassersteinZero,
      (memLp_const (p := 2) (μ := ((diracWassersteinZero : ProbabilityMeasure ℝ) :
        Measure ℝ)) c).coeFn_toLp, h0]
      with x hadd hsm1 hsm2 hid hT1 hx0
    rw [hadd, Pi.add_apply, hsm1, Pi.smul_apply, hsm2, Pi.smul_apply, hid, id_eq, hT1, hx0,
      smul_zero, zero_add, smul_eq_mul]
  rw [coe_pushforwardMeasure, Measure.map_congr hR_ae, coe_diracWassersteinZero,
    Measure.map_const, measure_univ, one_smul, TauCeti.potentialEnergy_dirac, EReal.toReal_coe]

/-- Along `t ↦ ((1 - t) • id + t • c)_# δ₀` with `c ≠ 0`, `V(x) = x ^ 4` is strictly convex
(`background_wasserstein.tex:216`). -/
theorem strictConvexOn_potentialEnergy_pow_four_dirac {c : ℝ} (hc : c ≠ 0) :
    StrictConvexOn ℝ Set.univ (fun t : ℝ ↦
      (TauCeti.potentialEnergy (fun x : ℝ ↦ x ^ 4)
        ((pushforwardMeasure diracWassersteinZero
          ((1 - t) • idLp diracWassersteinZero +
            t • (memLp_const (p := 2) (μ := ((diracWassersteinZero : ProbabilityMeasure ℝ) :
              Measure ℝ)) c).toLp (fun _ ↦ c)) : ProbabilityMeasure ℝ) : Measure ℝ)).toReal) := by
  have heq : (fun t : ℝ ↦ (TauCeti.potentialEnergy (fun x : ℝ ↦ x ^ 4)
      ((pushforwardMeasure diracWassersteinZero
        ((1 - t) • idLp diracWassersteinZero +
          t • (memLp_const (p := 2) (μ := ((diracWassersteinZero : ProbabilityMeasure ℝ) :
            Measure ℝ)) c).toLp (fun _ ↦ c)) : ProbabilityMeasure ℝ) : Measure ℝ)).toReal) =
      fun t : ℝ ↦ (t * c) ^ 4 := funext (potentialEnergy_pow_four_dirac c)
  rw [heq]
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hsc := strictConvexOn_pow_four.2 (mem_univ (x * c)) (mem_univ (y * c))
    ((mul_left_injective₀ hc).ne hxy) ha hb hab
  simpa only [smul_eq_mul, mul_pow, show (a * x + b * y) * c = a * (x * c) + b * (y * c) by ring]
    using hsc

/-- Yet at `t = 0`, its acceleration-free Wasserstein Hessian along the curve vanishes
(`background_wasserstein.tex:216`). -/
theorem hasAccFreeHessianAt_potentialEnergy_pow_four_dirac_zero (c : ℝ) :
    HasAccFreeHessianAt
      (fun ν : WassersteinSpace 2 ℝ ↦
        (TauCeti.potentialEnergy (fun x : ℝ ↦ x ^ 4)
          ((ν : ProbabilityMeasure ℝ) : Measure ℝ)).toReal)
      diracWassersteinZero (idLp diracWassersteinZero)
      ((memLp_const (p := 2) (μ := ((diracWassersteinZero : ProbabilityMeasure ℝ) :
        Measure ℝ)) c).toLp (fun _ : ℝ ↦ c) - idLp diracWassersteinZero) 0 0 := by
  let T₁ := (memLp_const (p := 2) (μ := ((diracWassersteinZero : ProbabilityMeasure ℝ) :
    Measure ℝ)) c).toLp (fun _ : ℝ ↦ c)
  have heq : (fun r : ℝ ↦ (TauCeti.potentialEnergy (fun x : ℝ ↦ x ^ 4)
      ((pushforwardMeasure diracWassersteinZero
        (idLp diracWassersteinZero + r • (T₁ - idLp diracWassersteinZero)) :
          ProbabilityMeasure ℝ) : Measure ℝ)).toReal) = fun r : ℝ ↦ c ^ 4 * r ^ 4 := by
    ext r
    have hlin : idLp diracWassersteinZero + r • (T₁ - idLp diracWassersteinZero) =
        (1 - r) • idLp diracWassersteinZero + r • T₁ := by module
    rw [hlin, potentialEnergy_pow_four_dirac c r]; ring
  rw [hasAccFreeHessianAt_iff, heq]
  refine ⟨fun s ↦ 4 * c ^ 4 * s ^ 3, .of_forall fun s ↦ ?_, ?_⟩
  · refine ((hasDerivAt_pow_four s).const_mul (c ^ 4)).congr_deriv ?_; ring
  · simp only [zero_apply, inner_zero_left]
    have hfn : (fun s : ℝ ↦ 4 * c ^ 4 * s ^ 3) = fun y : ℝ ↦ c ^ 4 * (4 * y ^ 3) :=
      funext fun y ↦ by ring
    rw [hfn]
    exact ((hasDerivAt_deriv_pow_four 0).const_mul (c ^ 4)).congr_deriv
      (show c ^ 4 * (12 * (0 : ℝ) ^ 2) = 0 by ring)

end StrictConvexityCounterexample

end Papers.arxiv_2406_08938
