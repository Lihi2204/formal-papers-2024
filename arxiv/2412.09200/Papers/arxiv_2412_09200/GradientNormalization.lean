module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Alexander Belyaev and Pierre-Alain Fayolle, "Accuracy Improvements for Convolutional and
   Differential Distance Function Approximations", arXiv:2412.09200 (v1),
   https://arxiv.org/abs/2412.09200. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Geometry.Euclidean.SignedDistance.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.BoundedVariation.Perimeter

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.Analysis.BoundedVariation.ReducedBoundary
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace

/-!
# Gradient Normalization and Variational Least-Squares Poisson Equivalence

Formalization of the gradient normalization step of the heat distance method and the equivalence
between the least-squares gradient fitting variational problem
$$\int_\Omega \|\nabla w_n(x) - g(x)\|^2 \, dx \to \min, \qquad
  w_n = 0 \text{ on } \partial\Omega,$$
and the homogeneous Dirichlet Poisson problem
$$\Delta w_n = \mathrm{div}(g) \text{ in } \Omega, \qquad w_n = 0 \text{ on } \partial\Omega,$$
from Section IV (lines 246–255) of Alexander Belyaev and Pierre-Alain Fayolle,
*Accuracy Improvements for Convolutional and Differential Distance Function Approximations*
(`arXiv:2412.09200v1`).

## Main declarations

- `Papers.arxiv_2412_09200.normalizedGrad`,
`Papers.arxiv_2412_09200.norm_normalizedGrad_eq_one`,
  `Papers.arxiv_2412_09200.normalizedGrad_eq_zero`,
  `Papers.arxiv_2412_09200.inner_gradient_normalizedGrad`,
  `Papers.arxiv_2412_09200.normalizedGrad_const_smul_of_pos`:
  the normalized gradient vector field $g(x) = \|\nabla w(x)\|^{-1} \nabla w(x)$ and its pointwise
  unit-norm, alignment, and positive-rescaling invariance identities.
- `Papers.arxiv_2412_09200.euclideanDiv_smul`, `Papers.arxiv_2412_09200.euclideanDiv_fun_smul`,
  `Papers.arxiv_2412_09200.euclideanDiv_gradient_eq_laplacian`:
  divergence product rule and exact bridge $\mathrm{div}(\nabla w)(x) = \Delta w(x)$ for $C^2$
  scalar functions.
- `Papers.arxiv_2412_09200.gradFitEnergy`, `Papers.arxiv_2412_09200.IsZeroBoundaryC1`,
  `Papers.arxiv_2412_09200.IsZeroBoundaryC2`,
  `Papers.arxiv_2412_09200.IsGradFitPoissonSolution`:
  the least-squares gradient fitting energy $\int_\Omega \|\nabla w - g\|^2 \, dx$, zero-boundary
  function classes, and the Dirichlet Poisson solution predicate.
- `Papers.arxiv_2412_09200.setIntegral_euclideanDiv_smul_eq_zero`,
  `Papers.arxiv_2412_09200.setIntegral_inner_gradient_eq_neg_setIntegral_mul_div`:
  zero-boundary Gauss–Green integration by parts on bounded open finite-perimeter domains in
  $\mathbb{R}^d$.
- `Papers.arxiv_2412_09200.gradFitEnergy_eq_sub_two_mul_add`,
  `Papers.arxiv_2412_09200.gradFitEnergy_eq_add_of_isGradFitPoissonSolution`,
  `Papers.arxiv_2412_09200.gradFitEnergy_le_of_isGradFitPoissonSolution`,
  `Papers.arxiv_2412_09200.forall_gradFitEnergy_le_iff_laplacian_eq_div`,
  `Papers.arxiv_2412_09200.forall_isZeroBoundaryC1_gradFitEnergy_le_iff_laplacian_eq_div`,
  `Papers.arxiv_2412_09200.gradFitEnergy_eq_iff_eqOn_closure`:
  exact first-variation energy identity, variational–Poisson equivalence, and strict uniqueness of
  the minimizer on $\overline{\Omega}$ when $d \ne 0$ (together with sharpness counterexample
  `Papers.arxiv_2412_09200.exists_not_eqOn_closure_dim_zero` in dimension $d = 0$).
- `Papers.arxiv_2412_09200.normalizedGrad_radial_eq_neg_inv_norm_smul`,
  `Papers.arxiv_2412_09200.normalizedGrad_radial_eq_gradient_sub_norm`,
  `Papers.arxiv_2412_09200.normalizedGrad_radial_eq_gradient_infDist_frontier_ball`,
  `Papers.arxiv_2412_09200.ballRadialField`, `Papers.arxiv_2412_09200.ballPoissonSol`,
  `Papers.arxiv_2412_09200.isGradFitPoissonSolution_ballPoissonSol`,
  `Papers.arxiv_2412_09200.gradFitEnergy_ball_le_and_eq_iff`,
  `Papers.arxiv_2412_09200.swirlMatrix`, `Papers.arxiv_2412_09200.ballSwirlField`,
  `Papers.arxiv_2412_09200.isGradFitPoissonSolution_ballSwirlField`,
  `Papers.arxiv_2412_09200.gradFitEnergy_ballSwirlField_pos`,
  `Papers.arxiv_2412_09200.gradFitEnergy_ballSwirlField_le_and_eq_iff`:
  concrete multi-dimensional ball instantiations verifying exact recovery of the inward unit radial
  distance gradient under normalization and strict global optimality for both conservative and
  non-conservative vector fields on $B(0, R) \subseteq \mathbb{R}^d$.

## Source correspondence

- Section IV, p. 3, lines 246–249 (`g(x) = ∇w / |∇w|` and variational problem
  `∫_Ω |∇w_n - g|^2 dx → min, w_n = 0 on ∂Ω`): `Papers.arxiv_2412_09200.normalizedGrad`,
  `Papers.arxiv_2412_09200.norm_normalizedGrad_eq_one`,
  `Papers.arxiv_2412_09200.inner_gradient_normalizedGrad`,
  `Papers.arxiv_2412_09200.gradFitEnergy`,
  `Papers.arxiv_2412_09200.IsZeroBoundaryC1`, `Papers.arxiv_2412_09200.IsZeroBoundaryC2`,
  `Papers.arxiv_2412_09200.normalizedGrad_radial_eq_gradient_infDist_frontier_ball`.
- Section IV, p. 3, lines 250–254 (equivalence with the Dirichlet Poisson problem
  `Δw_n = div(g) in Ω, w_n = 0 on ∂Ω`): `Papers.arxiv_2412_09200.IsGradFitPoissonSolution`,
  `Papers.arxiv_2412_09200.euclideanDiv_gradient_eq_laplacian`,
  `Papers.arxiv_2412_09200.setIntegral_inner_gradient_eq_neg_setIntegral_mul_div`,
  `Papers.arxiv_2412_09200.gradFitEnergy_eq_sub_two_mul_add`,
  `Papers.arxiv_2412_09200.forall_gradFitEnergy_le_iff_laplacian_eq_div`,
  `Papers.arxiv_2412_09200.gradFitEnergy_eq_iff_eqOn_closure`,
  `Papers.arxiv_2412_09200.isGradFitPoissonSolution_ballPoissonSol`,
  `Papers.arxiv_2412_09200.gradFitEnergy_ball_le_and_eq_iff`,
  `Papers.arxiv_2412_09200.isGradFitPoissonSolution_ballSwirlField`,
  `Papers.arxiv_2412_09200.gradFitEnergy_ballSwirlField_pos`.

## Formalization Notes

None.
-/
@[expose] public section

open EuclideanGeometry Filter Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace Topology

namespace Papers.arxiv_2412_09200

/-! ### Normalized gradient vector field and divergence calculus -/

section NormalizedGrad

variable {d : ℕ}

/-- The normalized gradient vector field $g(x) = \|\nabla w(x)\|^{-1}\,\nabla w(x)$ of a scalar
function $w \colon \mathbb{R}^d \to \mathbb{R}$, taking the value $0$ at critical points where
$\nabla w(x) = 0$. -/
noncomputable def normalizedGrad (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (‖∇ w x‖)⁻¹ • ∇ w x

lemma normalizedGrad_def (w : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    normalizedGrad w x = (‖∇ w x‖)⁻¹ • ∇ w x := rfl

/-- At a critical point $\nabla w(x) = 0$, the normalized gradient vanishes. -/
theorem normalizedGrad_eq_zero {w : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hw : ∇ w x = 0) :
    normalizedGrad w x = 0 := by
  rw [normalizedGrad_def, hw, smul_zero]

/-- At any non-critical point $\nabla w(x) \ne 0$, the normalized gradient has unit Euclidean
norm. -/
theorem norm_normalizedGrad_eq_one {w : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hw : ∇ w x ≠ 0) :
    ‖normalizedGrad w x‖ = 1 := by
  rw [normalizedGrad_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]

theorem norm_normalizedGrad_le_one (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ‖normalizedGrad w x‖ ≤ 1 := by
  by_cases hw : ∇ w x = 0
  · simp [normalizedGrad_eq_zero hw]
  · exact (norm_normalizedGrad_eq_one hw).le

@[simp, grind =]
lemma normalizedGrad_eq_zero_iff {w : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} : normalizedGrad w x = 0 ↔ ∇ w x = 0 := by
  refine ⟨fun h ↦ ?_, normalizedGrad_eq_zero⟩
  by_contra hw
  have h1 := norm_normalizedGrad_eq_one hw
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

@[simp]
lemma normalizedGrad_const (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    normalizedGrad (fun _ ↦ c) x = 0 := by simp [normalizedGrad_def]

@[simp, grind =]
lemma normalizedGrad_zero (x : EuclideanSpace ℝ (Fin d)) :
    normalizedGrad (0 : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := normalizedGrad_const 0 x

@[simp, grind =]
lemma normalizedGrad_neg (w : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    normalizedGrad (-w) x = -normalizedGrad w x := by
  have hneg : ∇ (-w) x = -∇ w x := by
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ (-w) x) = _
    rw [fderiv_neg, map_neg]; rfl
  rw [normalizedGrad_def, normalizedGrad_def, hneg, norm_neg, smul_neg]

/-- Positive scalar rescaling of $w$ leaves `normalizedGrad` unchanged. -/
theorem normalizedGrad_const_smul_of_pos {c : ℝ} (hc : 0 < c)
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    normalizedGrad (c • w) x = normalizedGrad w x := by
  have hsmul : ∇ (c • w) x = c • ∇ w x := by
    by_cases hw : DifferentiableAt ℝ w x
    · change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ (c • w) x) = _
      rw [fderiv_const_smul hw, map_smul]; rfl
    · have hnd : ¬ DifferentiableAt ℝ (c • w) x := fun hcw ↦ hw (by
        have := hcw.const_smul c⁻¹
        simpa [inv_smul_smul₀ hc.ne'] using this)
      rw [gradient_eq_zero_of_not_differentiableAt hw,
        gradient_eq_zero_of_not_differentiableAt hnd, smul_zero]
  rw [normalizedGrad_def, normalizedGrad_def, hsmul, norm_smul, Real.norm_of_nonneg hc.le,
    mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- The inner product of $\nabla w(x)$ with `normalizedGrad w x` equals $\|\nabla w(x)\|$ at every
point $x \in \mathbb{R}^d$. -/
@[grind =]
theorem inner_gradient_normalizedGrad (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ⟪∇ w x, normalizedGrad w x⟫_ℝ = ‖∇ w x‖ := by
  by_cases hw : ∇ w x = 0
  · simp [normalizedGrad_eq_zero hw, hw]
  · rw [normalizedGrad_def, real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hw)]

@[grind =]
lemma inner_normalizedGrad_gradient (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ⟪normalizedGrad w x, ∇ w x⟫_ℝ = ‖∇ w x‖ := by
  rw [real_inner_comm, inner_gradient_normalizedGrad]

@[simp, grind =]
lemma fderiv_normalizedGrad (w : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ w x (normalizedGrad w x) = ‖∇ w x‖ := by
  rw [← inner_gradient_left, inner_gradient_normalizedGrad]

end NormalizedGrad

section DivergenceCalculus

variable {d : ℕ}

private lemma differentiableAt_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → EuclideanSpace ℝ (Fin d)} {x : E} (hF : DifferentiableAt ℝ F x) (i : Fin d) :
    DifferentiableAt ℝ (fun y ↦ F y i) x :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).differentiableAt.comp x hF

private lemma contDiff_euclideanDiv {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ 1 F) : Continuous (euclideanDiv F) := by
  have hfun : euclideanDiv F =
      fun x ↦ ∑ i : Fin d, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) :=
    funext (euclideanDiv_def F)
  rw [hfun]
  have hterm : ∀ i : Fin d,
      Continuous (fun x ↦ fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1)) := fun i ↦
    ((((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).contDiff).comp hF).continuous_fderiv
      one_ne_zero).clm_apply continuous_const
  fun_prop

private lemma contDiff_gradient_of_contDiff_two {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ContDiff ℝ 2 w) : ContDiff ℝ 1 (∇ w) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
    (hw.fderiv_right (m := 1) (by norm_num))

private lemma continuous_gradient_of_contDiff_one {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ContDiff ℝ 1 w) : Continuous (∇ w) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
    (hw.continuous_fderiv one_ne_zero)

lemma euclideanDiv_add {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    euclideanDiv (F + G) x = euclideanDiv F x + euclideanDiv G x := by
  rw [euclideanDiv_def, euclideanDiv_def, euclideanDiv_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change fderiv ℝ (fun y ↦ F y i + G y i) x _ = _
  rw [fderiv_fun_add (differentiableAt_coord hF i) (differentiableAt_coord hG i), add_apply]

lemma euclideanDiv_sub {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    euclideanDiv (F - G) x = euclideanDiv F x - euclideanDiv G x := by
  rw [euclideanDiv_def, euclideanDiv_def, euclideanDiv_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change fderiv ℝ (fun y ↦ F y i - G y i) x _ = _
  rw [fderiv_fun_sub (differentiableAt_coord hF i) (differentiableAt_coord hG i), sub_apply]

@[simp, grind =]
lemma euclideanDiv_neg (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : euclideanDiv (-F) x = -euclideanDiv F x := by
  rw [euclideanDiv_def, euclideanDiv_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change fderiv ℝ (-(fun y ↦ F y i)) x _ = _
  rw [fderiv_neg, neg_apply]

lemma euclideanDiv_const_smul (c : ℝ) {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) :
    euclideanDiv (fun y ↦ c • F y) x = c * euclideanDiv F x := by
  rw [euclideanDiv_def, euclideanDiv_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change fderiv ℝ (fun y ↦ c * F y i) x _ = _
  rw [fderiv_const_mul (differentiableAt_coord hF i), smul_apply, smul_eq_mul]

/-- Product rule for the Euclidean divergence of a scalar multiple $\eta \cdot F$:
$\mathrm{div}(\eta \cdot F)(x) =
  \langle \nabla \eta(x), F(x)\rangle + \eta(x)\,\mathrm{div}\,F(x)$. -/
theorem euclideanDiv_smul {η : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hη : DifferentiableAt ℝ η x) (hF : DifferentiableAt ℝ F x) :
    euclideanDiv (η • F) x = ⟪∇ η x, F x⟫_ℝ + η x * euclideanDiv F x := by
  rw [euclideanDiv_def, euclideanDiv_def, Finset.mul_sum]
  have hinner : ⟪∇ η x, F x⟫_ℝ =
      ∑ i : Fin d, F x i * fderiv ℝ η x (EuclideanSpace.single i 1) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hgi : (∇ η x) i = fderiv ℝ η x (EuclideanSpace.single i 1) := by
      rw [← stdBasisVec_def, ← inner_gradient_left, inner_stdBasisVec_right]
    simp [RCLike.inner_apply, hgi]
  rw [hinner, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change fderiv ℝ (fun y ↦ η y * F y i) x _ = _
  rw [fderiv_fun_mul hη (differentiableAt_coord hF i), add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul]
  ring

/-- Pointwise-lambda form of `euclideanDiv_smul`. -/
theorem euclideanDiv_fun_smul {η : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hη : DifferentiableAt ℝ η x) (hF : DifferentiableAt ℝ F x) :
    euclideanDiv (fun y ↦ η y • F y) x = ⟪∇ η x, F x⟫_ℝ + η x * euclideanDiv F x :=
  euclideanDiv_smul hη hF

/-- For any scalar function $w \colon \mathbb{R}^d \to \mathbb{R}$ that is $C^2$ at $x$, the
Euclidean divergence of $\nabla w$ at $x$ equals the Laplacian $\Delta w(x)$. -/
theorem euclideanDiv_gradient_eq_laplacian (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (hw : ContDiffAt ℝ 2 w x) :
    euclideanDiv (gradient w) x = Δ w x := by
  have hgrad_diff : DifferentiableAt ℝ (gradient w) x :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.contDiffAt.comp x
      (hw.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
  rw [euclideanDiv_eq_trace hgrad_diff, TauCeti.laplacian_eq_trace_iteratedGradientChain_one w x,
    TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero]

end DivergenceCalculus

/-! ### Least-squares gradient fitting functional and zero-boundary spaces -/

section GradFitFunctional

variable {d : ℕ}

/-- The least-squares gradient fitting functional
$E_{\Omega,g}(w) = \int_\Omega \|\nabla w(x) - g(x)\|^2 \, dx$ on a domain
$\Omega \subseteq \mathbb{R}^d$. -/
noncomputable def gradFitEnergy (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in Ω, ‖∇ w x - g x‖ ^ 2

lemma gradFitEnergy_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    gradFitEnergy Ω g w = ∫ x in Ω, ‖∇ w x - g x‖ ^ 2 := rfl

@[simp, grind =]
lemma gradFitEnergy_empty (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) : gradFitEnergy ∅ g w = 0 := by simp [gradFitEnergy_def]

@[simp, grind =]
lemma gradFitEnergy_gradient_self (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) : gradFitEnergy Ω (∇ w) w = 0 := by simp [gradFitEnergy_def]

/-- The least-squares gradient fitting energy is always nonnegative. -/
theorem gradFitEnergy_nonneg (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) : 0 ≤ gradFitEnergy Ω g w :=
  integral_nonneg fun _ ↦ sq_nonneg _

private lemma integrableOn_of_continuous_of_isBounded
    {F : Type*} [NormedAddCommGroup F] {f : EuclideanSpace ℝ (Fin d) → F}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hf : Continuous f) (hΩ : Bornology.IsBounded Ω) : IntegrableOn f Ω volume :=
  (hf.continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure

/-- On a bounded domain $\Omega \subseteq \mathbb{R}^d$, the squared gradient-residual integrand
$x \mapsto \|\nabla w(x) - g(x)\|^2$ is integrable whenever $w$ is $C^1$ and $g$ is continuous. -/
theorem integrableOn_gradFitEnergy_integrand {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded Ω) {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : Continuous g) {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ContDiff ℝ 1 w) :
    IntegrableOn (fun x ↦ ‖∇ w x - g x‖ ^ 2) Ω volume :=
  integrableOn_of_continuous_of_isBounded
    (((continuous_gradient_of_contDiff_one hw).sub hg).norm.pow 2) hΩ_bdd

/-- Predicate asserting that $w \colon \mathbb{R}^d \to \mathbb{R}$ is globally $C^1$ and vanishes
on the topological boundary $\partial\Omega = \mathrm{frontier}\,\Omega$. -/
def IsZeroBoundaryC1 (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ 1 w ∧ ∀ x ∈ frontier Ω, w x = 0

lemma isZeroBoundaryC1_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsZeroBoundaryC1 Ω w = (ContDiff ℝ 1 w ∧ ∀ x ∈ frontier Ω, w x = 0) := rfl

@[simp, grind =]
lemma isZeroBoundaryC1_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {w : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsZeroBoundaryC1 Ω w ↔ ContDiff ℝ 1 w ∧ ∀ x ∈ frontier Ω, w x = 0 := Iff.rfl

/-- Predicate asserting that $w \colon \mathbb{R}^d \to \mathbb{R}$ is globally $C^2$ and vanishes
on the topological boundary $\partial\Omega = \mathrm{frontier}\,\Omega$. -/
def IsZeroBoundaryC2 (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ 2 w ∧ ∀ x ∈ frontier Ω, w x = 0

lemma isZeroBoundaryC2_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsZeroBoundaryC2 Ω w = (ContDiff ℝ 2 w ∧ ∀ x ∈ frontier Ω, w x = 0) := rfl

@[simp, grind =]
lemma isZeroBoundaryC2_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {w : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsZeroBoundaryC2 Ω w ↔ ContDiff ℝ 2 w ∧ ∀ x ∈ frontier Ω, w x = 0 := Iff.rfl

lemma IsZeroBoundaryC2.isZeroBoundaryC1 {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : IsZeroBoundaryC2 Ω w) : IsZeroBoundaryC1 Ω w :=
  ⟨hw.1.of_le one_le_two, hw.2⟩

lemma IsZeroBoundaryC1.zero (Ω : Set (EuclideanSpace ℝ (Fin d))) : IsZeroBoundaryC1 Ω 0 :=
  ⟨contDiff_const, fun _ _ ↦ rfl⟩

lemma IsZeroBoundaryC1.add {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsZeroBoundaryC1 Ω u)
    (hv : IsZeroBoundaryC1 Ω v) : IsZeroBoundaryC1 Ω (u + v) :=
  ⟨hu.1.add hv.1, fun x hx ↦ by simp [hu.2 x hx, hv.2 x hx]⟩

lemma IsZeroBoundaryC1.sub {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsZeroBoundaryC1 Ω u)
    (hv : IsZeroBoundaryC1 Ω v) : IsZeroBoundaryC1 Ω (u - v) :=
  ⟨hu.1.sub hv.1, fun x hx ↦ by simp [hu.2 x hx, hv.2 x hx]⟩

lemma IsZeroBoundaryC1.neg {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsZeroBoundaryC1 Ω u) : IsZeroBoundaryC1 Ω (-u) :=
  ⟨hu.1.neg, fun x hx ↦ by simp [hu.2 x hx]⟩

lemma IsZeroBoundaryC1.const_smul {Ω : Set (EuclideanSpace ℝ (Fin d))} (c : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsZeroBoundaryC1 Ω u) : IsZeroBoundaryC1 Ω (c • u) :=
  ⟨contDiff_const.smul hu.1, fun x hx ↦ by simp [hu.2 x hx]⟩

lemma IsZeroBoundaryC2.zero (Ω : Set (EuclideanSpace ℝ (Fin d))) : IsZeroBoundaryC2 Ω 0 :=
  ⟨contDiff_const, fun _ _ ↦ rfl⟩

lemma IsZeroBoundaryC2.add {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsZeroBoundaryC2 Ω u)
    (hv : IsZeroBoundaryC2 Ω v) : IsZeroBoundaryC2 Ω (u + v) :=
  ⟨hu.1.add hv.1, fun x hx ↦ by simp [hu.2 x hx, hv.2 x hx]⟩

lemma IsZeroBoundaryC2.sub {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsZeroBoundaryC2 Ω u)
    (hv : IsZeroBoundaryC2 Ω v) : IsZeroBoundaryC2 Ω (u - v) :=
  ⟨hu.1.sub hv.1, fun x hx ↦ by simp [hu.2 x hx, hv.2 x hx]⟩

lemma IsZeroBoundaryC2.neg {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsZeroBoundaryC2 Ω u) : IsZeroBoundaryC2 Ω (-u) :=
  ⟨hu.1.neg, fun x hx ↦ by simp [hu.2 x hx]⟩

lemma IsZeroBoundaryC2.const_smul {Ω : Set (EuclideanSpace ℝ (Fin d))} (c : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsZeroBoundaryC2 Ω u) : IsZeroBoundaryC2 Ω (c • u) :=
  ⟨contDiff_const.smul hu.1, fun x hx ↦ by simp [hu.2 x hx]⟩

/-- Classical $C^2$ zero-boundary solution predicate for the gradient-fitting Dirichlet Poisson
problem $\Delta w_n = \mathrm{div}(g)$ in $\Omega$, $w_n = 0$ on $\partial\Omega$. -/
def IsGradFitPoissonSolution (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (wn : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsZeroBoundaryC2 Ω wn ∧ ∀ x ∈ Ω, Δ wn x = euclideanDiv g x

lemma isGradFitPoissonSolution_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (wn : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsGradFitPoissonSolution Ω g wn =
      (IsZeroBoundaryC2 Ω wn ∧ ∀ x ∈ Ω, Δ wn x = euclideanDiv g x) := rfl

@[simp, grind =]
lemma isGradFitPoissonSolution_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {wn : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsGradFitPoissonSolution Ω g wn ↔
      IsZeroBoundaryC2 Ω wn ∧ ∀ x ∈ Ω, Δ wn x = euclideanDiv g x := Iff.rfl

end GradFitFunctional

/-! ### Zero-boundary integration by parts on bounded finite-perimeter domains -/

section IntegrationByParts

variable {d : ℕ}

/-- Gauss–Green vanishing identity for zero-boundary scalar multipliers: on any open bounded
domain $\Omega \subseteq \mathbb{R}^d$ of finite perimeter, if $\eta$ is $C^1$ with $\eta = 0$ on
$\partial\Omega$ and $F \colon \mathbb{R}^d \to \mathbb{R}^d$ is $C^1$, then
$\int_\Omega \mathrm{div}(\eta F)\,dx = 0$. -/
theorem setIntegral_euclideanDiv_smul_eq_zero
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_perim : TauCeti.perimeter volume ⊤ Ω ≠ ⊤)
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : IsZeroBoundaryC1 Ω η)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F) :
    ∫ x in Ω, euclideanDiv (fun y ↦ η y • F y) x = 0 := by
  obtain ⟨χ, hχ_smooth, -, hχ_one, hχ_cpt, -⟩ :=
    hΩ_bdd.isCompact_closure.exists_contDiff_cutoff isOpen_univ (subset_univ _)
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ χ y • (η y • F y)
  have hηF_C1 : ContDiff ℝ 1 (fun y ↦ η y • F y) := hη.1.smul hF
  have hφ_C1 : ContDiff ℝ 1 φ := (hχ_smooth.of_le (by simp)).smul hηF_C1
  have hφ_cpt : HasCompactSupport φ := hχ_cpt.smul_right
  have hcongr : EqOn (euclideanDiv (fun y ↦ η y • F y))
      (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ φ x).toLinearMap) Ω := by
    intro x hx
    have hev : (fun y ↦ η y • F y) =ᶠ[𝓝 x] φ := by
      filter_upwards [isOpen_interior.mem_nhds (hχ_one (subset_closure hx))] with y hy
      have hχy : χ y = 1 := interior_subset hy
      simp [φ, hχy]
    rw [euclideanDiv_eq_trace (hηF_C1.differentiable one_ne_zero x), hev.fderiv_eq]
  rw [setIntegral_congr_fun hΩ_open.measurableSet hcongr,
    ← integral_indicator hΩ_open.measurableSet]
  have hind : (Ω.indicator fun x ↦
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ φ x).toLinearMap) =
      fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ φ x).toLinearMap *
        Ω.indicator 1 x := by
    ext x; by_cases hx : x ∈ Ω <;> simp [hx]
  rw [hind]
  have hu : LocallyIntegrableOn (Ω.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ))
      (⊤ : Opens (EuclideanSpace ℝ (Fin d))) volume :=
    ((locallyIntegrable_const (1 : ℝ)).indicator hΩ_open.measurableSet).locallyIntegrableOn _
  have hfin : ∀ K, IsCompact K → K ⊆ ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _) →
      ∃ U : Opens (EuclideanSpace ℝ (Fin d)),
        K ⊆ (U : Set (EuclideanSpace ℝ (Fin d))) ∧
          TauCeti.totalVariationOn volume U (Ω.indicator 1) ≠ ⊤ :=
    fun _ _ hK ↦ ⟨⊤, hK, by rwa [← TauCeti.perimeter_def]⟩
  rw [TauCeti.integral_trace_fderiv_mul_indicator_eq_integral_inner_outerNormal hu hfin hφ_C1
    hφ_cpt (subset_univ _)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [TauCeti.ae_mem_reducedBoundary] with y hy
  simp [φ, hη.2 _ (TauCeti.reducedBoundary_subset_frontier hy)]

/-- Integration by parts on a bounded open finite-perimeter domain $\Omega \subseteq \mathbb{R}^d$:
for every $C^1$ function $\eta$ vanishing on $\partial\Omega$ and every $C^1$ vector field $F$,
$\int_\Omega \langle F(x), \nabla \eta(x)\rangle\,dx =
  -\int_\Omega \eta(x)\,\mathrm{div}\,F(x)\,dx$. -/
theorem setIntegral_inner_gradient_eq_neg_setIntegral_mul_div
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_perim : TauCeti.perimeter volume ⊤ Ω ≠ ⊤)
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : IsZeroBoundaryC1 Ω η)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F) :
    ∫ x in Ω, ⟪F x, ∇ η x⟫_ℝ = -∫ x in Ω, η x * euclideanDiv F x := by
  have hzero := setIntegral_euclideanDiv_smul_eq_zero hΩ_open hΩ_bdd hΩ_perim hη hF
  have hpt : ∀ x, euclideanDiv (fun y ↦ η y • F y) x =
      ⟪F x, ∇ η x⟫_ℝ + η x * euclideanDiv F x := fun x ↦ by
    rw [euclideanDiv_fun_smul (hη.1.differentiable one_ne_zero x)
      (hF.differentiable one_ne_zero x), real_inner_comm]
  simp_rw [hpt] at hzero
  have hint1 : IntegrableOn (fun x ↦ ⟪F x, ∇ η x⟫_ℝ) Ω volume :=
    integrableOn_of_continuous_of_isBounded
      (hF.continuous.inner (continuous_gradient_of_contDiff_one hη.1)) hΩ_bdd
  have hint2 : IntegrableOn (fun x ↦ η x * euclideanDiv F x) Ω volume :=
    integrableOn_of_continuous_of_isBounded
      (hη.1.continuous.mul (contDiff_euclideanDiv hF)) hΩ_bdd
  rw [integral_add hint1 hint2] at hzero
  linarith

end IntegrationByParts

/-! ### Variational–Poisson equivalence and strict uniqueness -/

section VariationalPoissonEquivalence

variable {d : ℕ}

private lemma gradient_sub_of_contDiff_one {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (u - v) x = ∇ u x - ∇ v x := by
  change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ (u - v) x) = _
  rw [fderiv_sub (hu.differentiable one_ne_zero x) (hv.differentiable one_ne_zero x), map_sub]; rfl

private lemma gradient_add_const_smul_of_contDiff_one {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (u + t • v) x = ∇ u x + t • ∇ v x := by
  change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ (u + t • v) x) = _
  have htv : DifferentiableAt ℝ (t • v) x := (hv.differentiable one_ne_zero x).const_smul t
  rw [fderiv_add (hu.differentiable one_ne_zero x) htv,
    fderiv_const_smul (hv.differentiable one_ne_zero x), map_add, map_smul]; rfl

/-- Exact first-variation and quadratic-expansion identity for `gradFitEnergy` on a bounded open
finite-perimeter domain $\Omega \subseteq \mathbb{R}^d$: for any $C^1$ vector field $g$, any
$w_n$ satisfying `IsZeroBoundaryC2 Ω wn`, and any $w$ satisfying `IsZeroBoundaryC1 Ω w`,
$$E_{\Omega,g}(w) = E_{\Omega,g}(w_n)
  - 2 \int_\Omega (w - w_n)(\Delta w_n - \mathrm{div}\,g)\,dx
  + \int_\Omega \|\nabla w - \nabla w_n\|^2\,dx.$$ -/
theorem gradFitEnergy_eq_sub_two_mul_add
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_perim : TauCeti.perimeter volume ⊤ Ω ≠ ⊤)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hg : ContDiff ℝ 1 g)
    {wn : EuclideanSpace ℝ (Fin d) → ℝ} (hwn : IsZeroBoundaryC2 Ω wn)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : IsZeroBoundaryC1 Ω w) :
    gradFitEnergy Ω g w = gradFitEnergy Ω g wn -
      2 * (∫ x in Ω, (w x - wn x) * (Δ wn x - euclideanDiv g x)) +
      ∫ x in Ω, ‖∇ w x - ∇ wn x‖ ^ 2 := by
  have hwn1 : IsZeroBoundaryC1 Ω wn := hwn.isZeroBoundaryC1
  have hη : IsZeroBoundaryC1 Ω (w - wn) := hw.sub hwn1
  have hF_C1 : ContDiff ℝ 1 (fun x ↦ ∇ wn x - g x) :=
    (contDiff_gradient_of_contDiff_two hwn.1).sub hg
  have hexpand : ∀ x, ‖∇ w x - g x‖ ^ 2 =
      (‖∇ wn x - g x‖ ^ 2 + 2 * ⟪∇ wn x - g x, ∇ (w - wn) x⟫_ℝ) + ‖∇ w x - ∇ wn x‖ ^ 2 := fun x ↦ by
    have hdecomp : ∇ w x - g x = (∇ wn x - g x) + (∇ w x - ∇ wn x) := by abel
    rw [hdecomp, norm_add_sq_real, gradient_sub_of_contDiff_one hw.1 hwn1.1 x]
  have hint_wn : IntegrableOn (fun x ↦ ‖∇ wn x - g x‖ ^ 2) Ω volume :=
    integrableOn_gradFitEnergy_integrand hΩ_bdd hg.continuous hwn1.1
  have hint_cross : IntegrableOn (fun x ↦ 2 * ⟪∇ wn x - g x, ∇ (w - wn) x⟫_ℝ) Ω volume :=
    integrableOn_of_continuous_of_isBounded
      (continuous_const.mul (hF_C1.continuous.inner (continuous_gradient_of_contDiff_one hη.1)))
      hΩ_bdd
  have hint_sum : IntegrableOn
      (fun x ↦ ‖∇ wn x - g x‖ ^ 2 + 2 * ⟪∇ wn x - g x, ∇ (w - wn) x⟫_ℝ) Ω volume :=
    hint_wn.add hint_cross
  have hint_diff : IntegrableOn (fun x ↦ ‖∇ w x - ∇ wn x‖ ^ 2) Ω volume :=
    integrableOn_of_continuous_of_isBounded
      (((continuous_gradient_of_contDiff_one hw.1).sub
        (continuous_gradient_of_contDiff_one hwn1.1)).norm.pow 2) hΩ_bdd
  rw [gradFitEnergy_def, gradFitEnergy_def]
  simp_rw [hexpand]
  rw [integral_add hint_sum hint_diff, integral_add hint_wn hint_cross, integral_const_mul,
    setIntegral_inner_gradient_eq_neg_setIntegral_mul_div hΩ_open hΩ_bdd hΩ_perim hη hF_C1]
  have hdiv : ∀ x, (w - wn) x * euclideanDiv (fun y ↦ ∇ wn y - g y) x =
      (w x - wn x) * (Δ wn x - euclideanDiv g x) := fun x ↦ by
    change (w x - wn x) * euclideanDiv (∇ wn - g) x = _
    rw [euclideanDiv_sub ((contDiff_gradient_of_contDiff_two hwn.1).differentiable one_ne_zero x)
      (hg.differentiable one_ne_zero x), euclideanDiv_gradient_eq_laplacian wn x hwn.1.contDiffAt]
  simp_rw [hdiv]; ring

/-- Orthogonal energy decomposition at a Poisson solution: if `wn` solves
`IsGradFitPoissonSolution Ω g wn`, then for every $w$ satisfying `IsZeroBoundaryC1 Ω w`,
$E_{\Omega,g}(w) = E_{\Omega,g}(w_n) + \int_\Omega \|\nabla w - \nabla w_n\|^2\,dx$. -/
theorem gradFitEnergy_eq_add_of_isGradFitPoissonSolution
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_perim : TauCeti.perimeter volume ⊤ Ω ≠ ⊤)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hg : ContDiff ℝ 1 g)
    {wn : EuclideanSpace ℝ (Fin d) → ℝ} (hsol : IsGradFitPoissonSolution Ω g wn)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : IsZeroBoundaryC1 Ω w) :
    gradFitEnergy Ω g w = gradFitEnergy Ω g wn + ∫ x in Ω, ‖∇ w x - ∇ wn x‖ ^ 2 := by
  rw [gradFitEnergy_eq_sub_two_mul_add hΩ_open hΩ_bdd hΩ_perim hg hsol.1 hw,
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hsol.2 x hx, sub_self, mul_zero]]
  ring

/-- Every $C^2$ Dirichlet Poisson solution minimizes `gradFitEnergy Ω g` over all `IsZeroBoundaryC1`
functions on a bounded open finite-perimeter domain $\Omega$. -/
theorem gradFitEnergy_le_of_isGradFitPoissonSolution
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_perim : TauCeti.perimeter volume ⊤ Ω ≠ ⊤)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hg : ContDiff ℝ 1 g)
    {wn : EuclideanSpace ℝ (Fin d) → ℝ} (hsol : IsGradFitPoissonSolution Ω g wn)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : IsZeroBoundaryC1 Ω w) :
    gradFitEnergy Ω g wn ≤ gradFitEnergy Ω g w := by
  rw [gradFitEnergy_eq_add_of_isGradFitPoissonSolution hΩ_open hΩ_bdd hΩ_perim hg hsol hw]
  linarith [integral_nonneg (μ := volume.restrict Ω) fun x : EuclideanSpace ℝ (Fin d) ↦
    sq_nonneg ‖∇ w x - ∇ wn x‖]

private lemma eq_zero_on_open_of_forall_bump_integral_eq_zero
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {r : EuclideanSpace ℝ (Fin d) → ℝ} (hr : Continuous r)
    (hvanish : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ φ → tsupport φ ⊆ Ω → ∫ x in Ω, φ x * r x = 0) :
    ∀ x ∈ Ω, r x = 0 := by
  intro x₀ hx₀
  by_contra hne
  have hpos_sq : 0 < r x₀ ^ 2 / 2 := by positivity
  obtain ⟨ε₁, hε₁, hballΩ⟩ := Metric.isOpen_iff.mp hΩ_open x₀ hx₀
  obtain ⟨ε₂, hε₂, hball_r⟩ := Metric.continuousAt_iff.mp hr.continuousAt (|r x₀| / 2)
    (half_pos (abs_pos.mpr hne))
  let δ : ℝ := min ε₁ ε₂ / 2
  have hδ : 0 < δ := half_pos (lt_min hε₁ hε₂)
  have hcb_sub_Ω : closedBall x₀ δ ⊆ Ω :=
    (closedBall_subset_ball (half_lt_self (lt_min hε₁ hε₂))).trans
      ((ball_subset_ball (min_le_left _ _)).trans hballΩ)
  have hcb_sub_r : closedBall x₀ δ ⊆ ball x₀ ε₂ :=
    (closedBall_subset_ball (half_lt_self (lt_min hε₁ hε₂))).trans
      (ball_subset_ball (min_le_right _ _))
  let φ : ContDiffBump x₀ := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  have hφ_tsupp : tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ Ω :=
    (closure_minimal (by rw [φ.support_eq]; exact ball_subset_closedBall)
      isClosed_closedBall).trans hcb_sub_Ω
  have h0 : ∫ x in Ω, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * (r x₀ * r x) = 0 := by
    have hmul : (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * (r x₀ * r x)) =
        fun x ↦ r x₀ * ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x * r x) := by ext x; ring
    rw [hmul, integral_const_mul, hvanish φ φ.contDiff hφ_tsupp, mul_zero]
  have hprod_of_cb : ∀ x ∈ closedBall x₀ δ, r x₀ ^ 2 / 2 ≤ r x₀ * r x := fun x hx_cb ↦ by
    have hdist : |r x - r x₀| < |r x₀| / 2 := by
      simpa [Real.dist_eq] using hball_r (hcb_sub_r hx_cb)
    have habs : |r x₀ * (r x - r x₀)| ≤ r x₀ ^ 2 / 2 := by
      calc |r x₀ * (r x - r x₀)| = |r x₀| * |r x - r x₀| := abs_mul _ _
        _ ≤ |r x₀| * (|r x₀| / 2) := mul_le_mul_of_nonneg_left hdist.le (abs_nonneg _)
        _ = r x₀ ^ 2 / 2 := by rw [← mul_div_assoc, ← sq, sq_abs]
    linarith [(abs_le.mp habs).1]
  have hpt_nonneg : ∀ x, 0 ≤ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * (r x₀ * r x) := fun x ↦ by
    by_cases hx : x ∈ Function.support (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    · rw [φ.support_eq] at hx
      exact mul_nonneg φ.nonneg (hpos_sq.le.trans (hprod_of_cb x (ball_subset_closedBall hx)))
    · rw [Function.notMem_support.mp hx, zero_mul]
  let B : Set (EuclideanSpace ℝ (Fin d)) := ball x₀ (δ / 2)
  have hB_sub_cb : B ⊆ closedBall x₀ δ :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (half_le_self hδ.le))
  have hB_sub : B ⊆ Ω := hB_sub_cb.trans hcb_sub_Ω
  have hint : IntegrableOn (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * (r x₀ * r x))
      Ω volume :=
    integrableOn_of_continuous_of_isBounded
      ((φ.contDiff (n := 1)).continuous.mul (continuous_const.mul hr)) hΩ_bdd
  have hB_pos : 0 < volume.real B :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨x₀, mem_ball_self (half_pos hδ)⟩).ne'
      measure_ball_lt_top.ne
  have hle1 : ∫ x in B, (r x₀ ^ 2 / 2) ≤
      ∫ x in B, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * (r x₀ * r x) :=
    setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) (hint.mono_set hB_sub)
      measurableSet_ball fun x hx ↦ by
        rw [φ.one_of_mem_closedBall (ball_subset_closedBall hx), one_mul]
        exact hprod_of_cb x (hB_sub_cb hx)
  have hle2 : ∫ x in B, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * (r x₀ * r x) ≤
      ∫ x in Ω, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * (r x₀ * r x) :=
    setIntegral_mono_set hint (Eventually.of_forall hpt_nonneg) (Eventually.of_forall hB_sub)
  rw [setIntegral_const, smul_eq_mul] at hle1
  linarith [mul_pos hB_pos hpos_sq]

/-- Exact equivalence between the least-squares gradient fitting variational problem and the
homogeneous Dirichlet Poisson problem on an open bounded finite-perimeter domain
$\Omega \subseteq \mathbb{R}^d$: for any $C^1$ vector field $g$ and any $w_n$ satisfying
`IsZeroBoundaryC2 Ω wn`, $w_n$ minimizes `gradFitEnergy Ω g` over `IsZeroBoundaryC2 Ω` if and only
if $\Delta w_n(x) = \mathrm{div}\,g(x)$ for every $x \in \Omega$. -/
theorem forall_gradFitEnergy_le_iff_laplacian_eq_div
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_perim : TauCeti.perimeter volume ⊤ Ω ≠ ⊤)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hg : ContDiff ℝ 1 g)
    {wn : EuclideanSpace ℝ (Fin d) → ℝ} (hwn : IsZeroBoundaryC2 Ω wn) :
    (∀ w, IsZeroBoundaryC2 Ω w → gradFitEnergy Ω g wn ≤ gradFitEnergy Ω g w) ↔
      ∀ x ∈ Ω, Δ wn x = euclideanDiv g x := by
  refine ⟨fun hmin ↦ ?_, fun hpde w hw ↦
    gradFitEnergy_le_of_isGradFitPoissonSolution hΩ_open hΩ_bdd hΩ_perim hg ⟨hwn, hpde⟩
      hw.isZeroBoundaryC1⟩
  have hsub_zero : ∀ x ∈ Ω, Δ wn x - euclideanDiv g x = 0 := by
    refine eq_zero_on_open_of_forall_bump_integral_eq_zero hΩ_open hΩ_bdd
      (hwn.1.continuous_laplacian.sub (contDiff_euclideanDiv hg)) fun φ hφ hφ_tsupp ↦ ?_
    have hφ_zb : IsZeroBoundaryC2 Ω φ := by
      refine ⟨hφ.of_le (by simp), fun x hx ↦ image_eq_zero_of_notMem_tsupport fun hts ↦ ?_⟩
      rw [frontier, hΩ_open.interior_eq] at hx
      exact hx.2 (hφ_tsupp hts)
    set A : ℝ := ∫ x in Ω, φ x * (Δ wn x - euclideanDiv g x)
    set B : ℝ := ∫ x in Ω, ‖∇ φ x‖ ^ 2
    have hB_nonneg : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
    have hquad : ∀ t : ℝ, 0 ≤ -2 * t * A + t ^ 2 * B := fun t ↦ by
      have hwt : IsZeroBoundaryC2 Ω (wn + t • φ) := hwn.add (hφ_zb.const_smul t)
      have hle := hmin (wn + t • φ) hwt
      have hid := gradFitEnergy_eq_sub_two_mul_add hΩ_open hΩ_bdd hΩ_perim hg hwn
        hwt.isZeroBoundaryC1
      have h1 : ∫ x in Ω, ((wn + t • φ) x - wn x) * (Δ wn x - euclideanDiv g x) = t * A := by
        have hpt : (fun x ↦ ((wn + t • φ) x - wn x) * (Δ wn x - euclideanDiv g x)) =
            fun x ↦ t * (φ x * (Δ wn x - euclideanDiv g x)) := by ext x; simp; ring
        rw [hpt, integral_const_mul]
      have h2 : ∫ x in Ω, ‖∇ (wn + t • φ) x - ∇ wn x‖ ^ 2 = t ^ 2 * B := by
        have hpt : (fun x ↦ ‖∇ (wn + t • φ) x - ∇ wn x‖ ^ 2) = fun x ↦ t ^ 2 * ‖∇ φ x‖ ^ 2 := by
          ext x
          rw [gradient_add_const_smul_of_contDiff_one hwn.isZeroBoundaryC1.1
            hφ_zb.isZeroBoundaryC1.1 t x, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            mul_pow, sq_abs]
        rw [hpt, integral_const_mul]
      rw [h1, h2] at hid
      linarith
    by_contra hA
    have hB1_pos : 0 < B + 1 := by linarith
    have hspec := hquad (A / (B + 1))
    have hneg : -2 * (A / (B + 1)) * A + (A / (B + 1)) ^ 2 * B < 0 := by
      have hcalc : -2 * (A / (B + 1)) * A + (A / (B + 1)) ^ 2 * B =
          -(A ^ 2 * (B + 2)) / (B + 1) ^ 2 := by field_simp [hB1_pos.ne']; ring
      rw [hcalc]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (sq_pos_of_ne_zero hA) (by linarith)))
        (sq_pos_of_pos hB1_pos)
    linarith
  exact fun x hx ↦ sub_eq_zero.mp (hsub_zero x hx)

/-- Variational–Poisson equivalence against the larger $C^1$ zero-boundary class
`IsZeroBoundaryC1 Ω`: an `IsZeroBoundaryC2 Ω` function minimizes `gradFitEnergy Ω g` over all
`IsZeroBoundaryC1 Ω` functions if and only if $\Delta w_n = \mathrm{div}\,g$ on $\Omega$. -/
theorem forall_isZeroBoundaryC1_gradFitEnergy_le_iff_laplacian_eq_div
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_perim : TauCeti.perimeter volume ⊤ Ω ≠ ⊤)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hg : ContDiff ℝ 1 g)
    {wn : EuclideanSpace ℝ (Fin d) → ℝ} (hwn : IsZeroBoundaryC2 Ω wn) :
    (∀ w, IsZeroBoundaryC1 Ω w → gradFitEnergy Ω g wn ≤ gradFitEnergy Ω g w) ↔
      ∀ x ∈ Ω, Δ wn x = euclideanDiv g x :=
  ⟨fun hmin ↦ (forall_gradFitEnergy_le_iff_laplacian_eq_div hΩ_open hΩ_bdd hΩ_perim hg hwn).mp
    (fun w hw ↦ hmin w hw.isZeroBoundaryC1),
   fun hpde w hw ↦
    gradFitEnergy_le_of_isGradFitPoissonSolution (w := w) hΩ_open hΩ_bdd hΩ_perim hg
      ⟨hwn, hpde⟩ hw⟩

/-- On any open bounded subset $\Omega \subseteq \mathbb{R}^d$ with $d \ne 0$, a $C^1$ function
$\eta$ vanishing on $\partial\Omega$ whose gradient vanishes identically on $\Omega$ vanishes on
$\overline{\Omega}$. -/
theorem eqOn_zero_closure_of_isZeroBoundaryC1_of_gradient_eq_zero [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : IsZeroBoundaryC1 Ω η)
    (hgrad : ∀ x ∈ Ω, ∇ η x = 0) : EqOn η 0 (closure Ω) := by
  intro x hx
  rw [Pi.zero_apply]
  rw [closure_eq_self_union_frontier] at hx
  rcases hx with hxΩ | hx_front
  · let e : EuclideanSpace ℝ (Fin d) := stdBasisVec ⟨0, NeZero.pos d⟩
    have he_norm : ‖e‖ = 1 := norm_stdBasisVec _
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ ∀ s ∈ Icc 0 t, x + s • e ∈ Ω}
    have h0S : (0 : ℝ) ∈ S := ⟨le_rfl, fun s hs ↦ by simpa [le_antisymm hs.2 hs.1] using hxΩ⟩
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hΩ_bdd
    have hS_bdd : BddAbove S := by
      refine ⟨C + ‖x‖, fun t ht ↦ ?_⟩
      have hmem : x + t • e ∈ Ω := ht.2 t ⟨ht.1, le_rfl⟩
      have hnorm : t ≤ ‖x + t • e‖ + ‖x‖ := by
        calc t = |t| * ‖e‖ := by rw [abs_of_nonneg ht.1, he_norm, mul_one]
          _ = ‖t • e‖ := (norm_smul t e).symm
          _ = ‖(x + t • e) - x‖ := by rw [add_sub_cancel_left]
          _ ≤ ‖x + t • e‖ + ‖x‖ := norm_sub_le _ _
      linarith [hC _ hmem]
    set T : ℝ := sSup S
    have hT_nonneg : 0 ≤ T := le_csSup hS_bdd h0S
    have hIco : ∀ s ∈ Ico 0 T, x + s • e ∈ Ω := fun s hs ↦ by
      obtain ⟨t, htS, hst⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hs.2
      exact htS.2 s ⟨hs.1, hst.le⟩
    obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.isOpen_iff.mp hΩ_open x hxΩ
    have hT_pos : 0 < T := by
      have hmemS : δ₀ / 2 ∈ S := ⟨(half_pos hδ₀).le, fun s hs ↦ hball₀ (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg hs.1, he_norm, mul_one]
        linarith [hs.2])⟩
      exact (half_pos hδ₀).trans_le (le_csSup hS_bdd hmemS)
    have hray_cont : Continuous (fun s : ℝ ↦ x + s • e) := by fun_prop
    have hT_clos : x + T • e ∈ closure Ω := by
      refine mem_closure_of_tendsto (f := fun s : ℝ ↦ x + s • e) (b := 𝓝[<] T)
        (hray_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [Ioo_mem_nhdsLT hT_pos] with s hs using hIco s ⟨hs.1.le, hs.2⟩
    have hT_not_Ω : x + T • e ∉ Ω := by
      intro hTΩ
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩ_open (x + T • e) hTΩ
      have hmemS : T + δ / 2 ∈ S := by
        refine ⟨by linarith, fun s hs ↦ ?_⟩
        by_cases hsT : s < T
        · exact hIco s ⟨hs.1, hsT⟩
        · push Not at hsT
          refine hball ?_
          have hsub : (x + s • e) - (x + T • e) = (s - T) • e := by rw [sub_smul]; abel
          rw [mem_ball, dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr hsT), he_norm, mul_one]
          linarith [hs.2]
      linarith [le_csSup hS_bdd hmemS]
    have hT_front : x + T • e ∈ frontier Ω := by
      rw [frontier, hΩ_open.interior_eq]; exact ⟨hT_clos, hT_not_Ω⟩
    let γ : ℝ → ℝ := fun s ↦ η (x + s • e)
    have hγ_cont : ContinuousOn γ (Icc 0 T) := (hη.1.continuous.comp hray_cont).continuousOn
    have hγ_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt γ 0 s := fun s hs ↦ by
      have hgrad_at : HasGradientAt η (∇ η (x + s • e)) (x + s • e) :=
        (hη.1.differentiable one_ne_zero (x + s • e)).hasGradientAt
      have hray_d : HasDerivAt (fun u : ℝ ↦ x + u • e) e s := by
        simpa only [one_smul] using ((hasDerivAt_id' s).smul_const e).const_add x
      have hcomp : HasDerivAt γ ⟪∇ η (x + s • e), e⟫_ℝ s := by
        simpa only [γ, Function.comp_def, InnerProductSpace.toDual_apply_apply] using
          hgrad_at.hasFDerivAt.comp_hasDerivAt s hray_d
      rwa [hgrad _ (hIco s ⟨hs.1.le, hs.2⟩), inner_zero_left] at hcomp
    have hγ_diff : DifferentiableOn ℝ γ (interior (Icc 0 T)) := fun s hs ↦
      (hγ_deriv s (by rwa [interior_Icc] at hs)).differentiableAt.differentiableWithinAt
    have hγ_mono : MonotoneOn γ (Icc 0 T) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hγ_cont hγ_diff
        (fun s hs ↦ by rw [(hγ_deriv s (by rwa [interior_Icc] at hs)).deriv])
    have hγ_anti : AntitoneOn γ (Icc 0 T) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hγ_cont hγ_diff
        (fun s hs ↦ by rw [(hγ_deriv s (by rwa [interior_Icc] at hs)).deriv])
    have hγ_eq : γ 0 = γ T :=
      le_antisymm (hγ_mono ⟨le_rfl, hT_nonneg⟩ ⟨hT_nonneg, le_rfl⟩ hT_nonneg)
        (hγ_anti ⟨le_rfl, hT_nonneg⟩ ⟨hT_nonneg, le_rfl⟩ hT_nonneg)
    simpa [γ, hη.2 _ hT_front] using hγ_eq
  · exact hη.2 x hx_front

/-- Strict uniqueness of the least-squares gradient fitting minimizer in positive dimension:
when $d \ne 0$ and $\Omega \subseteq \mathbb{R}^d$ is open, bounded, and of finite perimeter,
for any $C^1$ vector field $g$, any Poisson solution `wn` satisfying
`IsGradFitPoissonSolution Ω g wn`, and any $w$ satisfying `IsZeroBoundaryC1 Ω w`,
$E_{\Omega,g}(w) = E_{\Omega,g}(w_n)$ if and only if $w = w_n$ on $\overline{\Omega}$. -/
theorem gradFitEnergy_eq_iff_eqOn_closure [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_perim : TauCeti.perimeter volume ⊤ Ω ≠ ⊤)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hg : ContDiff ℝ 1 g)
    {wn : EuclideanSpace ℝ (Fin d) → ℝ} (hsol : IsGradFitPoissonSolution Ω g wn)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : IsZeroBoundaryC1 Ω w) :
    gradFitEnergy Ω g w = gradFitEnergy Ω g wn ↔ EqOn w wn (closure Ω) := by
  refine ⟨fun heq ↦ ?_, fun heq_cl ↦ ?_⟩
  · have hid := gradFitEnergy_eq_add_of_isGradFitPoissonSolution hΩ_open hΩ_bdd hΩ_perim hg hsol hw
    have hint_zero : ∫ x in Ω, ‖∇ w x - ∇ wn x‖ ^ 2 = 0 := by linarith
    have hcont_sq : Continuous (fun x ↦ ‖∇ w x - ∇ wn x‖ ^ 2) :=
      (((continuous_gradient_of_contDiff_one hw.1).sub
        (continuous_gradient_of_contDiff_one hsol.1.isZeroBoundaryC1.1)).norm.pow 2)
    have hint : IntegrableOn (fun x ↦ ‖∇ w x - ∇ wn x‖ ^ 2) Ω volume :=
      integrableOn_of_continuous_of_isBounded hcont_sq hΩ_bdd
    have hae : (fun x ↦ ‖∇ w x - ∇ wn x‖ ^ 2) =ᵐ[volume.restrict Ω] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hint).mp
        hint_zero
    have hpt_sq : EqOn (fun x ↦ ‖∇ w x - ∇ wn x‖ ^ 2) 0 Ω :=
      Measure.eqOn_open_of_ae_eq hae hΩ_open hcont_sq.continuousOn continuousOn_const
    have hgrad_zero : ∀ x ∈ Ω, ∇ (w - wn) x = 0 := fun x hx ↦ by
      rw [gradient_sub_of_contDiff_one hw.1 hsol.1.isZeroBoundaryC1.1 x]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hpt_sq hx))
    have hη_zero := eqOn_zero_closure_of_isZeroBoundaryC1_of_gradient_eq_zero hΩ_open hΩ_bdd
      (hw.sub hsol.1.isZeroBoundaryC1) hgrad_zero
    exact fun x hx ↦ sub_eq_zero.mp (hη_zero hx)
  · rw [gradFitEnergy_def, gradFitEnergy_def]
    refine setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ ?_
    have hev : w =ᶠ[𝓝 x] wn := by
      filter_upwards [hΩ_open.mem_nhds hx] with y hy using heq_cl (subset_closure hy)
    rw [hev.gradient_eq]

/-- Sharpness of `[NeZero d]` in `gradFitEnergy_eq_iff_eqOn_closure`: in dimension $d = 0$, the
open, bounded, finite-perimeter domain $\Omega = \mathrm{univ} \subseteq \mathbb{R}^0$ has empty
frontier, so both $w \equiv 1$ and $w_n \equiv 0$ satisfy `IsZeroBoundaryC2` and attain the same
energy $0$, while $w \ne w_n$ on $\overline{\Omega}$. -/
theorem exists_not_eqOn_closure_dim_zero :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 0)))
      (g : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0))
      (wn w : EuclideanSpace ℝ (Fin 0) → ℝ),
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧ TauCeti.perimeter volume ⊤ Ω ≠ ⊤ ∧
        ContDiff ℝ 1 g ∧ IsGradFitPoissonSolution Ω g wn ∧ IsZeroBoundaryC2 Ω w ∧
        gradFitEnergy Ω g w = gradFitEnergy Ω g wn ∧ ¬ EqOn w wn (closure Ω) := by
  refine ⟨univ, 0, 0, fun _ ↦ 1, isOpen_univ,
    isBounded_iff_forall_norm_le.mpr ⟨0, fun x _ ↦ by simp [Subsingleton.elim x 0]⟩,
    by simp, contDiff_const, ?_, ?_, ?_, ?_⟩
  · refine ⟨IsZeroBoundaryC2.zero univ, fun x _ ↦ ?_⟩
    change Δ (fun _ : EuclideanSpace ℝ (Fin 0) ↦ (0 : ℝ)) x = euclideanDiv (fun _ ↦ 0) x
    simp
  · exact ⟨contDiff_const, fun x hx ↦ by simp at hx⟩
  · have hgrad1 : ∇ (fun _ : EuclideanSpace ℝ (Fin 0) ↦ (1 : ℝ)) = 0 := gradient_fun_const' 1
    have hgrad0 : ∇ (0 : EuclideanSpace ℝ (Fin 0) → ℝ) = 0 := gradient_fun_const' 0
    simp [gradFitEnergy_def, hgrad1, hgrad0]
  · intro heq
    have h01 : (1 : ℝ) = 0 := heq (by simp : (0 : EuclideanSpace ℝ (Fin 0)) ∈ closure univ)
    norm_num at h01

end VariationalPoissonEquivalence

/-! ### Multi-dimensional ball instantiation and radial distance recovery -/

section BallInstantiation

variable {d : ℕ}

/-- Every open ball `Metric.ball c R` in `EuclideanSpace ℝ (Fin d)` has finite perimeter. -/
theorem perimeter_ball_ne_top (c : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    TauCeti.perimeter volume ⊤ (ball c R) ≠ ⊤ :=
  ((convex_ball c R).perimeter_lt_top isBounded_ball).ne

/-- On the open ball $B(0, R) \subseteq \mathbb{R}^d$ ($d \ne 0$, $R > 0$), the distance to the
boundary $\partial B(0, R)$ equals $R - \|x\|$. -/
theorem infDist_frontier_ball_eq_sub_norm [NeZero d] {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    infDist x (frontier (ball (0 : EuclideanSpace ℝ (Fin d)) R)) = R - ‖x‖ := by
  rw [frontier_ball (0 : EuclideanSpace ℝ (Fin d)) hR.ne']
  have hxR : ‖x‖ < R := by simpa using hx
  let p : EuclideanSpace ℝ (Fin d) :=
    if x = 0 then R • stdBasisVec ⟨0, NeZero.pos d⟩ else (R / ‖x‖) • x
  have hp_mem : p ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) R := by
    by_cases hx0 : x = 0 <;>
      simp [p, hx0, norm_smul, abs_of_pos hR, norm_ne_zero_iff.mpr]
  have hp_dist : dist x p = R - ‖x‖ := by
    by_cases hx0 : x = 0
    · simp [p, hx0, norm_smul, abs_of_pos hR]
    · have hne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
      have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hsub : x - p = ((‖x‖ - R) / ‖x‖) • x := by
        simp only [p, hx0, ↓reduceIte]
        rw [show x - (R / ‖x‖) • x = (1 - R / ‖x‖) • x by rw [sub_smul, one_smul]]
        congr 1; field_simp [hne]
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hpos,
        div_mul_cancel₀ _ hne, abs_of_neg (sub_neg.mpr hxR), neg_sub]
  refine le_antisymm ((infDist_le_dist_of_mem hp_mem).trans_eq hp_dist)
    ((le_infDist ⟨p, hp_mem⟩).mpr fun y hy ↦ ?_)
  have hyR : ‖y‖ = R := by simpa using hy
  rw [dist_eq_norm, norm_sub_rev, ← hyR]
  exact norm_sub_norm_le y x

/-- At any $x \ne 0$, the gradient of $y \mapsto R - \|y\|$ is $-\|x\|^{-1} x$. -/
theorem gradient_const_sub_norm (R : ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ∇ (fun y : EuclideanSpace ℝ (Fin d) ↦ R - ‖y‖) x = -(‖x‖⁻¹ • x) := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ R - ‖y‖) = fun y ↦ -sphereSignedDist R y := by
    ext y; rw [sphereSignedDist_apply]; ring
  have hg : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ -sphereSignedDist R y)
      (-(‖x‖⁻¹ • x)) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_neg]
    exact (hasGradientAt_sphereSignedDist R hx).hasFDerivAt.neg
  rw [hfun, hg.gradient]

/-- For any radially decreasing scalar function $w(x) = \psi(\|x\|)$ ($\psi'(\|x\|) < 0$ at
$x \ne 0$), gradient normalization yields the exact unit inward radial vector $-\|x\|^{-1} x$,
independently of the radial profile $\psi$. -/
theorem normalizedGrad_radial_eq_neg_inv_norm_smul {ψ : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (hψ : DifferentiableAt ℝ ψ ‖x‖)
    (hderiv : deriv ψ ‖x‖ < 0) :
    normalizedGrad (fun y : EuclideanSpace ℝ (Fin d) ↦ ψ ‖y‖) x = -(‖x‖⁻¹ • x) := by
  have hnorm_grad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) (‖x‖⁻¹ • x) x := by
    have hfun0 : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) = sphereSignedDist 0 := by ext y; simp
    rw [hfun0]
    exact hasGradientAt_sphereSignedDist (d := d) 0 hx
  have hcomp_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ψ ‖y‖)
      (deriv ψ ‖x‖ • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (‖x‖⁻¹ • x))) x := by
    simpa [Function.comp_def] using hψ.hasDerivAt.comp_hasFDerivAt x hnorm_grad.hasFDerivAt
  have hgrad_w : ∇ (fun y : EuclideanSpace ℝ (Fin d) ↦ ψ ‖y‖) x =
      (deriv ψ ‖x‖ * ‖x‖⁻¹) • x := by
    have hg : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ψ ‖y‖)
        (deriv ψ ‖x‖ • (‖x‖⁻¹ • x)) x := by
      rw [hasGradientAt_iff_hasFDerivAt, map_smul]; exact hcomp_fd
    rw [hg.gradient, smul_smul]
  have hpos_x : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm_gw : ‖∇ (fun y : EuclideanSpace ℝ (Fin d) ↦ ψ ‖y‖) x‖ = -deriv ψ ‖x‖ := by
    rw [hgrad_w, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_neg hderiv,
      abs_of_pos (inv_pos.mpr hpos_x), mul_assoc, inv_mul_cancel₀ hpos_x.ne', mul_one]
  rw [normalizedGrad_def, hnorm_gw, hgrad_w, smul_smul, ← neg_smul]
  congr 1; field_simp [hderiv.ne, hpos_x.ne']

/-- Gradient normalization of any radially decreasing function $w(x) = \psi(\|x\|)$ at $x \ne 0$
recovers the gradient $\nabla(y \mapsto R - \|y\|)(x)$. -/
theorem normalizedGrad_radial_eq_gradient_sub_norm (R : ℝ) {ψ : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (hψ : DifferentiableAt ℝ ψ ‖x‖)
    (hderiv : deriv ψ ‖x‖ < 0) :
    normalizedGrad (fun y : EuclideanSpace ℝ (Fin d) ↦ ψ ‖y‖) x =
      ∇ (fun y : EuclideanSpace ℝ (Fin d) ↦ R - ‖y‖) x := by
  rw [normalizedGrad_radial_eq_neg_inv_norm_smul hx hψ hderiv, gradient_const_sub_norm R hx]

/-- On the punctured ball $B(0, R) \setminus \{0\} \subseteq \mathbb{R}^d$ ($d \ne 0$, $R > 0$),
normalizing the gradient of any radially decreasing approximation $w(x) = \psi(\|x\|)$ recovers
the exact gradient of the boundary distance function
$y \mapsto \mathrm{dist}(y, \partial B(0, R))$. -/
theorem normalizedGrad_radial_eq_gradient_infDist_frontier_ball [NeZero d] {R : ℝ} (hR : 0 < R)
    {ψ : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx_ball : x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R) (hx : x ≠ 0)
    (hψ : DifferentiableAt ℝ ψ ‖x‖) (hderiv : deriv ψ ‖x‖ < 0) :
    normalizedGrad (fun y : EuclideanSpace ℝ (Fin d) ↦ ψ ‖y‖) x =
      ∇ (fun y : EuclideanSpace ℝ (Fin d) ↦
        infDist y (frontier (ball (0 : EuclideanSpace ℝ (Fin d)) R))) x := by
  have hev : (fun y : EuclideanSpace ℝ (Fin d) ↦
      infDist y (frontier (ball (0 : EuclideanSpace ℝ (Fin d)) R))) =ᶠ[𝓝 x]
      fun y ↦ R - ‖y‖ := by
    filter_upwards [isOpen_ball.mem_nhds hx_ball] with y hy
    exact infDist_frontier_ball_eq_sub_norm hR hy
  rw [hev.gradient_eq, normalizedGrad_radial_eq_gradient_sub_norm R hx hψ hderiv]

/-- Smooth inward linear radial vector field $g_d(x) = -\frac{1}{d}\,x$ on $\mathbb{R}^d$. -/
noncomputable def ballRadialField (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  -(1 / (d : ℝ)) • x

lemma ballRadialField_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ballRadialField d x = -(1 / (d : ℝ)) • x := rfl

@[simp, grind =]
lemma ballRadialField_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ballRadialField d x i = -(1 / (d : ℝ)) * x i := by simp [ballRadialField_def]

lemma contDiff_ballRadialField (d : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (ballRadialField d) := by
  change ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin d) ↦ -(1 / (d : ℝ)) • x)
  exact (contDiff_const (c := -(1 / (d : ℝ)))).smul contDiff_id

/-- When $1 \le d$, `ballRadialField d` has constant divergence $-1$ everywhere on
$\mathbb{R}^d$. -/
theorem euclideanDiv_ballRadialField {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanDiv (ballRadialField d) x = -1 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfun : ballRadialField d = fun y : EuclideanSpace ℝ (Fin d) ↦ (-(1 / (d : ℝ))) • id y := by
    ext y i; simp [ballRadialField_def]
  rw [hfun, euclideanDiv_const_smul (-(1 / (d : ℝ))) differentiableAt_id, euclideanDiv_id]
  field_simp [hd_ne]

/-- Explicit smooth zero-boundary quadratic Poisson solution
$w_n(x) = \frac{R^2 - \|x\|^2}{2d}$ on $B(0, R) \subseteq \mathbb{R}^d$. -/
noncomputable def ballPoissonSol (d : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (R ^ 2 - ‖x‖ ^ 2) / (2 * (d : ℝ))

lemma ballPoissonSol_def (d : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ballPoissonSol d R x = (R ^ 2 - ‖x‖ ^ 2) / (2 * (d : ℝ)) := rfl

@[simp, grind =]
lemma ballPoissonSol_apply (d : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ballPoissonSol d R x = (R ^ 2 - ‖x‖ ^ 2) / (2 * (d : ℝ)) := rfl

lemma contDiff_ballPoissonSol (d : ℕ) (R : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (ballPoissonSol d R) :=
  (contDiff_const.sub (contDiff_norm_sq ℝ)).div_const (2 * (d : ℝ))

/-- When $1 \le d$, the gradient of `ballPoissonSol d R` equals `ballRadialField d` everywhere on
$\mathbb{R}^d$. -/
theorem gradient_ballPoissonSol {d : ℕ} (hd : 1 ≤ d) (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (ballPoissonSol d R) x = ballRadialField d x := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfd : HasFDerivAt (ballPoissonSol d R)
      ((2 * (d : ℝ))⁻¹ • (-((2 : ℕ) • innerSL ℝ x))) x := by
    have hfun : ballPoissonSol d R = fun y ↦ (2 * (d : ℝ))⁻¹ * (R ^ 2 - ‖y‖ ^ 2) := by
      ext y; rw [ballPoissonSol_def, div_eq_inv_mul]
    rw [hfun]
    exact (((hasFDerivAt_const (R ^ 2) x).sub (hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul
      (2 * (d : ℝ))⁻¹).congr_fderiv (by simp)
  have hg : HasGradientAt (ballPoissonSol d R) ((2 * (d : ℝ))⁻¹ • (-((2 : ℝ) • x))) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hfd using 1; ext v; simp [two_smul]
  rw [hg.gradient, ballRadialField_def, smul_neg, smul_smul, ← neg_smul]
  congr 1; field_simp [hd_ne]

/-- When $1 \le d$, `ballPoissonSol d R` has constant Laplacian $-1$ everywhere on
$\mathbb{R}^d$. -/
theorem laplacian_ballPoissonSol {d : ℕ} (hd : 1 ≤ d) (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (ballPoissonSol d R) x = -1 := by
  rw [← euclideanDiv_gradient_eq_laplacian _ x (contDiff_ballPoissonSol d R).contDiffAt,
    show gradient (ballPoissonSol d R) = ballRadialField d from
      funext (gradient_ballPoissonSol hd R),
    euclideanDiv_ballRadialField hd x]

/-- On $B(0, R) \subseteq \mathbb{R}^d$ ($1 \le d$, $R > 0$), `ballPoissonSol d R` is a classical
$C^2$ zero-boundary Poisson solution for `ballRadialField d`. -/
theorem isGradFitPoissonSolution_ballPoissonSol {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) :
    IsGradFitPoissonSolution (ball (0 : EuclideanSpace ℝ (Fin d)) R) (ballRadialField d)
      (ballPoissonSol d R) := by
  have : NeZero d := ⟨by omega⟩
  refine ⟨⟨contDiff_ballPoissonSol d R, fun x hx ↦ ?_⟩, fun x _ ↦ ?_⟩
  · rw [frontier_ball (0 : EuclideanSpace ℝ (Fin d)) hR.ne', mem_sphere_zero_iff_norm] at hx
    simp [hx]
  · rw [laplacian_ballPoissonSol hd R x, euclideanDiv_ballRadialField hd x]

/-- Concrete instantiation of the variational–Poisson equivalence and strict uniqueness on
$B(0, R) \subseteq \mathbb{R}^d$ ($1 \le d$, $R > 0$): `ballPoissonSol d R` is the unique global
minimizer of `gradFitEnergy (ball 0 R) (ballRadialField d)` over all `IsZeroBoundaryC1` functions up
to equality on $\overline{B(0, R)} = \mathrm{closedBall}\,0\,R$. -/
theorem gradFitEnergy_ball_le_and_eq_iff {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R)
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsZeroBoundaryC1 (ball (0 : EuclideanSpace ℝ (Fin d)) R) w) :
    gradFitEnergy (ball (0 : EuclideanSpace ℝ (Fin d)) R) (ballRadialField d)
        (ballPoissonSol d R) ≤
      gradFitEnergy (ball (0 : EuclideanSpace ℝ (Fin d)) R) (ballRadialField d) w ∧
      (gradFitEnergy (ball (0 : EuclideanSpace ℝ (Fin d)) R) (ballRadialField d) w =
        gradFitEnergy (ball (0 : EuclideanSpace ℝ (Fin d)) R) (ballRadialField d)
          (ballPoissonSol d R) ↔
        EqOn w (ballPoissonSol d R) (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)) := by
  have : NeZero d := ⟨by omega⟩
  have hsol := isGradFitPoissonSolution_ballPoissonSol hd hR
  refine ⟨gradFitEnergy_le_of_isGradFitPoissonSolution isOpen_ball isBounded_ball
    (perimeter_ball_ne_top 0 R) (contDiff_ballRadialField d) hsol hw, ?_⟩
  rw [gradFitEnergy_eq_iff_eqOn_closure isOpen_ball isBounded_ball (perimeter_ball_ne_top 0 R)
    (contDiff_ballRadialField d) hsol hw, closure_ball (0 : EuclideanSpace ℝ (Fin d)) hR.ne']

/-- Skew-symmetric planar rotation generator $A = E_{0,1} - E_{1,0}$ on $\mathbb{R}^d$. -/
def swirlMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j : Fin d ↦
    if i.val = 0 ∧ j.val = 1 then (1 : ℝ)
    else if i.val = 1 ∧ j.val = 0 then (-1 : ℝ) else 0

lemma swirlMatrix_def (d : ℕ) :
    swirlMatrix d = Matrix.of fun i j : Fin d ↦
      if i.val = 0 ∧ j.val = 1 then (1 : ℝ)
      else if i.val = 1 ∧ j.val = 0 then (-1 : ℝ) else 0 := rfl

@[simp, grind =]
lemma swirlMatrix_apply (d : ℕ) (i j : Fin d) :
    swirlMatrix d i j =
      if i.val = 0 ∧ j.val = 1 then (1 : ℝ)
      else if i.val = 1 ∧ j.val = 0 then (-1 : ℝ) else 0 := rfl

@[simp, grind =]
lemma trace_swirlMatrix (d : ℕ) : (swirlMatrix d).trace = 0 := by
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp only [Matrix.diag_apply, swirlMatrix_apply]
  split_ifs with h1 h2
  · omega
  · omega
  · rfl

/-- Non-conservative vector field $g_{\mathrm{swirl}}(x) = -\frac{1}{d}\,x + A x$ on $\mathbb{R}^d$,
where $A = E_{0,1} - E_{1,0}$ is `swirlMatrix d` (divergence-free and rotational for $2 \le d$). -/
noncomputable def ballSwirlField (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ballRadialField d x + matVecMul (swirlMatrix d) x

lemma ballSwirlField_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ballSwirlField d x = ballRadialField d x + matVecMul (swirlMatrix d) x := rfl

lemma contDiff_ballSwirlField (d : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (ballSwirlField d) := by
  have hclm : matVecMul (swirlMatrix d) = Matrix.toEuclideanCLM (𝕜 := ℝ) (swirlMatrix d) :=
    funext (matVecMul_def (swirlMatrix d))
  change ContDiff ℝ n (fun x ↦ ballRadialField d x + matVecMul (swirlMatrix d) x)
  rw [hclm]
  exact contDiff_ballRadialField d |>.add (Matrix.toEuclideanCLM (𝕜 := ℝ) (swirlMatrix d)).contDiff

/-- In dimension $2 \le d$ and radius $R > 0$, `ballPoissonSol d R` solves the Dirichlet Poisson
problem for the non-conservative vector field `ballSwirlField d` on $B(0, R)$. -/
theorem isGradFitPoissonSolution_ballSwirlField {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) :
    IsGradFitPoissonSolution (ball (0 : EuclideanSpace ℝ (Fin d)) R) (ballSwirlField d)
      (ballPoissonSol d R) := by
  have hd1 : 1 ≤ d := by omega
  have hclm : matVecMul (swirlMatrix d) = Matrix.toEuclideanCLM (𝕜 := ℝ) (swirlMatrix d) :=
    funext (matVecMul_def (swirlMatrix d))
  have hA_diff : Differentiable ℝ (matVecMul (swirlMatrix d)) := by
    rw [hclm]; exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (swirlMatrix d)).differentiable
  refine ⟨(isGradFitPoissonSolution_ballPoissonSol hd1 hR).1, fun x _ ↦ ?_⟩
  change Δ (ballPoissonSol d R) x = euclideanDiv (ballRadialField d + matVecMul (swirlMatrix d)) x
  rw [laplacian_ballPoissonSol hd1 R x,
    euclideanDiv_add ((contDiff_ballRadialField d (n := 1)).differentiable one_ne_zero x)
      (hA_diff x),
    euclideanDiv_ballRadialField hd1 x, euclideanDiv_matVecMul (swirlMatrix d) x,
    trace_swirlMatrix, add_zero]

/-- In dimension $2 \le d$ and radius $R > 0$, the minimum least-squares gradient fitting energy
for `ballSwirlField d` on $B(0, R)$ is strictly positive, witnessing genuine non-zero-residual
$L^2$ Helmholtz projection onto gradients. -/
theorem gradFitEnergy_ballSwirlField_pos {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) :
    0 < gradFitEnergy (ball (0 : EuclideanSpace ℝ (Fin d)) R) (ballSwirlField d)
      (ballPoissonSol d R) := by
  have hd1 : 1 ≤ d := by omega
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  let x₀ : EuclideanSpace ℝ (Fin d) := (R / 2) • stdBasisVec i1
  have hx₀_ball : x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hR),
      norm_stdBasisVec, mul_one]
    exact half_lt_self hR
  have hAx₀ : matVecMul (swirlMatrix d) x₀ i0 = R / 2 := by
    rw [matVecMul_apply]
    simp only [swirlMatrix_apply, x₀, i0, PiLp.smul_apply, stdBasisVec_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i1]
    · simp [i1]
    · intro j _ hj
      have hj1 : j.val ≠ 1 := fun hval ↦ hj (Fin.ext hval)
      simp [hj1]
    · intro hmem; exact absurd (Finset.mem_univ i1) hmem
  have hres_pos : 0 < ‖∇ (ballPoissonSol d R) x₀ - ballSwirlField d x₀‖ ^ 2 := by
    rw [gradient_ballPoissonSol hd1 R x₀, ballSwirlField_def, sub_add_cancel_left, norm_neg]
    refine sq_pos_of_pos (lt_of_lt_of_le (half_pos hR) ?_)
    calc R / 2 = |matVecMul (swirlMatrix d) x₀ i0| :=
          (abs_of_pos (half_pos hR)).symm.trans (by rw [hAx₀])
      _ = ‖matVecMul (swirlMatrix d) x₀ i0‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖matVecMul (swirlMatrix d) x₀‖ := PiLp.norm_apply_le _ i0
  by_contra hnot_pos
  push Not at hnot_pos
  have heq0 : gradFitEnergy (ball (0 : EuclideanSpace ℝ (Fin d)) R) (ballSwirlField d)
      (ballPoissonSol d R) = 0 := le_antisymm hnot_pos (gradFitEnergy_nonneg _ _ _)
  have hcont : Continuous (fun x ↦ ‖∇ (ballPoissonSol d R) x - ballSwirlField d x‖ ^ 2) :=
    (((continuous_gradient_of_contDiff_one (contDiff_ballPoissonSol d R)).sub
      (contDiff_ballSwirlField d (n := 1)).continuous).norm.pow 2)
  have hint : IntegrableOn (fun x ↦ ‖∇ (ballPoissonSol d R) x - ballSwirlField d x‖ ^ 2)
      (ball (0 : EuclideanSpace ℝ (Fin d)) R) volume :=
    integrableOn_of_continuous_of_isBounded hcont isBounded_ball
  have hae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    hint).mp heq0
  have hpt := Measure.eqOn_open_of_ae_eq hae isOpen_ball hcont.continuousOn continuousOn_const
    hx₀_ball
  simp only [Pi.zero_apply] at hpt
  linarith

/-- Global optimality and strict uniqueness of `ballPoissonSol d R` for the non-conservative vector
field `ballSwirlField d` on $B(0, R) \subseteq \mathbb{R}^d$ ($2 \le d$, $R > 0$). -/
theorem gradFitEnergy_ballSwirlField_le_and_eq_iff {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R)
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsZeroBoundaryC1 (ball (0 : EuclideanSpace ℝ (Fin d)) R) w) :
    gradFitEnergy (ball (0 : EuclideanSpace ℝ (Fin d)) R) (ballSwirlField d)
        (ballPoissonSol d R) ≤
      gradFitEnergy (ball (0 : EuclideanSpace ℝ (Fin d)) R) (ballSwirlField d) w ∧
      (gradFitEnergy (ball (0 : EuclideanSpace ℝ (Fin d)) R) (ballSwirlField d) w =
        gradFitEnergy (ball (0 : EuclideanSpace ℝ (Fin d)) R) (ballSwirlField d)
          (ballPoissonSol d R) ↔
        EqOn w (ballPoissonSol d R) (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)) := by
  have : NeZero d := ⟨by omega⟩
  have hsol := isGradFitPoissonSolution_ballSwirlField hd hR
  refine ⟨gradFitEnergy_le_of_isGradFitPoissonSolution isOpen_ball isBounded_ball
    (perimeter_ball_ne_top 0 R) (contDiff_ballSwirlField d) hsol hw, ?_⟩
  rw [gradFitEnergy_eq_iff_eqOn_closure isOpen_ball isBounded_ball (perimeter_ball_ne_top 0 R)
    (contDiff_ballSwirlField d) hsol hw, closure_ball (0 : EuclideanSpace ℝ (Fin d)) hR.ne']

end BallInstantiation

end Papers.arxiv_2412_09200
