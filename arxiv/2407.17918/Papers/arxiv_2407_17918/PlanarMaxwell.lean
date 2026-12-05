module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandra Koulouri, Mike Brookes, and Ville Rimpilainen, "Vector tomography for reconstructing
electric fields with non-zero divergence in bounded domains", arXiv:2407.17918 (v1),
https://arxiv.org/abs/2407.17918v1 (DOI: 10.1016/j.jcp.2016.10.037). Original paper copyright (c)
2016/2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_17918.RadonGeometry
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Planar Vector Calculus, Quasi-Static Maxwell Relations, and Potential Uniqueness

Formalization of two-dimensional differential operators (divergence, scalar curl, vector curl,
scalar and vector Laplacians), total current density, quasi-static Maxwell and Poisson relations,
homogeneous Neumann boundary tangentiality, vector Laplacian source identities, and uniqueness of
the scalar electric potential up to vanishing boundary mean on $\overline{B(0, R)}$ from
Alexandra Koulouri, Mike Brookes, and Ville Rimpiläinen, *Vector tomography for reconstructing
electric fields with non-zero divergence in bounded domains* (`arXiv:2407.17918v1`).

## Main declarations

- **Planar differential operators & Helmholtz identities**: `Papers.arxiv_2407_17918.planarDiv`,
  `Papers.arxiv_2407_17918.planarScalarCurl`, `Papers.arxiv_2407_17918.planarVecCurl`,
  `Papers.arxiv_2407_17918.planarLaplacian`, `Papers.arxiv_2407_17918.planarVecLaplacian`,
  `Papers.arxiv_2407_17918.planarDiv_eq_inner_frame`,
  `Papers.arxiv_2407_17918.planarLaplacian_eq_planarDiv_gradient`,
  `Papers.arxiv_2407_17918.planarScalarCurl_planarVecCurl_eq_neg_planarLaplacian`,
  `Papers.arxiv_2407_17918.planarScalarCurl_gradient_eq_zero`,
  `Papers.arxiv_2407_17918.planarDiv_planarVecCurl_eq_zero`.
- **Quasi-static Maxwell, Poisson, Neumann & vector Laplacian source relations**:
  `Papers.arxiv_2407_17918.totalCurrentDensity`,
  `Papers.arxiv_2407_17918.planarDiv_totalCurrentDensity_eq_zero_of_maxwell`,
  `Papers.arxiv_2407_17918.planarDiv_smul_eq_neg_div_of_maxwell`,
  `Papers.arxiv_2407_17918.planarDiv_smul_gradient_eq`,
  `Papers.arxiv_2407_17918.inner_neg_gradient_eq_zero_of_neumann`,
  `Papers.arxiv_2407_17918.planarVecLaplacian_eq_gradient_div_sub_curl`,
  `Papers.arxiv_2407_17918.planarVecLaplacian_eq_gradient_div_of_irrotational`,
  `Papers.arxiv_2407_17918.planarVecLaplacian_eq_neg_inv_mul_gradient_div_of_maxwell`,
  `Papers.arxiv_2407_17918.eq_of_gradient_eq_of_boundary_integral_eq`.

## Source correspondence

From `UNMARKED_revision_koulouri.tex` (`arXiv:2407.17918v1`):
- Section 3.1 (`\label{th1}`, lines 409–460): total current density
  $j(x) = j^s(x) + \sigma(x) e(x)$, quasi-static Maxwell
  equations $\nabla \times e = 0$ and $\nabla \times h = j$, current conservation and source
  divergence relation $\nabla \cdot (\sigma e) = -\nabla \cdot j^s$, Poisson equation
  $\nabla \cdot (\sigma \nabla u) = \nabla \cdot j^s$, homogeneous Neumann
  tangentiality $\partial u / \partial \hat{n} = 0 \implies \hat{n} \cdot e = 0$ (`\label{p3}`,
  line 459), and potential uniqueness under $\int_{\partial\Omega} u\,dS = 0$.
- Section 3.6 (lines 697–704, Equations 701–703): vector Laplacian identity
  $\nabla^2 e = \nabla(\nabla \cdot e) - \nabla \times (\nabla \times e) = \nabla(\nabla \cdot e)
  = -\sigma^{-1} \nabla(\nabla \cdot j^s)$.
- Appendix (lines 1221–1250): scalar-potential Laplacian relations
  $\nabla \cdot (\nabla u) = \Delta u$ and $\nabla \times (\nabla^\perp p) = -\Delta p$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_17918

open InnerProductSpace MeasureTheory Real
open scoped Topology Interval

private noncomputable def coordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i

private lemma coordCLM_apply (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) :
    coordCLM i v = v.ofLp i := rfl

private lemma inner_two_vec (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma norm_sq_two_vec (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp

private lemma basis_single_apply (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, EuclideanSpace.single i 1⟫_ℝ = v.ofLp i := by
  fin_cases i <;> rw [inner_two_vec] <;> simp

private lemma fderiv_comp_ofLp_apply {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hF : DifferentiableAt ℝ F x) (i : Fin 2)
    (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ (F y).ofLp i) x v = (fderiv ℝ F x v).ofLp i := by
  have hc : HasFDerivAt (coordCLM i ∘ F) ((coordCLM i).comp (fderiv ℝ F x)) x :=
    (coordCLM i).hasFDerivAt.comp x hF.hasFDerivAt
  change fderiv ℝ (coordCLM i ∘ F) x v = _; rw [hc.fderiv]; rfl

private lemma differentiableAt_fderiv_apply_ofLp
    {e : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (he2 : ContDiffAt ℝ 2 e x) (i j : Fin 2) :
    DifferentiableAt ℝ (fun y ↦ (fderiv ℝ e y (EuclideanSpace.single j 1)).ofLp i) x :=
  ((coordCLM i).contDiff.contDiffAt.comp x
    ((he2.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const)).differentiableAt one_ne_zero

/-- Two-dimensional divergence $\nabla \cdot F(x) = \partial_x F_x(x) + \partial_y F_y(x)$. -/
noncomputable def planarDiv (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (fderiv ℝ F x (EuclideanSpace.single 0 1)).ofLp 0 +
    (fderiv ℝ F x (EuclideanSpace.single 1 1)).ofLp 1

lemma planarDiv_def (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    planarDiv F = fun x ↦ (fderiv ℝ F x (EuclideanSpace.single 0 1)).ofLp 0 +
      (fderiv ℝ F x (EuclideanSpace.single 1 1)).ofLp 1 := by rfl

@[simp, grind =] theorem planarDiv_apply (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarDiv F x = (fderiv ℝ F x (EuclideanSpace.single 0 1)).ofLp 0 +
      (fderiv ℝ F x (EuclideanSpace.single 1 1)).ofLp 1 := by rfl

/-- Two-dimensional scalar curl $\nabla \times F(x) = \partial_x F_y(x) - \partial_y F_x(x)$. -/
noncomputable def planarScalarCurl (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (fderiv ℝ F x (EuclideanSpace.single 0 1)).ofLp 1 -
    (fderiv ℝ F x (EuclideanSpace.single 1 1)).ofLp 0

lemma planarScalarCurl_def (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    planarScalarCurl F = fun x ↦ (fderiv ℝ F x (EuclideanSpace.single 0 1)).ofLp 1 -
      (fderiv ℝ F x (EuclideanSpace.single 1 1)).ofLp 0 := by rfl

@[simp, grind =] theorem planarScalarCurl_apply
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    planarScalarCurl F x = (fderiv ℝ F x (EuclideanSpace.single 0 1)).ofLp 1 -
      (fderiv ℝ F x (EuclideanSpace.single 1 1)).ofLp 0 := by rfl

/-- Two-dimensional vector curl $\nabla^\perp p(x) = (\partial_y p(x), -\partial_x p(x))$. -/
noncomputable def planarVecCurl (p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun
    | 0 => fderiv ℝ p x (EuclideanSpace.single 1 1)
    | 1 => -fderiv ℝ p x (EuclideanSpace.single 0 1)

lemma planarVecCurl_def (p : EuclideanSpace ℝ (Fin 2) → ℝ) :
    planarVecCurl p = fun x ↦ WithLp.toLp 2 fun
      | 0 => fderiv ℝ p x (EuclideanSpace.single 1 1)
      | 1 => -fderiv ℝ p x (EuclideanSpace.single 0 1) := by rfl

@[simp, grind =] theorem planarVecCurl_apply (p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarVecCurl p x = WithLp.toLp 2 fun
      | 0 => fderiv ℝ p x (EuclideanSpace.single 1 1)
      | 1 => -fderiv ℝ p x (EuclideanSpace.single 0 1) := by rfl

theorem planarVecCurl_ofLp_zero (p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (planarVecCurl p x).ofLp 0 = fderiv ℝ p x (EuclideanSpace.single 1 1) := by rfl

theorem planarVecCurl_ofLp_one (p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (planarVecCurl p x).ofLp 1 = -fderiv ℝ p x (EuclideanSpace.single 0 1) := by rfl

/-- Relation $\nabla^\perp p(x) = -\mathrm{perpUnit2}(\nabla p(x))$ between two-dimensional vector
curl and quarter-turn rotation of the gradient. -/
theorem planarVecCurl_eq_neg_perpUnit2_gradient (p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarVecCurl p x = -MeasureTheory.perpUnit2 (gradient p x) := by
  have hg0 : (gradient p x).ofLp 0 = fderiv ℝ p x (EuclideanSpace.single 0 1) := by
    rw [← basis_single_apply 0 (gradient p x), inner_gradient_left]
  have hg1 : (gradient p x).ofLp 1 = fderiv ℝ p x (EuclideanSpace.single 1 1) := by
    rw [← basis_single_apply 1 (gradient p x), inner_gradient_left]
  ext i; fin_cases i <;>
    simp [planarVecCurl_apply, MeasureTheory.perpUnit2_ofLp_zero,
      MeasureTheory.perpUnit2_ofLp_one, hg0, hg1]

/-- Two-dimensional scalar Laplacian $\Delta u(x) = \partial_{xx} u(x) + \partial_{yy} u(x)$. -/
noncomputable def planarLaplacian (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single 0 1)) x (EuclideanSpace.single 0 1) +
    fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single 1 1)) x (EuclideanSpace.single 1 1)

lemma planarLaplacian_def (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    planarLaplacian u = fun x ↦
      fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single 0 1)) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single 1 1)) x (EuclideanSpace.single 1 1) :=
  by rfl

@[simp, grind =] theorem planarLaplacian_apply (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarLaplacian u x =
      fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single 0 1)) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single 1 1)) x (EuclideanSpace.single 1 1) :=
  by rfl

/-- Two-dimensional vector Laplacian $\nabla^2 F(x) = (\Delta F_x(x), \Delta F_y(x))$. -/
noncomputable def planarVecLaplacian
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ planarLaplacian (fun y ↦ (F y).ofLp i) x

lemma planarVecLaplacian_def (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    planarVecLaplacian F = fun x ↦
      WithLp.toLp 2 fun i : Fin 2 ↦ planarLaplacian (fun y ↦ (F y).ofLp i) x := by rfl

@[simp, grind =] theorem planarVecLaplacian_apply
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    planarVecLaplacian F x =
      WithLp.toLp 2 fun i : Fin 2 ↦ planarLaplacian (fun y ↦ (F y).ofLp i) x := by rfl

theorem planarVecLaplacian_ofLp
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) :
    (planarVecLaplacian F x).ofLp i = planarLaplacian (fun y ↦ (F y).ofLp i) x := by rfl

/-- Total current density $j(x) = j^s(x) + \sigma(x) e(x)$ decomposing the current in a
conducting medium into primary source current $j^s$ and Ohmic conduction current $\sigma e$. -/
def totalCurrentDensity (j_s e : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (σ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  j_s x + σ x • e x

lemma totalCurrentDensity_def (j_s e : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (σ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    totalCurrentDensity j_s e σ = fun x ↦ j_s x + σ x • e x := by rfl

@[simp, grind =] theorem totalCurrentDensity_apply
    (j_s e : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (σ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    totalCurrentDensity j_s e σ x = j_s x + σ x • e x := by rfl

/-- Additivity of `planarDiv` at a point where both vector fields are differentiable. -/
theorem planarDiv_add {F G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    planarDiv (F + G) x = planarDiv F x + planarDiv G x := by
  simp only [planarDiv_apply, fderiv_add hF hG, add_apply, PiLp.add_apply]; ring

/-- Constant scalar-multiplication homogeneity of `planarDiv`. -/
theorem planarDiv_smul (c : ℝ) (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : planarDiv (c • F) x = c * planarDiv F x := by
  rw [planarDiv_apply, fderiv_const_smul_field]
  simp only [Pi.smul_apply, smul_apply, PiLp.smul_apply, smul_eq_mul, planarDiv_apply]; ring

/-- Negation equivariance of `planarDiv`. -/
theorem planarDiv_neg (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : planarDiv (-F) x = -planarDiv F x := by
  simp only [planarDiv_apply, fderiv_neg, neg_apply, PiLp.neg_apply]; ring

/-- Local germ invariance of `planarDiv` under eventual equality in a neighborhood of $x$. -/
theorem planarDiv_congr_nhds {F G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (h : F =ᶠ[𝓝 x] G) :
    planarDiv F x = planarDiv G x := by simp only [planarDiv_apply, h.fderiv_eq]

/-- Continuity of `planarDiv F` on an open set $U$ when $F \in C^1(U)$. -/
theorem continuousOn_planarDiv {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) :
    ContinuousOn (planarDiv F) U := by
  have hfd := hF.continuousOn_fderiv_of_isOpen hU le_rfl
  exact ((PiLp.continuous_apply 2 _ 0).comp_continuousOn (hfd.clm_apply continuousOn_const)).add
    ((PiLp.continuous_apply 2 _ 1).comp_continuousOn (hfd.clm_apply continuousOn_const))

/-- Orthonormal frame identity for two-dimensional divergence:
$\nabla \cdot F(x) = \langle DF(x)\omega, \omega \rangle +
\langle DF(x)\omega^\perp, \omega^\perp \rangle$ for every $\omega \in \mathbb{S}^1$. -/
theorem planarDiv_eq_inner_frame (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    planarDiv F x = ⟪fderiv ℝ F x ω.1, ω.1⟫_ℝ +
      ⟪fderiv ℝ F x (MeasureTheory.perpUnit2 ω.1), MeasureTheory.perpUnit2 ω.1⟫_ℝ := by
  have h1 : ω.1.ofLp 0 ^ 2 + ω.1.ofLp 1 ^ 2 = 1 := by
    have hω : ‖ω.1‖ = 1 := by simp
    linarith [norm_sq_two_vec ω.1, sq_eq_one_iff.mpr (Or.inl hω)]
  have hω_dec : ω.1 = ω.1.ofLp 0 • EuclideanSpace.single 0 1 +
      ω.1.ofLp 1 • EuclideanSpace.single 1 1 := by ext i; fin_cases i <;> simp
  have hp_dec : MeasureTheory.perpUnit2 ω.1 = (-ω.1.ofLp 1) • EuclideanSpace.single 0 1 +
      ω.1.ofLp 0 • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;>
      simp [MeasureTheory.perpUnit2_ofLp_zero, MeasureTheory.perpUnit2_ofLp_one]
  set D := fderiv ℝ F x
  have hDω : D ω.1 = ω.1.ofLp 0 • D (EuclideanSpace.single 0 1) +
      ω.1.ofLp 1 • D (EuclideanSpace.single 1 1) := by
    conv_lhs => rw [hω_dec, map_add, map_smul, map_smul]
  have hDp : D (MeasureTheory.perpUnit2 ω.1) = (-ω.1.ofLp 1) • D (EuclideanSpace.single 0 1) +
      ω.1.ofLp 0 • D (EuclideanSpace.single 1 1) := by
    conv_lhs => rw [hp_dec, map_add, map_smul, map_smul]
  rw [hDω, hDp]
  simp only [inner_two_vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    MeasureTheory.perpUnit2_ofLp_zero, MeasureTheory.perpUnit2_ofLp_one, planarDiv_apply]
  linear_combination -(D (EuclideanSpace.single 0 1)).ofLp 0 * h1 -
    (D (EuclideanSpace.single 1 1)).ofLp 1 * h1

/-- Divergence of the gradient of a $C^2$-at-$x$ scalar potential equals its planar Laplacian:
$\nabla \cdot (\nabla u)(x) = \Delta u(x)$. -/
theorem planarLaplacian_eq_planarDiv_gradient
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffAt ℝ 2 u x) :
    planarDiv (gradient u) x = planarLaplacian u x := by
  have hdiff_g : DifferentiableAt ℝ (gradient u) x :=
    (hu.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hg_coord : ∀ i : Fin 2, (fun y ↦ (gradient u y).ofLp i) =
      fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1) := fun i ↦ by
    ext y
    rw [← basis_single_apply i (gradient u y), inner_gradient_left]
  rw [planarDiv_apply, planarLaplacian_apply, ← fderiv_comp_ofLp_apply hdiff_g 0,
    ← fderiv_comp_ofLp_apply hdiff_g 1, hg_coord 0, hg_coord 1]

private noncomputable def negPerpUnit2CLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := -MeasureTheory.perpUnit2 v
  map_add' a b := by
    ext i; fin_cases i <;>
      simp [MeasureTheory.perpUnit2_ofLp_zero, MeasureTheory.perpUnit2_ofLp_one]; ring
  map_smul' c a := by
    ext i; fin_cases i <;>
      simp [MeasureTheory.perpUnit2_ofLp_zero, MeasureTheory.perpUnit2_ofLp_one]
  cont := MeasureTheory.continuous_perpUnit2.neg

private lemma differentiableAt_planarVecCurl
    {p : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hp : ContDiffAt ℝ 2 p x) :
    DifferentiableAt ℝ (planarVecCurl p) x := by
  have heq : planarVecCurl p = negPerpUnit2CLM ∘ gradient p :=
    funext fun y ↦ planarVecCurl_eq_neg_perpUnit2_gradient p y
  rw [heq]
  exact (negPerpUnit2CLM.contDiff.contDiffAt.comp x
    (hp.gradient_right (m := 1) le_rfl)).differentiableAt one_ne_zero

/-- Scalar curl of the two-dimensional vector curl of a $C^2$-at-$x$ stream potential equals its
negative Laplacian: $\nabla \times (\nabla^\perp p)(x) = -\Delta p(x)$. -/
theorem planarScalarCurl_planarVecCurl_eq_neg_planarLaplacian
    {p : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hp : ContDiffAt ℝ 2 p x) :
    planarScalarCurl (planarVecCurl p) x = -planarLaplacian p x := by
  have hcurl_d := differentiableAt_planarVecCurl hp
  have hc0 : (fun y ↦ (planarVecCurl p y).ofLp 0) =
      fun y ↦ fderiv ℝ p y (EuclideanSpace.single 1 1) :=
    funext fun y ↦ planarVecCurl_ofLp_zero p y
  have hc1 : (fun y ↦ (planarVecCurl p y).ofLp 1) =
      -(fun y ↦ fderiv ℝ p y (EuclideanSpace.single 0 1)) :=
    funext fun y ↦ planarVecCurl_ofLp_one p y
  rw [planarScalarCurl_apply, planarLaplacian_apply, ← fderiv_comp_ofLp_apply hcurl_d 1,
    ← fderiv_comp_ofLp_apply hcurl_d 0, hc1, hc0, fderiv_neg, neg_apply]
  ring

/-- Classical curl-of-gradient identity $\nabla \times (\nabla u) = 0$ on an open set $U$ for
$u \in C^2(U)$. -/
theorem planarScalarCurl_gradient_eq_zero {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) :
    planarScalarCurl (gradient u) x = 0 := by
  have hu2 := hu.contDiffAt (hU.mem_nhds hx)
  have hdiff_g : DifferentiableAt ℝ (gradient u) x :=
    (hu2.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hg_coord : ∀ i : Fin 2, (fun y ↦ (gradient u y).ofLp i) =
      fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1) := fun i ↦ by
    ext y; rw [← basis_single_apply i (gradient u y), inner_gradient_left]
  rw [planarScalarCurl_apply, ← fderiv_comp_ofLp_apply hdiff_g 1,
    ← fderiv_comp_ofLp_apply hdiff_g 0, hg_coord 1, hg_coord 0,
    TauCeti.fderiv_fderiv_apply_comm hu2 (by norm_num) (EuclideanSpace.single 1 1)
      (EuclideanSpace.single 0 1), sub_self]

/-- Classical divergence-of-curl identity $\nabla \cdot (\nabla^\perp p) = 0$ on an open set $U$
for $p \in C^2(U)$. -/
theorem planarDiv_planarVecCurl_eq_zero {p : EuclideanSpace ℝ (Fin 2) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hp : ContDiffOn ℝ 2 p U)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) :
    planarDiv (planarVecCurl p) x = 0 := by
  have hp2 := hp.contDiffAt (hU.mem_nhds hx)
  have hcurl_d := differentiableAt_planarVecCurl hp2
  have hc0 : (fun y ↦ (planarVecCurl p y).ofLp 0) =
      fun y ↦ fderiv ℝ p y (EuclideanSpace.single 1 1) :=
    funext fun y ↦ planarVecCurl_ofLp_zero p y
  have hc1 : (fun y ↦ (planarVecCurl p y).ofLp 1) =
      -(fun y ↦ fderiv ℝ p y (EuclideanSpace.single 0 1)) :=
    funext fun y ↦ planarVecCurl_ofLp_one p y
  rw [planarDiv_apply, ← fderiv_comp_ofLp_apply hcurl_d 0,
    ← fderiv_comp_ofLp_apply hcurl_d 1, hc0, hc1, fderiv_neg, neg_apply,
    TauCeti.fderiv_fderiv_apply_comm hp2 (by norm_num) (EuclideanSpace.single 1 1)
      (EuclideanSpace.single 0 1), add_neg_cancel]

/-- Current conservation under quasi-static Ampère's law: if $\nabla^\perp h = j^s + \sigma e$ on
an open set $U$ with $h \in C^2(U)$, then the total current density has zero divergence on $U$. -/
theorem planarDiv_totalCurrentDensity_eq_zero_of_maxwell
    {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    {j_s e : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {σ : EuclideanSpace ℝ (Fin 2) → ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hh : ContDiffOn ℝ 2 h U) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U)
    (hmax : ∀ y ∈ U, planarVecCurl h y = totalCurrentDensity j_s e σ y) :
    planarDiv (totalCurrentDensity j_s e σ) x = 0 := by
  have hev := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hmax
  rw [← planarDiv_congr_nhds hev]
  exact planarDiv_planarVecCurl_eq_zero hU hh hx

/-- Quasi-static Maxwell divergence relation: if $\nabla^\perp h = j^s + \sigma e$ on an open set
$U$ with $h \in C^2(U)$, then $\nabla \cdot (\sigma e)(x) = -\nabla \cdot j^s(x)$. -/
theorem planarDiv_smul_eq_neg_div_of_maxwell
    {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    {j_s e : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {σ : EuclideanSpace ℝ (Fin 2) → ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hh : ContDiffOn ℝ 2 h U) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U)
    (hj : DifferentiableAt ℝ j_s x) (hse : DifferentiableAt ℝ (fun y ↦ σ y • e y) x)
    (hmax : ∀ y ∈ U, planarVecCurl h y = j_s y + σ y • e y) :
    planarDiv (fun y ↦ σ y • e y) x = -planarDiv j_s x := by
  have hev := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hmax
  have hdiv : planarDiv (planarVecCurl h) x =
      planarDiv j_s x + planarDiv (fun y ↦ σ y • e y) x := by
    rw [planarDiv_congr_nhds hev]; exact planarDiv_add hj hse
  linarith [planarDiv_planarVecCurl_eq_zero hU hh hx]

/-- Scalar-potential Poisson equation: if $e = -\nabla u$ on an open set $U$ and
$\nabla \cdot (\sigma e)(x) = -\nabla \cdot j^s(x)$, then
$\nabla \cdot (\sigma \nabla u)(x) = \nabla \cdot j^s(x)$. -/
theorem planarDiv_smul_gradient_eq
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {j_s e : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {σ : EuclideanSpace ℝ (Fin 2) → ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) (he : ∀ y ∈ U, e y = -gradient u y)
    (hdiv : planarDiv (fun y ↦ σ y • e y) x = -planarDiv j_s x) :
    planarDiv (fun y ↦ σ y • gradient u y) x = planarDiv j_s x := by
  have hev : (fun y ↦ σ y • e y) =ᶠ[𝓝 x] -(fun y ↦ σ y • gradient u y) :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy ↦ by simp [he y hy, smul_neg]
  rw [planarDiv_congr_nhds hev, planarDiv_neg] at hdiv; linarith

/-- Homogeneous Neumann boundary condition $\langle \nabla u(x), n \rangle = 0$ implies that the
electric field $e(x) = -\nabla u(x)$ is tangential ($\langle -\nabla u(x), n \rangle = 0$). -/
theorem inner_neg_gradient_eq_zero_of_neumann {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x n : EuclideanSpace ℝ (Fin 2)} (hn : ⟪gradient u x, n⟫_ℝ = 0) :
    ⟪-gradient u x, n⟫_ℝ = 0 := by
  rw [inner_neg_left, hn, neg_zero]

/-- Two-dimensional vector Laplacian identity
$\nabla^2 e = \nabla(\nabla \cdot e) - \nabla^\perp(\nabla \times e)$ for $C^2$ vector fields on
an open set $U$. -/
theorem planarVecLaplacian_eq_gradient_div_sub_curl
    {e : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (he : ContDiffOn ℝ 2 e U)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) :
    planarVecLaplacian e x = gradient (planarDiv e) x - planarVecCurl (planarScalarCurl e) x := by
  have he2 := he.contDiffAt (hU.mem_nhds hx)
  have he_nhds : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 e y := he2.eventually (by simp)
  have hcomp : ∀ i : Fin 2, ContDiffAt ℝ 2 (fun y ↦ (e y).ofLp i) x := fun i ↦
    (coordCLM i).contDiff.contDiffAt.comp x he2
  have hd : ∀ i j : Fin 2,
      DifferentiableAt ℝ (fun y ↦ (fderiv ℝ e y (EuclideanSpace.single j 1)).ofLp i) x :=
    fun i j ↦ differentiableAt_fderiv_apply_ofLp he2 i j
  have hev : ∀ i j : Fin 2,
      (fun y ↦ fderiv ℝ (fun z ↦ (e z).ofLp i) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
        fun y ↦ (fderiv ℝ e y (EuclideanSpace.single j 1)).ofLp i := fun i j ↦
    he_nhds.mono fun y hy ↦ fderiv_comp_ofLp_apply (hy.differentiableAt (by norm_num)) i _
  have hgrad : ∀ k : Fin 2, (gradient (planarDiv e) x).ofLp k =
      fderiv ℝ (planarDiv e) x (EuclideanSpace.single k 1) := fun k ↦ by
    rw [← basis_single_apply k (gradient (planarDiv e) x), inner_gradient_left]
  have hfd_div : ∀ k : Fin 2, fderiv ℝ (planarDiv e) x (EuclideanSpace.single k 1) =
      fderiv ℝ (fun y ↦ (fderiv ℝ e y (EuclideanSpace.single 0 1)).ofLp 0) x
          (EuclideanSpace.single k 1) +
        fderiv ℝ (fun y ↦ (fderiv ℝ e y (EuclideanSpace.single 1 1)).ofLp 1) x
          (EuclideanSpace.single k 1) := fun k ↦ by
    rw [planarDiv_def, fderiv_fun_add (hd 0 0) (hd 1 1), add_apply]
  have hfd_curl : ∀ k : Fin 2, fderiv ℝ (planarScalarCurl e) x (EuclideanSpace.single k 1) =
      fderiv ℝ (fun y ↦ (fderiv ℝ e y (EuclideanSpace.single 0 1)).ofLp 1) x
          (EuclideanSpace.single k 1) -
        fderiv ℝ (fun y ↦ (fderiv ℝ e y (EuclideanSpace.single 1 1)).ofLp 0) x
          (EuclideanSpace.single k 1) := fun k ↦ by
    rw [planarScalarCurl_def, fderiv_fun_sub (hd 1 0) (hd 0 1), sub_apply]
  ext i; fin_cases i
  · simp only [Fin.isValue, Fin.zero_eta, planarVecLaplacian_apply, planarLaplacian_apply,
      PiLp.sub_apply, hgrad 0, planarVecCurl_ofLp_zero]
    rw [hfd_div 0, hfd_curl 1, (hev 0 0).fderiv_eq, (hev 0 1).fderiv_eq,
      ← (hev 1 0).fderiv_eq, ← (hev 1 1).fderiv_eq]
    linarith [TauCeti.fderiv_fderiv_apply_comm (hcomp 1) (by norm_num)
      (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)]
  · simp only [Fin.isValue, Fin.mk_one, planarVecLaplacian_apply, planarLaplacian_apply,
      PiLp.sub_apply, hgrad 1, planarVecCurl_ofLp_one]
    rw [hfd_div 1, hfd_curl 0, ← (hev 0 0).fderiv_eq, (hev 1 0).fderiv_eq,
      (hev 1 1).fderiv_eq, ← (hev 0 1).fderiv_eq]
    linarith [TauCeti.fderiv_fderiv_apply_comm (hcomp 0) (by norm_num)
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)]

/-- For an irrotational $C^2$ vector field on an open set $U$, the vector Laplacian reduces to the
gradient of the divergence: $\nabla^2 e = \nabla(\nabla \cdot e)$. -/
theorem planarVecLaplacian_eq_gradient_div_of_irrotational
    {e : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (he : ContDiffOn ℝ 2 e U)
    (hcurl : ∀ y ∈ U, planarScalarCurl e y = 0) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) :
    planarVecLaplacian e x = gradient (planarDiv e) x := by
  have hev := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hcurl
  have hvc : planarVecCurl (planarScalarCurl e) x = 0 := by
    ext i; fin_cases i <;> simp [planarVecCurl_apply, hev.fderiv_eq]
  rw [planarVecLaplacian_eq_gradient_div_sub_curl hU he hx, hvc, sub_zero]

/-- For constant nonzero conductivity $\sigma \neq 0$, an irrotational $C^2$ electric field
satisfying $\nabla \cdot (\sigma e) = -\nabla \cdot j^s$ on an open set $U$ satisfies
$\nabla^2 e = -\sigma^{-1}\nabla(\nabla \cdot j^s)$. -/
theorem planarVecLaplacian_eq_neg_inv_mul_gradient_div_of_maxwell
    {σ : ℝ} (hσ : σ ≠ 0) {e j_s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (he : ContDiffOn ℝ 2 e U)
    (hcurl : ∀ y ∈ U, planarScalarCurl e y = 0)
    (hmax : ∀ y ∈ U, planarDiv (fun z ↦ σ • e z) y = -planarDiv j_s y)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) :
    planarVecLaplacian e x = (-σ⁻¹) • gradient (planarDiv j_s) x := by
  have hev : planarDiv e =ᶠ[𝓝 x] (-σ⁻¹) • planarDiv j_s :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy ↦ by
      have hm : planarDiv (σ • e) y = -planarDiv j_s y := hmax y hy
      rw [planarDiv_smul] at hm
      simp only [Pi.smul_apply, smul_eq_mul, neg_mul]
      calc planarDiv e y = σ⁻¹ * (σ * planarDiv e y) := by field_simp [hσ]
        _ = σ⁻¹ * (-planarDiv j_s y) := by rw [hm]
        _ = -(σ⁻¹ * planarDiv j_s y) := by ring
  rw [planarVecLaplacian_eq_gradient_div_of_irrotational hU he hcurl hx, hev.gradient_eq]
  simpa using TauCeti.gradient_const_smul (𝕜 := ℝ) (F := EuclideanSpace ℝ (Fin 2))
    (-σ⁻¹) (f := planarDiv j_s) (x := x)

/-- Uniqueness of the scalar potential on $\overline{B(0, R)}$ ($R > 0$) up to boundary mean: if
$u_1, u_2$ are continuous on $\overline{B(0, R)}$, differentiable on $B(0, R)$, satisfy
$-\nabla u_1 = -\nabla u_2$ on $B(0, R)$, and have equal boundary integrals over
$\partial B(0, R)$, then $u_1 = u_2$ everywhere on $\overline{B(0, R)}$. -/
theorem eq_of_gradient_eq_of_boundary_integral_eq {R : ℝ} (hR : 0 < R)
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu₁_cont : ContinuousOn u₁ (Metric.closedBall 0 R))
    (hu₂_cont : ContinuousOn u₂ (Metric.closedBall 0 R))
    (hu₁_diff : DifferentiableOn ℝ u₁ (Metric.ball 0 R))
    (hu₂_diff : DifferentiableOn ℝ u₂ (Metric.ball 0 R))
    (hgrad : ∀ x ∈ Metric.ball 0 R, -gradient u₁ x = -gradient u₂ x)
    (hm : ∫ θ in (0 : ℝ)..(2 * Real.pi), u₁ (R • (MeasureTheory.unitCircleMap θ).1) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), u₂ (R • (MeasureTheory.unitCircleMap θ).1)) :
    ∀ x ∈ Metric.closedBall 0 R, u₁ x = u₂ x := by
  let d : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ u₁ x - u₂ x
  have hd_diff : DifferentiableOn ℝ d (Metric.ball 0 R) := hu₁_diff.sub hu₂_diff
  have hd_fderiv : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
      fderivWithin ℝ d (Metric.ball 0 R) x = 0 := by
    intro x hx
    have hx_nhds : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R ∈ 𝓝 x :=
      Metric.isOpen_ball.mem_nhds hx
    have h1 : DifferentiableAt ℝ u₁ x := hu₁_diff.differentiableAt hx_nhds
    have h2 : DifferentiableAt ℝ u₂ x := hu₂_diff.differentiableAt hx_nhds
    have hfe : fderiv ℝ u₁ x = fderiv ℝ u₂ x :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.injective
        (neg_inj.mp (hgrad x hx))
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hx]
    change fderiv ℝ (u₁ - u₂) x = 0
    rw [fderiv_sub h1 h2, hfe, sub_self]
  let c : ℝ := d 0
  have hd_ball : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, d x = c := fun x hx ↦
    (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) R).is_const_of_fderivWithin_eq_zero hd_diff
      hd_fderiv hx (Metric.mem_ball_self hR)
  have hd_cont : ContinuousOn d (Metric.closedBall 0 R) := hu₁_cont.sub hu₂_cont
  have hclosed : IsClosed (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ∩ d ⁻¹' {c}) :=
    hd_cont.preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_singleton
  have hball_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R ⊆
      Metric.closedBall 0 R ∩ d ⁻¹' {c} :=
    fun x hx ↦ ⟨Metric.ball_subset_closedBall hx, hd_ball x hx⟩
  have hclosure_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ⊆
      Metric.closedBall 0 R ∩ d ⁻¹' {c} := by
    have hcl := closure_minimal hball_sub hclosed
    rwa [closure_ball (0 : EuclideanSpace ℝ (Fin 2)) hR.ne'] at hcl
  have hd_closed : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R, d x = c :=
    fun x hx ↦ (hclosure_sub hx).2
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦ R • (MeasureTheory.unitCircleMap θ).1
  have hγ_mem : ∀ θ : ℝ, γ θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := fun θ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_unitCircleMap, mul_one,
      Real.norm_eq_abs, abs_of_pos hR]
  have hγ_cont : Continuous γ :=
    (continuous_subtype_val.comp MeasureTheory.continuous_unitCircleMap).const_smul R
  have hi₁ : IntervalIntegrable (fun θ ↦ u₁ (γ θ)) volume 0 (2 * Real.pi) :=
    (hu₁_cont.comp_continuous hγ_cont hγ_mem).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun θ ↦ u₂ (γ θ)) volume 0 (2 * Real.pi) :=
    (hu₂_cont.comp_continuous hγ_cont hγ_mem).intervalIntegrable _ _
  have hint_zero : (∫ θ in (0 : ℝ)..(2 * Real.pi), d (γ θ)) = 0 := by
    change (∫ θ in (0 : ℝ)..(2 * Real.pi), u₁ (γ θ) - u₂ (γ θ)) = 0
    rw [intervalIntegral.integral_sub hi₁ hi₂, hm, sub_self]
  have hint_const : (∫ θ in (0 : ℝ)..(2 * Real.pi), d (γ θ)) = (2 * Real.pi) * c := by
    have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi), d (γ θ)) =
        ∫ _ in (0 : ℝ)..(2 * Real.pi), c :=
      intervalIntegral.integral_congr fun θ _ ↦ hd_closed (γ θ) (hγ_mem θ)
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hc0 : c = 0 :=
    (mul_eq_zero.mp (hint_const.symm.trans hint_zero)).resolve_left Real.two_pi_pos.ne'
  intro x hx
  exact sub_eq_zero.mp ((hd_closed x hx).trans hc0)

end Papers.arxiv_2407_17918
