module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Łoś, Tomasz Służalec, Maciej
   Paszyński, Eirik Valseth, "Stabilization of isogeometric finite element method with optimal
   test functions computed from $L_2$ norm residual minimization", arXiv:2411.15565 (v1),
   https://arxiv.org/abs/2411.15565. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15565.ModelProblems

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Optimal Test Functions, Least-Squares, Galerkin/Least-Squares, and SUPG Formulations

Formalizes the variational formulations and derivations from Sections 2.2–2.4 and Section 3 of
`arXiv:2411.15565v1` on $\Omega_L = (0, L)^2$:
1. The rectangular domain `box2DClosed L` / `box2DOpen L`, $L^2(\Omega_L)$ inner products
   `boxL2Inner` / `boxGradInner`, and Cauchy–Schwarz inequalities on continuous functions.
2. The Bubnov–Galerkin bilinear form `bubnovGalerkinForm`, the
   Petrov–Galerkin residual form `petrovGalerkinResidualForm`,
   the $L_2$-optimal test function `l2OptimalTest` (`\label{eq:optimall}`–`\label{eq:l2}`) with
   its Riesz uniqueness theorem `eq_l2OptimalTest_of_forall_boxL2Inner_eq`, and the symmetric
   least-squares weak form `leastSquaresForm`.
3. Integration by parts on $\Omega_L = (0, L)^2$
   (`boxL2Inner_laplacian_eq_neg_grad_of_eq_zero_frontier`) and exact derivation of the stabilized
   Galerkin/least-squares bilinear form `stabilizedForm`
   from testing with $w_h = \hat{v}_h + h^{-1} v_h$ (`boxL2Inner_combinedTest_eq_stabilizedForm`).
4. The Streamline-Upwind Petrov–Galerkin (SUPG) formulation `supgForm` and stabilization parameter
   `supgTau`, together with a witness for the sign discrepancy in
   the printed residual `supgPrintedResidual`.

## Main declarations

- `Papers.arxiv_2411_15565.box2DClosed`,
  `Papers.arxiv_2411_15565.box2DOpen`,
  `Papers.arxiv_2411_15565.mem_box2DClosed_iff`,
  `Papers.arxiv_2411_15565.mem_box2DOpen_iff`,
  `Papers.arxiv_2411_15565.mem_frontier_box2DClosed_iff`
- `Papers.arxiv_2411_15565.convectionDeriv`,
  `Papers.arxiv_2411_15565.boxL2Inner`,
  `Papers.arxiv_2411_15565.boxL2NormSq`,
  `Papers.arxiv_2411_15565.boxGradInner`,
  `Papers.arxiv_2411_15565.boxGradNormSq`,
  `Papers.arxiv_2411_15565.boxL2Inner_sq_le`,
  `Papers.arxiv_2411_15565.boxGradInner_sq_le`
- `Papers.arxiv_2411_15565.bubnovGalerkinForm`,
  `Papers.arxiv_2411_15565.petrovGalerkinResidualForm`,
  `Papers.arxiv_2411_15565.l2OptimalTest`,
  `Papers.arxiv_2411_15565.boxL2Inner_l2OptimalTest_eq`,
  `Papers.arxiv_2411_15565.eq_l2OptimalTest_of_forall_boxL2Inner_eq`,
  `Papers.arxiv_2411_15565.leastSquaresForm`,
  `Papers.arxiv_2411_15565.petrovGalerkinResidualForm_l2OptimalTest`,
  `Papers.arxiv_2411_15565.leastSquaresForm_comm`,
  `Papers.arxiv_2411_15565.leastSquaresForm_self_nonneg`
- `Papers.arxiv_2411_15565.stabilizedForm`,
  `Papers.arxiv_2411_15565.boxL2Inner_laplacian_eq_neg_grad_of_eq_zero_frontier`,
  `Papers.arxiv_2411_15565.boxL2Inner_combinedTest_eq_stabilizedForm`
- `Papers.arxiv_2411_15565.supgTau`,
  `Papers.arxiv_2411_15565.supgTau_pos`,
  `Papers.arxiv_2411_15565.supgForm`,
  `Papers.arxiv_2411_15565.supgPrintedResidual`,
  `Papers.arxiv_2411_15565.supgPrintedResidual_ne_advectionDiffusionOp_witness`

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2411.15565v1`), Sections 2.2–2.4
and Section 3:
- `\label{eq:ModelProblem_b}`: `bubnovGalerkinForm`.
- `\label{eq:ModelProblem_b2}`, `\label{eq:optimall}`–`\label{eq:weak2}`:
  `petrovGalerkinResidualForm`, `l2OptimalTest`, `boxL2Inner_l2OptimalTest_eq`,
  `eq_l2OptimalTest_of_forall_boxL2Inner_eq`, `leastSquaresForm`,
  `petrovGalerkinResidualForm_l2OptimalTest`, `leastSquaresForm_comm`,
  `leastSquaresForm_self_nonneg`.
- Section 2.3 (`arxiv.tex` L568–591) & `\label{eq:stabilized-formulation}`:
  `boxL2Inner_laplacian_eq_neg_grad_of_eq_zero_frontier`, `stabilizedForm`,
  `boxL2Inner_combinedTest_eq_stabilizedForm`.
- `\label{eq:Eriksson_b_SUPG}`: `supgTau`, `supgTau_pos`, `supgForm`, `supgPrintedResidual`,
  `supgPrintedResidual_ne_advectionDiffusionOp_witness`.

## Formalization Notes

One discrepancy occurs in Section 2.4 (`\label{eq:Eriksson_b_SUPG}`, `arxiv.tex` L669) of
`arXiv:2411.15565v1`:
- The SUPG strong-form residual is printed as
  $R(u) = \frac{\partial u}{\partial x} + \epsilon \Delta u$ with a plus sign before
  $\epsilon \Delta u$ and without $\beta_y \frac{\partial u}{\partial y}$, opposite in diffusion
  sign to the PDE residual $\beta \cdot \nabla u - \epsilon \Delta u$ in `\label{eq:advection}` and
  `\label{eq:exact-formulation}` (`supgPrintedResidual_ne_advectionDiffusionOp_witness`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_15565

open InnerProductSpace Laplacian MeasureTheory PaperLib.Analysis Set
open scoped ContDiff Real

/-! ### 1. Box Domain `[0, L]^2` and `L^2` Inner Products -/

section BoxInnerProducts

/-- Closed square `[0, L]^2` in `EuclideanSpace ℝ (Fin 2)`. -/
def box2DClosed (L : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  PDE.euclideanBox 0 (WithLp.toLp 2 fun _ : Fin 2 ↦ L)

/-- Definitional expansion of `box2DClosed`. -/
theorem box2DClosed_def (L : ℝ) :
    box2DClosed L = PDE.euclideanBox 0 (WithLp.toLp 2 fun _ : Fin 2 ↦ L) := rfl

/-- Open square `(0, L)^2` in `EuclideanSpace ℝ (Fin 2)` as `interior (box2DClosed L)`. -/
def box2DOpen (L : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  interior (box2DClosed L)

/-- Definitional expansion of `box2DOpen`. -/
theorem box2DOpen_def (L : ℝ) : box2DOpen L = interior (box2DClosed L) := rfl

@[simp, grind =]
theorem mem_box2DClosed_iff {L : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ box2DClosed L ↔ (0 ≤ x 0 ∧ x 0 ≤ L) ∧ (0 ≤ x 1 ∧ x 1 ≤ L) := by
  simp [box2DClosed_def, PDE.mem_euclideanBox_iff, Fin.forall_fin_two]

@[simp, grind =]
theorem mem_box2DOpen_iff {L : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ box2DOpen L ↔ (0 < x 0 ∧ x 0 < L) ∧ (0 < x 1 ∧ x 1 < L) := by
  simp [box2DOpen_def, box2DClosed_def, PDE.interior_euclideanBox, Fin.forall_fin_two]

/-- Characterization of `frontier (box2DClosed L)` for `0 ≤ L`: points in `[0, L]^2` with at
least one coordinate on `{0, L}`. -/
theorem mem_frontier_box2DClosed_iff {L : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ frontier (box2DClosed L) ↔
      x ∈ box2DClosed L ∧ (x 0 = 0 ∨ x 0 = L ∨ x 1 = 0 ∨ x 1 = L) := by
  rw [box2DClosed_def, (PDE.isClosed_euclideanBox 0 _).frontier_eq,
    ← box2DClosed_def, ← box2DOpen_def]
  simp only [mem_sdiff, mem_box2DClosed_iff, mem_box2DOpen_iff]
  constructor
  · rintro ⟨⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩, hnot⟩
    refine ⟨⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩, ?_⟩
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨h00, h01, h10, h11⟩
    exact hnot ⟨⟨lt_of_le_of_ne h0l (Ne.symm h00), lt_of_le_of_ne h0u h01⟩,
      ⟨lt_of_le_of_ne h1l (Ne.symm h10), lt_of_le_of_ne h1u h11⟩⟩
  · rintro ⟨⟨h0, h1⟩, hbd⟩
    refine ⟨⟨h0, h1⟩, fun hint ↦ ?_⟩
    rcases hbd with h | h | h | h <;> linarith [hint.1.1, hint.1.2, hint.2.1, hint.2.2]

/-- Directional convection derivative
$\beta \cdot \nabla u = \beta_0 \partial_0 u + \beta_1 \partial_1 u$
on `EuclideanSpace ℝ (Fin 2)`. -/
def convectionDeriv (β : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  β 0 * PDE.partialDeriv 0 u x + β 1 * PDE.partialDeriv 1 u x

/-- Definitional expansion of `convectionDeriv`. -/
theorem convectionDeriv_def (β : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    convectionDeriv β u x =
      β 0 * PDE.partialDeriv 0 u x + β 1 * PDE.partialDeriv 1 u x := rfl

/-- Decomposition `advectionDiffusionOp ε β u x = convectionDeriv β u x - ε * Δ u x`. -/
theorem advectionDiffusionOp_eq_convectionDeriv_sub (ε : ℝ) (β : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    advectionDiffusionOp ε β u x = convectionDeriv β u x - ε * Δ u x := rfl

/-- Pointwise inner product identity `inner ℝ β (spatialGrad u x) = convectionDeriv β u x`. -/
theorem inner_spatialGrad_eq_convectionDeriv (β : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ β (PDE.spatialGrad u x) = convectionDeriv β u x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, PDE.spatialGrad_apply, convectionDeriv_def]
  ring

/-- Pointwise Cauchy–Schwarz bound `|convectionDeriv β u x| ≤ ‖β‖ * ‖spatialGrad u x‖`. -/
theorem abs_convectionDeriv_le (β : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    |convectionDeriv β u x| ≤ ‖β‖ * ‖PDE.spatialGrad u x‖ := by
  rw [← inner_spatialGrad_eq_convectionDeriv]
  exact abs_real_inner_le_norm β (PDE.spatialGrad u x)

/-- $L^2(\Omega_L)$ inner product $(u, v)_{\Omega_L} = \int_{[0, L]^2} u(x) v(x)\,dx$. -/
def boxL2Inner (L : ℝ) (u v : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ x in box2DClosed L, u x * v x

/-- Definitional expansion of `boxL2Inner`. -/
theorem boxL2Inner_def (L : ℝ) (u v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    boxL2Inner L u v = ∫ x in box2DClosed L, u x * v x := rfl

/-- Squared $L^2(\Omega_L)$ norm $\|u\|_{L^2(\Omega_L)}^2 = (u, u)_{\Omega_L}$. -/
def boxL2NormSq (L : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  boxL2Inner L u u

/-- Definitional expansion of `boxL2NormSq`. -/
theorem boxL2NormSq_def (L : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    boxL2NormSq L u = boxL2Inner L u u := rfl

/-- $H^1(\Omega_L)$ gradient inner product
$(\nabla u, \nabla v)_{\Omega_L} = \int_{[0, L]^2} \langle \nabla u(x), \nabla v(x) \rangle\,dx$. -/
def boxGradInner (L : ℝ) (u v : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ x in box2DClosed L, inner ℝ (PDE.spatialGrad u x) (PDE.spatialGrad v x)

/-- Definitional expansion of `boxGradInner`. -/
theorem boxGradInner_def (L : ℝ) (u v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    boxGradInner L u v =
      ∫ x in box2DClosed L, inner ℝ (PDE.spatialGrad u x) (PDE.spatialGrad v x) :=
  rfl

/-- Squared $H^1(\Omega_L)$ gradient seminorm $\|\nabla u\|_{L^2(\Omega_L)}^2$. -/
def boxGradNormSq (L : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  boxGradInner L u u

/-- Definitional expansion of `boxGradNormSq`. -/
theorem boxGradNormSq_def (L : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    boxGradNormSq L u = boxGradInner L u u := rfl

theorem boxL2Inner_comm (L : ℝ) (u v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    boxL2Inner L u v = boxL2Inner L v u := by
  simp only [boxL2Inner_def, mul_comm]

theorem boxL2NormSq_nonneg (L : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ boxL2NormSq L u :=
  setIntegral_nonneg (PDE.isClosed_euclideanBox 0 _).measurableSet
    fun _ _ ↦ mul_self_nonneg _

theorem boxGradNormSq_nonneg (L : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ boxGradNormSq L u :=
  setIntegral_nonneg (PDE.isClosed_euclideanBox 0 _).measurableSet
    fun _ _ ↦ real_inner_self_nonneg

private lemma disc_nonpos_of_quad_nonneg {a b c : ℝ} (hc : 0 ≤ c)
    (hq : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c) : b ^ 2 ≤ a * c := by
  by_cases hc0 : c = 0
  · subst hc0
    have hb0 : b = 0 := by
      by_contra hne
      have h1 := hq (-(a + 1) / (2 * b))
      have hcalc : a + 2 * (-(a + 1) / (2 * b)) * b + (-(a + 1) / (2 * b)) ^ 2 * 0 = -1 := by
        field_simp [hne]
        ring
      linarith
    simp [hb0]
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have h1 := hq (-b / c)
    have hcalc : a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = (a * c - b ^ 2) / c := by
      field_simp [hc0]
      ring
    rw [hcalc, div_nonneg_iff] at h1
    rcases h1 with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-- Cauchy–Schwarz inequality `(boxL2Inner L u v) ^ 2 ≤ boxL2NormSq L u * boxL2NormSq L v` for
continuous functions on `[0, L]^2`. -/
theorem boxL2Inner_sq_le {L : ℝ} {u v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContinuousOn u (box2DClosed L)) (hv : ContinuousOn v (box2DClosed L)) :
    (boxL2Inner L u v) ^ 2 ≤ boxL2NormSq L u * boxL2NormSq L v := by
  have hcomp := PDE.isCompact_euclideanBox 0 (WithLp.toLp 2 fun _ : Fin 2 ↦ L)
  have hiu : IntegrableOn (fun x ↦ u x * u x) (box2DClosed L) volume :=
    (hu.mul hu).integrableOn_compact hcomp
  have hiv : IntegrableOn (fun x ↦ v x * v x) (box2DClosed L) volume :=
    (hv.mul hv).integrableOn_compact hcomp
  have hiuv : IntegrableOn (fun x ↦ u x * v x) (box2DClosed L) volume :=
    (hu.mul hv).integrableOn_compact hcomp
  refine disc_nonpos_of_quad_nonneg (boxL2NormSq_nonneg L v) fun t ↦ ?_
  have hnn : 0 ≤ boxL2NormSq L (fun x ↦ u x + t * v x) := boxL2NormSq_nonneg L _
  have hexp : boxL2NormSq L (fun x ↦ u x + t * v x) =
      boxL2NormSq L u + 2 * t * boxL2Inner L u v + t ^ 2 * boxL2NormSq L v := by
    simp only [boxL2NormSq_def, boxL2Inner_def]
    have hpt : ∀ x, (u x + t * v x) * (u x + t * v x) =
        u x * u x + (2 * t * (u x * v x) + t ^ 2 * (v x * v x)) := fun x ↦ by ring
    have hi2 : IntegrableOn (fun x ↦ 2 * t * (u x * v x) + t ^ 2 * (v x * v x))
        (box2DClosed L) volume :=
      (hiuv.const_mul (2 * t)).add (hiv.const_mul (t ^ 2))
    simp_rw [hpt]
    rw [integral_add hiu hi2, integral_add (hiuv.const_mul (2 * t)) (hiv.const_mul (t ^ 2)),
      integral_const_mul, integral_const_mul]
    ring
  linarith

/-- Cauchy–Schwarz inequality `(boxGradInner L u v) ^ 2 ≤ boxGradNormSq L u * boxGradNormSq L v`
for functions with continuous spatial gradients on `[0, L]^2`. -/
theorem boxGradInner_sq_le {L : ℝ} {u v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContinuousOn (PDE.spatialGrad u) (box2DClosed L))
    (hv : ContinuousOn (PDE.spatialGrad v) (box2DClosed L)) :
    (boxGradInner L u v) ^ 2 ≤ boxGradNormSq L u * boxGradNormSq L v := by
  have hcomp := PDE.isCompact_euclideanBox 0 (WithLp.toLp 2 fun _ : Fin 2 ↦ L)
  have hiu : IntegrableOn (fun x ↦ inner ℝ (PDE.spatialGrad u x)
      (PDE.spatialGrad u x)) (box2DClosed L) volume :=
    (hu.inner hu).integrableOn_compact hcomp
  have hiv : IntegrableOn (fun x ↦ inner ℝ (PDE.spatialGrad v x)
      (PDE.spatialGrad v x)) (box2DClosed L) volume :=
    (hv.inner hv).integrableOn_compact hcomp
  have hiuv : IntegrableOn (fun x ↦ inner ℝ (PDE.spatialGrad u x)
      (PDE.spatialGrad v x)) (box2DClosed L) volume :=
    (hu.inner hv).integrableOn_compact hcomp
  refine disc_nonpos_of_quad_nonneg (boxGradNormSq_nonneg L v) fun t ↦ ?_
  have hnn : 0 ≤ ∫ x in box2DClosed L,
      inner ℝ (PDE.spatialGrad u x + t • PDE.spatialGrad v x)
        (PDE.spatialGrad u x + t • PDE.spatialGrad v x) :=
    setIntegral_nonneg (PDE.isClosed_euclideanBox 0 _).measurableSet
      fun _ _ ↦ real_inner_self_nonneg
  have hexp : ∫ x in box2DClosed L,
      inner ℝ (PDE.spatialGrad u x + t • PDE.spatialGrad v x)
        (PDE.spatialGrad u x + t • PDE.spatialGrad v x) =
      boxGradNormSq L u + 2 * t * boxGradInner L u v + t ^ 2 * boxGradNormSq L v := by
    simp only [boxGradNormSq_def, boxGradInner_def]
    have hpt : ∀ x,
        inner ℝ (PDE.spatialGrad u x + t • PDE.spatialGrad v x)
          (PDE.spatialGrad u x + t • PDE.spatialGrad v x) =
        inner ℝ (PDE.spatialGrad u x) (PDE.spatialGrad u x) +
          (2 * t * inner ℝ (PDE.spatialGrad u x) (PDE.spatialGrad v x) +
            t ^ 2 * inner ℝ (PDE.spatialGrad v x)
              (PDE.spatialGrad v x)) := by
      intro x
      rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, real_inner_comm (PDE.spatialGrad v x)]
      simp only [starRingEnd_apply, star_trivial]
      ring
    have hi2 : IntegrableOn (fun x ↦
        2 * t * inner ℝ (PDE.spatialGrad u x) (PDE.spatialGrad v x) +
          t ^ 2 * inner ℝ (PDE.spatialGrad v x) (PDE.spatialGrad v x))
        (box2DClosed L) volume :=
      (hiuv.const_mul (2 * t)).add (hiv.const_mul (t ^ 2))
    simp_rw [hpt]
    rw [integral_add hiu hi2, integral_add (hiuv.const_mul (2 * t)) (hiv.const_mul (t ^ 2)),
      integral_const_mul, integral_const_mul]
    ring
  linarith

end BoxInnerProducts

/-! ### 2. Bubnov–Galerkin, `L^2`-Optimal Testing, and Least-Squares Formulations -/

section OptimalTestingAndLeastSquares

/-- Standard Bubnov–Galerkin bilinear form on $\Omega_L = (0, L)^2$:
$b_{\mathrm{BG}}(u, v) = (\beta \cdot \nabla u, v)_{\Omega_L} +
\varepsilon (\nabla u, \nabla v)_{\Omega_L}$. -/
def bubnovGalerkinForm (ε : ℝ) (β : EuclideanSpace ℝ (Fin 2)) (L : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  boxL2Inner L (convectionDeriv β u) v + ε * boxGradInner L u v

/-- Definitional expansion of `bubnovGalerkinForm`. -/
theorem bubnovGalerkinForm_def (ε : ℝ) (β : EuclideanSpace ℝ (Fin 2)) (L : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    bubnovGalerkinForm ε β L u v =
      boxL2Inner L (convectionDeriv β u) v + ε * boxGradInner L u v := rfl

/-- Petrov–Galerkin residual bilinear form on $\Omega_L = (0, L)^2$:
$B(u, v) = (L_{\varepsilon,\beta} u, v)_{\Omega_L}$. -/
def petrovGalerkinResidualForm (ε : ℝ) (β : EuclideanSpace ℝ (Fin 2)) (L : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  boxL2Inner L (advectionDiffusionOp ε β u) v

/-- Definitional expansion of `petrovGalerkinResidualForm`. -/
theorem petrovGalerkinResidualForm_def (ε : ℝ) (β : EuclideanSpace ℝ (Fin 2)) (L : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    petrovGalerkinResidualForm ε β L u v = boxL2Inner L (advectionDiffusionOp ε β u) v := rfl

/-- Explicit $L_2$-optimal test function $\hat{u} = L_{\varepsilon,\beta} u$. -/
def l2OptimalTest (ε : ℝ) (β : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  advectionDiffusionOp ε β u x

/-- Definitional expansion of `l2OptimalTest`. -/
theorem l2OptimalTest_def (ε : ℝ) (β : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    l2OptimalTest ε β u = advectionDiffusionOp ε β u := rfl

/-- `l2OptimalTest ε β u` satisfies the $L_2$ Riesz variational problem `\label{eq:optimall}`:
$(\hat{u}, \psi)_{\Omega_L} = B(u, \psi)$ for every $\psi$. -/
theorem boxL2Inner_l2OptimalTest_eq (ε : ℝ) (β : EuclideanSpace ℝ (Fin 2)) (L : ℝ)
    (u ψ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    boxL2Inner L (l2OptimalTest ε β u) ψ = petrovGalerkinResidualForm ε β L u ψ := rfl

/-- **Uniqueness of the $L_2$-optimal test function (`\label{eq:l2}` / Fundamental Lemma)**:
on $\Omega_L = (0, L)^2$ with `0 < L`, if `w` is continuous on `[0, L]^2`,
`advectionDiffusionOp ε β u` is continuous on `[0, L]^2`, and $(w, \psi)_{\Omega_L} = B(u, \psi)$
for all continuous $\psi$ on `[0, L]^2`, then `w x = l2OptimalTest ε β u x` everywhere on
`[0, L]^2`. -/
theorem eq_l2OptimalTest_of_forall_boxL2Inner_eq {ε L : ℝ} (hL : 0 < L)
    {β : EuclideanSpace ℝ (Fin 2)} {u w : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw : ContinuousOn w (box2DClosed L))
    (hLu : ContinuousOn (advectionDiffusionOp ε β u) (box2DClosed L))
    (hriesz : ∀ ψ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContinuousOn ψ (box2DClosed L) → boxL2Inner L w ψ = petrovGalerkinResidualForm ε β L u ψ) :
    ∀ x ∈ box2DClosed L, w x = l2OptimalTest ε β u x := by
  let d : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ w x - l2OptimalTest ε β u x
  have hd_cont : ContinuousOn d (box2DClosed L) := hw.sub hLu
  have hd_sq_cont : ContinuousOn (fun x ↦ d x ^ 2) (box2DClosed L) := hd_cont.pow 2
  have hcomp := PDE.isCompact_euclideanBox 0 (WithLp.toLp 2 fun _ : Fin 2 ↦ L)
  have hint_w : IntegrableOn (fun x ↦ w x * d x) (box2DClosed L) volume :=
    (hw.mul hd_cont).integrableOn_compact hcomp
  have hint_Lu : IntegrableOn (fun x ↦ l2OptimalTest ε β u x * d x) (box2DClosed L) volume :=
    (hLu.mul hd_cont).integrableOn_compact hcomp
  have hd_int_zero : ∫ x in box2DClosed L, d x ^ 2 = 0 := by
    have hpt : ∀ x, d x ^ 2 = w x * d x - l2OptimalTest ε β u x * d x := fun x ↦ by dsimp [d]; ring
    simp_rw [hpt]
    rw [integral_sub hint_w hint_Lu]
    exact sub_eq_zero.mpr (hriesz d hd_cont)
  have hae_zero : ∀ᵐ x ∂(volume.restrict (box2DClosed L)), d x ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hd_sq_cont.integrableOn_compact hcomp)).mp hd_int_zero
  have hd_open_zero : ∀ x ∈ box2DOpen L, d x = 0 := by
    intro x hx
    by_contra hne
    have hpos : 0 < d x ^ 2 := sq_pos_of_ne_zero hne
    have hnhds_box : box2DClosed L ∈ nhds x :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem
      ((hd_sq_cont.continuousAt hnhds_box).preimage_mem_nhds (Ioi_mem_nhds hpos))
      (isOpen_interior.mem_nhds hx)
    have hnull : volume.restrict (box2DClosed L) {y | d y ^ 2 ≠ 0} = 0 := ae_iff.mp hae_zero
    have hnull' : volume ({y | d y ^ 2 ≠ 0} ∩ box2DClosed L) = 0 := by
      have hle : volume ({y | d y ^ 2 ≠ 0} ∩ box2DClosed L) ≤
          volume.restrict (box2DClosed L) {y | d y ^ 2 ≠ 0} := by
        rw [box2DClosed_def,
          Measure.restrict_apply' (PDE.isClosed_euclideanBox 0 _).measurableSet]
      exact le_antisymm (hle.trans hnull.le) bot_le
    have hsub : Metric.ball x r ⊆ {y | d y ^ 2 ≠ 0} ∩ box2DClosed L :=
      fun y hy ↦ ⟨ne_of_gt (Set.mem_Ioi.mp (hball hy).1), interior_subset (hball hy).2⟩
    exact (Metric.measure_ball_pos volume x hr).ne' (measure_mono_null hsub hnull')
  have hhab : ∀ i : Fin 2, (0 : EuclideanSpace ℝ (Fin 2)) i < (WithLp.toLp 2 fun _ : Fin 2 ↦ L) i :=
    fun _ ↦ hL
  have hcl_eq : closure (box2DOpen L) = box2DClosed L := by
    rw [box2DOpen_def, box2DClosed_def, PDE.closure_interior_euclideanBox hhab]
  intro x hx
  have hx_cl : x ∈ closure (box2DOpen L) := hcl_eq.symm ▸ hx
  have hzero : d x = 0 := by
    have h_within : ContinuousWithinAt d (box2DOpen L) x :=
      (hd_cont x hx).mono interior_subset
    have h_eqOn : Set.EqOn d (fun _ ↦ (0 : ℝ)) (box2DOpen L) := fun y hy ↦ hd_open_zero y hy
    have h_zero_cont : ContinuousWithinAt (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ))
        (box2DOpen L) x := continuousWithinAt_const
    have : Filter.NeBot (nhdsWithin x (box2DOpen L)) := mem_closure_iff_nhdsWithin_neBot.mp hx_cl
    exact tendsto_nhds_unique h_within (h_zero_cont.congr' h_eqOn.symm.eventuallyEq_nhdsWithin)
  exact sub_eq_zero.mp hzero

/-- Symmetric least-squares bilinear form:
$B_{\mathrm{LS}}(u, v) = (L_{\varepsilon,\beta} u, L_{\varepsilon,\beta} v)_{\Omega_L}$. -/
def leastSquaresForm (ε : ℝ) (β : EuclideanSpace ℝ (Fin 2)) (L : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  boxL2Inner L (advectionDiffusionOp ε β u) (advectionDiffusionOp ε β v)

/-- Definitional expansion of `leastSquaresForm`. -/
theorem leastSquaresForm_def (ε : ℝ) (β : EuclideanSpace ℝ (Fin 2)) (L : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    leastSquaresForm ε β L u v =
      boxL2Inner L (advectionDiffusionOp ε β u) (advectionDiffusionOp ε β v) := rfl

/-- Evaluating `petrovGalerkinResidualForm` against the $L_2$-optimal test function
`l2OptimalTest ε β v` recovers `leastSquaresForm ε β L u v`. -/
theorem petrovGalerkinResidualForm_l2OptimalTest (ε : ℝ) (β : EuclideanSpace ℝ (Fin 2)) (L : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    petrovGalerkinResidualForm ε β L u (l2OptimalTest ε β v) = leastSquaresForm ε β L u v := rfl

theorem leastSquaresForm_comm (ε : ℝ) (β : EuclideanSpace ℝ (Fin 2)) (L : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    leastSquaresForm ε β L u v = leastSquaresForm ε β L v u :=
  boxL2Inner_comm L _ _

theorem leastSquaresForm_self_nonneg (ε : ℝ) (β : EuclideanSpace ℝ (Fin 2)) (L : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ leastSquaresForm ε β L v v :=
  boxL2NormSq_nonneg L _

end OptimalTestingAndLeastSquares

/-! ### 3. Galerkin/Least-Squares Combined Test Derivation and SUPG Formulation -/

section CombinedGalerkinLeastSquaresAndSUPG

/-- Stabilized Galerkin/least-squares bilinear form:
$b(u, v) = \frac{1}{h}\left(\varepsilon (\nabla u, \nabla v)_{\Omega_L} +
(\beta \cdot \nabla u, v)_{\Omega_L}\right) +
(-\varepsilon \Delta u + \beta \cdot \nabla u,
-\varepsilon \Delta v + \beta \cdot \nabla v)_{\Omega_L}$. -/
def stabilizedForm (ε : ℝ) (β : EuclideanSpace ℝ (Fin 2)) (L h : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  (1 / h) * (ε * boxGradInner L u v + boxL2Inner L (convectionDeriv β u) v) +
    boxL2Inner L (advectionDiffusionOp ε β u) (advectionDiffusionOp ε β v)

/-- Definitional expansion of `stabilizedForm`. -/
theorem stabilizedForm_def (ε : ℝ) (β : EuclideanSpace ℝ (Fin 2)) (L h : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    stabilizedForm ε β L h u v =
      (1 / h) * (ε * boxGradInner L u v + boxL2Inner L (convectionDeriv β u) v) +
        boxL2Inner L (advectionDiffusionOp ε β u) (advectionDiffusionOp ε β v) := rfl

/-- **Box Green's first identity on `[0, L]^2`**: if `0 ≤ L`, `u` is `C^2`, `v` is `C^1`, and `v`
vanishes on `frontier (box2DClosed L)`, then
$\int_{[0, L]^2} (-\varepsilon \Delta u) v\,dx =
\varepsilon \int_{[0, L]^2} \langle \nabla u, \nabla v \rangle\,dx$. -/
theorem boxL2Inner_laplacian_eq_neg_grad_of_eq_zero_frontier {ε L : ℝ} (hL : 0 ≤ L)
    {u v : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v)
    (hv_bdy : ∀ x ∈ frontier (box2DClosed L), v x = 0) :
    boxL2Inner L (fun x ↦ -(ε * Δ u x)) v = ε * boxGradInner L u v := by
  let bL : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ : Fin 2 ↦ L
  have hle : ∀ i : Fin 2, (0 : EuclideanSpace ℝ (Fin 2)) i ≤ bL i := fun _ ↦ hL
  let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun y ↦ (ε * v y) • PDE.spatialGrad u y
  have hgrad_u_cd : ContDiff ℝ 1 (PDE.spatialGrad u) := by
    have hEq : PDE.spatialGrad u =
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap) ∘
          fderiv ℝ u := funext fun y ↦ PDE.spatialGrad_eq_gradient u y
    rw [hEq]
    exact ((InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap.contDiff).comp
        (hu.fderiv_right (m := 1) (by norm_num))
  have hφ_cd : ContDiff ℝ 1 φ := ((contDiff_const (c := ε)).mul hv).smul hgrad_u_cd
  have hdiv_cd : ContDiff ℝ 0 (PDE.spatialDiv φ) := by
    have hEq : PDE.spatialDiv φ =
        fun x ↦ ∑ i : Fin 2, PDE.partialDeriv i (fun y ↦ φ y i) x := rfl
    rw [hEq]
    exact ContDiff.sum fun i _ ↦
      PDE.ContDiff.partialDeriv ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hφ_cd)
        (m := 0) (by norm_num) i
  have hGG : ∫ x in box2DClosed L, PDE.spatialDiv φ x = 0 :=
    PDE.integral_spatialDiv_euclideanBox_eq_zero_of_eq_zero_frontier hle
      hφ_cd.continuous.continuousOn
      (hφ_cd.differentiable one_ne_zero).differentiableOn
      (hdiv_cd.continuous.continuousOn.integrableOn_compact
        (PDE.isCompact_euclideanBox 0 bL))
      fun x hx ↦ by simp [φ, hv_bdy x hx]
  have hpt : ∀ x, PDE.spatialDiv φ x =
      ε * inner ℝ (PDE.spatialGrad u x) (PDE.spatialGrad v x) +
        ε * v x * Δ u x := by
    intro x
    have hdiv_smul := PDE.spatialDiv_smul
      ((hv.differentiable one_ne_zero x).const_mul ε)
      ((hgrad_u_cd.differentiable one_ne_zero) x)
    rw [hdiv_smul, PDE.spatialDiv_spatialGrad hu.contDiffAt]
    have hgrad_mul : PDE.spatialGrad (fun y ↦ ε * v y) x =
        ε • PDE.spatialGrad v x := by
      ext i
      simp only [PDE.spatialGrad_apply, PiLp.smul_apply, smul_eq_mul,
        PDE.partialDeriv_apply]
      rw [fderiv_const_mul (hv.differentiable one_ne_zero x)]
      simp
    rw [hgrad_mul, real_inner_smul_left, real_inner_comm]
  have hcomp := PDE.isCompact_euclideanBox 0 bL
  have hgrad_v_cont : Continuous (PDE.spatialGrad v) := by
    have hEq : PDE.spatialGrad v =
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap) ∘
          fderiv ℝ v := funext fun y ↦ PDE.spatialGrad_eq_gradient v y
    rw [hEq]
    exact ((InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap.continuous).comp
        (hv.continuous_fderiv one_ne_zero)
  have hlap_cont : Continuous (Δ u) := by
    have hEq : Δ u = fun y ↦ PDE.partialDeriv 0 (PDE.partialDeriv 0 u) y +
        PDE.partialDeriv 1 (PDE.partialDeriv 1 u) y := funext fun y ↦ by
      rw [PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt hu.contDiffAt, Fin.sum_univ_two]
    rw [hEq]
    exact (PDE.ContDiff.partialDeriv (PDE.ContDiff.partialDeriv hu (m := 1) (by norm_num) 0)
      (m := 0) (by norm_num) 0 |>.continuous).add
      (PDE.ContDiff.partialDeriv (PDE.ContDiff.partialDeriv hu (m := 1) (by norm_num) 1)
      (m := 0) (by norm_num) 1 |>.continuous)
  have hi1 : IntegrableOn (fun x ↦ ε * inner ℝ (PDE.spatialGrad u x)
      (PDE.spatialGrad v x)) (box2DClosed L) volume :=
    (continuous_const.mul
      (hgrad_u_cd.continuous.inner hgrad_v_cont)).continuousOn.integrableOn_compact hcomp
  have hi2 : IntegrableOn (fun x ↦ ε * v x * Δ u x) (box2DClosed L) volume :=
    (((continuous_const.mul hv.continuous).mul hlap_cont).continuousOn).integrableOn_compact hcomp
  simp_rw [hpt] at hGG
  rw [integral_add hi1 hi2] at hGG
  simp only [boxL2Inner_def, boxGradInner_def, ← integral_const_mul]
  have hpt2 : ∀ x, -(ε * Δ u x) * v x = -(ε * v x * Δ u x) := fun x ↦ by ring
  simp_rw [hpt2, integral_neg]
  linarith

/-- **Section 2.3 derivation of `stabilizedForm`**: testing the strong-form operator
$L_{\varepsilon,\beta} u$ against the combined test function $w_h = \hat{v}_h + \frac{1}{h} v_h$
(with $\hat{v}_h = L_{\varepsilon,\beta} v_h$ and $v_h|_{\partial\Omega_L} = 0$) and integrating
the diffusion term by parts yields `stabilizedForm ε β L h u v`. -/
theorem boxL2Inner_combinedTest_eq_stabilizedForm {ε L : ℝ} (hL : 0 ≤ L)
    (β : EuclideanSpace ℝ (Fin 2)) (h : ℝ)
    {u v : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hv_bdy : ∀ x ∈ frontier (box2DClosed L), v x = 0) :
    boxL2Inner L (advectionDiffusionOp ε β u)
        (fun x ↦ l2OptimalTest ε β v x + (1 / h) * v x) =
      stabilizedForm ε β L h u v := by
  let bL : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ : Fin 2 ↦ L
  have hcomp := PDE.isCompact_euclideanBox 0 bL
  have hcont_op : ∀ {w : EuclideanSpace ℝ (Fin 2) → ℝ}, ContDiff ℝ 2 w →
      Continuous (advectionDiffusionOp ε β w) := by
    intro w hw
    have hpd0 : Continuous (PDE.partialDeriv 0 w) :=
      (hw.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hpd1 : Continuous (PDE.partialDeriv 1 w) :=
      (hw.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hlap : Continuous (Δ w) := by
      have hEq : Δ w = fun y ↦ PDE.partialDeriv 0 (PDE.partialDeriv 0 w) y +
          PDE.partialDeriv 1 (PDE.partialDeriv 1 w) y := funext fun y ↦ by
        rw [PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt hw.contDiffAt, Fin.sum_univ_two]
      rw [hEq]
      exact (PDE.ContDiff.partialDeriv (PDE.ContDiff.partialDeriv hw (m := 1) (by norm_num) 0)
        (m := 0) (by norm_num) 0 |>.continuous).add
        (PDE.ContDiff.partialDeriv (PDE.ContDiff.partialDeriv hw (m := 1) (by norm_num) 1)
        (m := 0) (by norm_num) 1 |>.continuous)
    exact ((continuous_const.mul hpd0).add (continuous_const.mul hpd1)).sub
      (continuous_const.mul hlap)
  have hLu_cont : Continuous (advectionDiffusionOp ε β u) := hcont_op hu
  have hLv_cont : Continuous (l2OptimalTest ε β v) := hcont_op hv
  have hi_LS : IntegrableOn (fun x ↦ advectionDiffusionOp ε β u x * l2OptimalTest ε β v x)
      (box2DClosed L) volume :=
    (hLu_cont.mul hLv_cont).continuousOn.integrableOn_compact hcomp
  have hi_v : IntegrableOn (fun x ↦ advectionDiffusionOp ε β u x * v x)
      (box2DClosed L) volume :=
    (hLu_cont.mul hv.continuous).continuousOn.integrableOn_compact hcomp
  have hsplit1 : boxL2Inner L (advectionDiffusionOp ε β u)
      (fun x ↦ l2OptimalTest ε β v x + (1 / h) * v x) =
      boxL2Inner L (advectionDiffusionOp ε β u) (l2OptimalTest ε β v) +
        (1 / h) * boxL2Inner L (advectionDiffusionOp ε β u) v := by
    simp only [boxL2Inner_def]
    have hpt : ∀ x, advectionDiffusionOp ε β u x * (l2OptimalTest ε β v x + (1 / h) * v x) =
        advectionDiffusionOp ε β u x * l2OptimalTest ε β v x +
          (1 / h) * (advectionDiffusionOp ε β u x * v x) := fun x ↦ by ring
    simp_rw [hpt]
    rw [integral_add hi_LS (hi_v.const_mul (1 / h)), integral_const_mul]
  have hconv_cont : Continuous (convectionDeriv β u) :=
    (continuous_const.mul ((hu.continuous_fderiv (by norm_num)).clm_apply continuous_const)).add
      (continuous_const.mul ((hu.continuous_fderiv (by norm_num)).clm_apply continuous_const))
  have hlap_u_cont : Continuous (Δ u) := by
    have hEq : Δ u = fun y ↦ PDE.partialDeriv 0 (PDE.partialDeriv 0 u) y +
        PDE.partialDeriv 1 (PDE.partialDeriv 1 u) y := funext fun y ↦ by
      rw [PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt hu.contDiffAt, Fin.sum_univ_two]
    rw [hEq]
    exact (PDE.ContDiff.partialDeriv (PDE.ContDiff.partialDeriv hu (m := 1) (by norm_num) 0)
      (m := 0) (by norm_num) 0 |>.continuous).add
      (PDE.ContDiff.partialDeriv (PDE.ContDiff.partialDeriv hu (m := 1) (by norm_num) 1)
      (m := 0) (by norm_num) 1 |>.continuous)
  have hi_conv : IntegrableOn (fun x ↦ convectionDeriv β u x * v x) (box2DClosed L) volume :=
    (hconv_cont.mul hv.continuous).continuousOn.integrableOn_compact hcomp
  have hi_lap : IntegrableOn (fun x ↦ -(ε * Δ u x) * v x) (box2DClosed L) volume :=
    (((continuous_const.mul hlap_u_cont).neg.mul hv.continuous).continuousOn).integrableOn_compact
      hcomp
  have hsplit2 : boxL2Inner L (advectionDiffusionOp ε β u) v =
      boxL2Inner L (convectionDeriv β u) v + boxL2Inner L (fun x ↦ -(ε * Δ u x)) v := by
    simp only [boxL2Inner_def]
    have hpt : ∀ x, advectionDiffusionOp ε β u x * v x =
        convectionDeriv β u x * v x + -(ε * Δ u x) * v x := fun x ↦ by
      rw [advectionDiffusionOp_eq_convectionDeriv_sub]; ring
    simp_rw [hpt]
    rw [integral_add hi_conv hi_lap]
  rw [hsplit1, hsplit2,
    boxL2Inner_laplacian_eq_neg_grad_of_eq_zero_frontier hL hu (hv.of_le (by norm_num)) hv_bdy,
    stabilizedForm_def, l2OptimalTest_def]
  ring

/-- SUPG stabilization parameter (`\label{eq:Eriksson_b_SUPG}`, `arxiv.tex` L669–670):
$\tau = \left(\left(\frac{\beta_0}{h_x} + \frac{\beta_1}{h_y}\right) +
\frac{3\varepsilon}{h_x^2 + h_y^2}\right)^{-1}$. -/
def supgTau (ε : ℝ) (β : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ) : ℝ :=
  ((β 0 / hx + β 1 / hy) + 3 * ε / (hx ^ 2 + hy ^ 2))⁻¹

/-- Definitional expansion of `supgTau`. -/
theorem supgTau_def (ε : ℝ) (β : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ) :
    supgTau ε β hx hy = ((β 0 / hx + β 1 / hy) + 3 * ε / (hx ^ 2 + hy ^ 2))⁻¹ := rfl

/-- Positivity of `supgTau` when `0 < ε`, `0 < hx`, `0 < hy`, `0 ≤ β 0`, and `0 ≤ β 1`. -/
theorem supgTau_pos {ε hx hy : ℝ} (hε : 0 < ε) (hhx : 0 < hx) (hhy : 0 < hy)
    {β : EuclideanSpace ℝ (Fin 2)} (hb0 : 0 ≤ β 0) (hb1 : 0 ≤ β 1) :
    0 < supgTau ε β hx hy := by
  rw [supgTau_def, inv_pos]
  have h1 : 0 ≤ β 0 / hx := div_nonneg hb0 hhx.le
  have h2 : 0 ≤ β 1 / hy := div_nonneg hb1 hhy.le
  have h3 : 0 < 3 * ε / (hx ^ 2 + hy ^ 2) := div_pos (by positivity) (by positivity)
  linarith

/-- Streamline-Upwind Petrov–Galerkin (SUPG) bilinear form:
$B_{\mathrm{SUPG}}(u, v) = b_{\mathrm{BG}}(u, v) +
(L_{\varepsilon,\beta} u, \tau \beta \cdot \nabla v)_{\Omega_L}$. -/
def supgForm (ε : ℝ) (β : EuclideanSpace ℝ (Fin 2)) (L hx hy : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  bubnovGalerkinForm ε β L u v +
    boxL2Inner L (advectionDiffusionOp ε β u) (fun x ↦ supgTau ε β hx hy * convectionDeriv β v x)

/-- Definitional expansion of `supgForm`. -/
theorem supgForm_def (ε : ℝ) (β : EuclideanSpace ℝ (Fin 2)) (L hx hy : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    supgForm ε β L hx hy u v =
      bubnovGalerkinForm ε β L u v +
        boxL2Inner L (advectionDiffusionOp ε β u)
          (fun x ↦ supgTau ε β hx hy * convectionDeriv β v x) := rfl

/-- Literally printed SUPG residual formula
$R(u) = \frac{\partial u}{\partial x} + \varepsilon \Delta u$
in `arxiv.tex` L669, which omits $\beta_y \partial_y u$ and prints $+\varepsilon \Delta u$ instead
of $-\varepsilon \Delta u$. -/
def supgPrintedResidual (ε : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  PDE.partialDeriv 0 u x + ε * Δ u x

/-- Witness showing that for any `ε : ℝ`, `β = (1, 0)`, and $u(x_0, x_1) = x_0^2$, the PDE residual
is `advectionDiffusionOp ε β u (0, 0) = -2ε`, whereas the literally printed SUPG residual
`supgPrintedResidual ε u (0, 0)` equals `+2ε`. -/
theorem supgPrintedResidual_ne_advectionDiffusionOp_witness (ε : ℝ) :
    let β : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (y 0) ^ 2
    let x : EuclideanSpace ℝ (Fin 2) := 0
    advectionDiffusionOp ε β u x = -(2 * ε) ∧ supgPrintedResidual ε u x = 2 * ε := by
  intro β u x
  have hu_eq : u = fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2 * (1 : ℝ) := by
    ext y; ring
  have hf : ContDiff ℝ 2 (fun t : ℝ ↦ t ^ 2) := (contDiff_id.pow 2)
  have hg : ContDiff ℝ 2 (fun _ : ℝ ↦ (1 : ℝ)) := contDiff_const
  have hd1 : deriv (fun t : ℝ ↦ t ^ 2) 0 = 0 := by
    have h := (hasDerivAt_pow 2 (0 : ℝ)).deriv
    simp
  have hpd0 : PDE.partialDeriv 0 u x = 0 := by
    rw [hu_eq, (partialDeriv_prod_separable (hf.differentiable (by norm_num))
      (hg.differentiable (by norm_num)) x).1]
    simp [x, hd1]
  have hpd1 : PDE.partialDeriv 1 u x = 0 := by
    rw [hu_eq, (partialDeriv_prod_separable (hf.differentiable (by norm_num))
      (hg.differentiable (by norm_num)) x).2]
    simp
  have hlap : Δ u x = 2 := by
    have hu_cd : ContDiff ℝ 2 u :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff).pow 2
    rw [PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt hu_cd.contDiffAt, Fin.sum_univ_two]
    have hp0 : PDE.partialDeriv 0 u = fun y ↦ 2 * y 0 := funext fun y ↦ by
      rw [hu_eq, (partialDeriv_prod_separable (hf.differentiable (by norm_num))
        (hg.differentiable (by norm_num)) y).1]
      have hty : deriv (fun t : ℝ ↦ t ^ 2) (y 0) = 2 * y 0 := by
        have h := (hasDerivAt_pow 2 (y 0)).deriv
        simp
      simp [hty]
    have hp1 : PDE.partialDeriv 1 u = fun _ ↦ (0 : ℝ) := funext fun y ↦ by
      rw [hu_eq, (partialDeriv_prod_separable (hf.differentiable (by norm_num))
        (hg.differentiable (by norm_num)) y).2]
      simp
    rw [hp0, hp1]
    have h00 : PDE.partialDeriv 0 (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * y 0) x = 2 := by
      have hlin : Differentiable ℝ (fun t : ℝ ↦ 2 * t) := differentiable_id.const_mul 2
      have hconst : Differentiable ℝ (fun _ : ℝ ↦ (1 : ℝ)) := differentiable_const 1
      have hsep := (partialDeriv_prod_separable hlin hconst x).1
      have heq0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * y 0) =
          fun y ↦ (2 * y 0) * (1 : ℝ) := by ext y; ring
      rw [heq0, hsep]
      have h2 : deriv (fun t : ℝ ↦ 2 * t) 0 = 2 := by
        have h := ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).deriv
        simp
      simp [x, h2]
    have h11 : PDE.partialDeriv 1 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) x = 0 := by
      simp
    rw [h00, h11, add_zero]
  refine ⟨?_, ?_⟩
  · rw [advectionDiffusionOp_def, hpd0, hpd1, hlap]
    simp [β]; ring
  · rw [supgPrintedResidual, hpd0, hlap]
    ring

end CombinedGalerkinLeastSquaresAndSUPG

end Papers.arxiv_2411_15565

end
