module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arunima Bhattacharya, Micah Warren, Daniel
   Weser, "A Liouville type theorem for ancient Lagrangian mean curvature flows",
   arXiv:2407.12733, https://arxiv.org/abs/2407.12733, DOI:
   https://doi.org/10.1080/03605302.2024.2439351. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.CurvatureFlow.LagrangianPotentialRigidity
public import Papers.arxiv_2407_12733.GradientBound

import Mathlib.Data.EReal.Operations
import Mathlib.Order.LiminfLimsup

/-!
# Parabolic Blowdown, Antiquity Growth Extraction, and Stationary Quadratic Rigidity

This module formalizes the parabolic blowdown scaling, antiquity quadratic growth extraction, and
stationary quadratic rigidity steps of Section 5 (*Proof of the Liouville Theorem*) of Arunima
Bhattacharya, Micah Warren, and Daniel Weser, *A Liouville type theorem for ancient Lagrangian
mean curvature flows* (`arxiv.tex`, lines 173–185 and 599–640),
proved under standard Lean axioms:

1. **Parabolic blowdown and forward-cylinder shifted blowdown** (`lagrangianBlowdown`,
   `lagrangianShiftedBlowdown`): for any space-time center $(t_0, x_0)$ and scale $\lambda > 0$,
   the parabolic rescaling
   $$\tilde{u}_\lambda(t, x) = \lambda^{-2} u(t_0 + \lambda^2 t, x_0 + \lambda x)$$
   and its forward-cylinder shift $\hat{u}_\lambda(s, y) = \tilde{u}_\lambda(s - \frac{1}{n}, y)$
   preserve joint $C^\infty$ smoothness, spatial convexity, positive semidefiniteness of the
   spatial Hessian, the spatial Hessian matrix up to affine re-centering (with
   $D^2_y \hat{u}_\lambda(\frac{1}{n}, 0) = D^2_x u(t_0, x_0)$), and the potential Lagrangian
   mean curvature flow $\partial_t \tilde{u}_\lambda = \Theta(D^2_x \tilde{u}_\lambda) - \Theta_0$,
   together with the ball supremum comparison `lagrangianBlowdown_sup_ball_le`.
2. **Antiquity `EReal` `limsup` extraction and explicit blowdown scale**
   (`exists_quadratic_bound_of_antiquity_limsup`, `exists_scale_shiftedBlowdown_abs_le_one`):
   converting the `EReal`-valued `Filter.atBot` `limsup` quadratic growth hypothesis into a
   uniform past-time bound $|u(t, z)| \le \theta (\lVert z \rVert^2 + R_0)$ for $t \le T_1$, and
   choosing an explicit scale $\lambda > 0$ normalizing $|\hat{u}_\lambda(0, y)| \le 1$ on
   $B_{6\sqrt{n}+1}(0)$.
3. **Stationary quadratic rigidity** (`quadratic_polynomial_of_ancient_hessian_bound`,
   `quadratic_polynomial_of_ancient_hessian_bound_and_limsup`): combining
   `CurvatureFlow.nguyen_yuan_ancient_lagrangian_liouville` with past-time boundedness at the
   spatial origin to force $\Theta(A) = \Theta_0$, so $u(t, x) = c + \langle b, x \rangle
   + \frac{1}{2}\langle A x, x \rangle$ is a stationary quadratic polynomial across all dimensions
   $n \ge 0$.
4. **Active non-vacuity witness on `Fin 2`** (`lagrangianBlowdown_fin2_witness`): verifying the
   blowdown supremum bound, antiquity scale selection, and stationary quadratic rigidity on an
   explicit anisotropic strictly convex quadratic potential on $\mathbb{R} \times \mathbb{R}^2$.

## Main declarations

- **Parabolic blowdown & PDE invariance**: `lagrangianBlowdown`, `lagrangianBlowdown_def`,
  `lagrangianBlowdown_apply`, `lagrangianShiftedBlowdown`, `lagrangianShiftedBlowdown_def`,
  `lagrangianShiftedBlowdown_apply`, `lagrangianShiftedBlowdown_zero_time`,
  `contDiffAt_lagrangianBlowdown`, `contDiffAt_lagrangianShiftedBlowdown`,
  `spatialHessianMatrix_lagrangianBlowdown`, `spatialHessianMatrix_lagrangianShiftedBlowdown`,
  `spatialHessianMatrix_lagrangianShiftedBlowdown_top`, `deriv_time_lagrangianBlowdown`,
  `deriv_lagrangianBlowdown_eq_angle`, `deriv_lagrangianShiftedBlowdown_eq_angle`,
  `isAncientLagrangianPotentialFlow_lagrangianBlowdown`, `convexOn_univ_lagrangianBlowdown`,
  `convexOn_univ_lagrangianShiftedBlowdown`,
  `posSemidef_spatialHessianMatrix_lagrangianShiftedBlowdown`, `lagrangianBlowdown_sup_ball_le`.
- **Antiquity growth & scale selection**: `exists_quadratic_bound_of_antiquity_limsup`,
  `exists_scale_shiftedBlowdown_abs_le_one`.
- **Stationary quadratic rigidity & witness**: `quadratic_polynomial_of_ancient_hessian_bound`,
  `quadratic_polynomial_of_ancient_hessian_bound_and_limsup`, `lagrangianBlowdown_fin2_witness`.

## Source correspondence

Corresponds to Theorem 1.1 (`lines 173–185`) and Section 5 (`lines 599–640`) of
`arxiv.tex`:
- Parabolic blowdown and PDE / Hessian invariance (`lines 604–609, 635`): `lagrangianBlowdown`,
  `lagrangianShiftedBlowdown`, `spatialHessianMatrix_lagrangianBlowdown`,
  `spatialHessianMatrix_lagrangianShiftedBlowdown_top`, `deriv_lagrangianBlowdown_eq_angle`,
  `deriv_lagrangianShiftedBlowdown_eq_angle`.
- Blowdown ball supremum comparison `\eqref{tilde{u} vs u}` (`lines 610–615`):
  `lagrangianBlowdown_sup_ball_le`.
- Antiquity growth extraction and blowdown normalization (`lines 176–180, 616–632`):
  `exists_quadratic_bound_of_antiquity_limsup`, `exists_scale_shiftedBlowdown_abs_le_one`.
- Stationary quadratic polynomial deduction from uniform Hessian bound (`lines 637–640`):
  `quadratic_polynomial_of_ancient_hessian_bound`,
  `quadratic_polynomial_of_ancient_hessian_bound_and_limsup`, `lagrangianBlowdown_fin2_witness`.

## Formalization Notes

Three minor display slips in Section 5 of `arxiv.tex`
(`arXiv:2407.12733`) are corrected silently in the formalization without affecting any hypothesis
or conclusion:
1. Line 605 writes $\tilde{u}_\lambda(x, t) = \frac{1}{\lambda^2} u(\lambda(x - x_0), \lambda^2 t)$,
   which at $x = 0$ evaluates $u$ at $-\lambda x_0$ rather than $x_0$; centering via
   $x_0 + \lambda x$ (and $t_0 + \lambda^2 t$) gives both the ball inclusion in
   `\eqref{tilde{u} vs u}` (`lines 610–615`) and the origin Hessian identity
   $D^2 \tilde{u}_\lambda(0, 0) = D^2 u(x_0, t_0)$ on `line 635`.
2. Line 608 cites `\eqref{ut}` ($\partial_t u = \Theta(D^2 u)$) in place of `\eqref{ut2}`
   ($\partial_t u = \Theta(D^2 u) - \Theta_0$).
3. Line 622 writes $\lvert (6\sqrt{n} + 1)^2 (\lambda + \lvert x_0 \rvert) \rvert^2$ instead of
   $\lvert (6\sqrt{n} + 1)(\lambda + \lvert x_0 \rvert) \rvert^2$ when substituting the ball
   radius $(6\sqrt{n} + 1)(\lambda + \lvert x_0 \rvert)$ into $\lvert z \rvert^2 + R_0$ (and
   omits $(6\sqrt{n} + 1)^2$ on line 625 before absorbing into $(6\sqrt{n} + 2 - \varepsilon_0)^2$).
-/

public section

noncomputable section

namespace Papers.arxiv_2407_12733

open CurvatureFlow Filter Function Matrix Metric Set Topology TauCeti
open scoped ContDiff RealInnerProductSpace

/-! ### Parabolic blowdown and forward-cylinder shifted blowdown -/

section ParabolicBlowdown

/-- Parabolic blowdown rescaling of $u : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$ centered at
$(t_0, x_0)$ with spatial scale $\lambda$:
$$\tilde{u}_\lambda(t, x) = \lambda^{-2} u(t_0 + \lambda^2 t, x_0 + \lambda x).$$ -/
def lagrangianBlowdown {n : ℕ} (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  lam⁻¹ ^ 2 * u (t₀ + lam ^ 2 * t) (x₀ + lam • x)

/-- Function-level unfolding of `lagrangianBlowdown`. -/
theorem lagrangianBlowdown_def {n : ℕ} (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    lagrangianBlowdown u t₀ x₀ lam = fun t x ↦
      lam⁻¹ ^ 2 * u (t₀ + lam ^ 2 * t) (x₀ + lam • x) := by
  ext t x
  rw [lagrangianBlowdown]

/-- Pointwise evaluation of `lagrangianBlowdown`. -/
@[simp, grind =]
theorem lagrangianBlowdown_apply {n : ℕ} (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    lagrangianBlowdown u t₀ x₀ lam t x =
      lam⁻¹ ^ 2 * u (t₀ + lam ^ 2 * t) (x₀ + lam • x) := by
  rw [lagrangianBlowdown]

/-- Forward-cylinder time-shifted parabolic blowdown
$\hat{u}_\lambda(s, y) = \tilde{u}_\lambda(s - \frac{1}{n}, y)$, mapping
$s \in [0, \frac{1}{n}]$ onto $t = s - \frac{1}{n} \in [-\frac{1}{n}, 0]$ so that
$(s, y) = (\frac{1}{n}, 0)$ corresponds to $(t_0, x_0)$. -/
def lagrangianShiftedBlowdown (n : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  lagrangianBlowdown u t₀ x₀ lam (s - 1 / (n : ℝ)) y

/-- Function-level unfolding of `lagrangianShiftedBlowdown`. -/
theorem lagrangianShiftedBlowdown_def (n : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    lagrangianShiftedBlowdown n u t₀ x₀ lam = fun s y ↦
      lagrangianBlowdown u t₀ x₀ lam (s - 1 / (n : ℝ)) y := by
  ext s y
  rw [lagrangianShiftedBlowdown]

/-- Pointwise evaluation of `lagrangianShiftedBlowdown` in terms of `lagrangianBlowdown`. -/
@[simp, grind =]
theorem lagrangianShiftedBlowdown_apply (n : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    lagrangianShiftedBlowdown n u t₀ x₀ lam s y =
      lagrangianBlowdown u t₀ x₀ lam (s - 1 / (n : ℝ)) y := by
  rw [lagrangianShiftedBlowdown]

/-- Initial-slice identity relating `lagrangianShiftedBlowdown` at $s = 0$ to `lagrangianBlowdown`
at $t = -\frac{1}{n}$. -/
theorem lagrangianShiftedBlowdown_zero_time (n : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    lagrangianShiftedBlowdown n u t₀ x₀ lam 0 y =
      lagrangianBlowdown u t₀ x₀ lam (-1 / (n : ℝ)) y := by
  rw [lagrangianShiftedBlowdown_apply]
  congr 2
  ring

private lemma fderiv_const_smul_comp_affine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} {c a : ℝ} (hc : c ≠ 0) (ha : a ≠ 0)
    (x₀ y : E) :
    fderiv ℝ (fun z ↦ c • G (x₀ + a • z)) y = (c * a) • fderiv ℝ G (x₀ + a • y) := by
  by_cases hG : DifferentiableAt ℝ G (x₀ + a • y)
  · have haff : HasFDerivAt (fun z : E ↦ x₀ + a • z) (a • ContinuousLinearMap.id ℝ E) y := by
      have hraw := (hasFDerivAt_const (𝕜 := ℝ) x₀ y).add ((hasFDerivAt_id y).const_smul a)
      rw [zero_add] at hraw
      exact hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hcomp := (hG.hasFDerivAt.comp y haff).const_smul c
    refine hcomp.fderiv.trans ?_
    ext v; simp [smul_smul]
  · have hnot : ¬ DifferentiableAt ℝ (fun z ↦ c • G (x₀ + a • z)) y := by
      intro hd; apply hG
      have hinv : DifferentiableAt ℝ (fun w : E ↦ a⁻¹ • (w - x₀)) (x₀ + a • y) :=
        (differentiableAt_id.sub (differentiableAt_const x₀)).const_smul a⁻¹
      have hback : DifferentiableAt ℝ
          (fun w : E ↦ c⁻¹ • (fun z ↦ c • G (x₀ + a • z)) (a⁻¹ • (w - x₀))) (x₀ + a • y) := by
        have hx : a⁻¹ • (x₀ + a • y - x₀) = y := by
          rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ha, one_smul]
        exact (DifferentiableAt.comp (x₀ + a • y) (hx ▸ hd) hinv).const_smul c⁻¹
      refine hback.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
      dsimp only
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul, smul_smul, mul_inv_cancel₀ ha, one_smul,
        add_sub_cancel]
    rw [fderiv_zero_of_not_differentiableAt hnot, fderiv_zero_of_not_differentiableAt hG,
      smul_zero]

/-- Joint $C^\infty$ smoothness of `lagrangianBlowdown` at $(t, x)$ for $t \le 0$ whenever $u$ is
an ancient potential Lagrangian mean curvature flow up to time $T_0 \ge t_0$. -/
theorem contDiffAt_lagrangianBlowdown {n : ℕ} {Θ₀ T₀ t₀ lam t : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsAncientLagrangianPotentialFlow Θ₀ T₀ u)
    (ht₀ : t₀ ≤ T₀) (ht : t ≤ 0) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    ContDiffAt ℝ ∞ (Function.uncurry (lagrangianBlowdown u t₀ x₀ lam)) (t, x) := by
  have ht_scaled : t₀ + lam ^ 2 * t ≤ T₀ := by nlinarith [sq_nonneg lam]
  have hu_sm := (isAncientLagrangianPotentialFlow_iff.mp hu).1 (t₀ + lam ^ 2 * t) ht_scaled
    (x₀ + lam • x)
  have hmap : ContDiff ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (t₀ + lam ^ 2 * p.1, x₀ + lam • p.2)) :=
    ((contDiff_const (c := t₀)).add ((contDiff_const (c := lam ^ 2)).mul contDiff_fst)).prodMk
      ((contDiff_const (c := x₀)).add ((contDiff_const (c := lam)).smul contDiff_snd))
  exact ((contDiffAt_const (c := lam⁻¹ ^ 2)).mul
    (hu_sm.comp (t, x) hmap.contDiffAt)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ⟨τ, z⟩ ↦ rfl)

/-- Joint $C^\infty$ smoothness of `lagrangianShiftedBlowdown` on the forward time interval
$s \in [0, \frac{1}{n}]$ whenever $u$ is an ancient potential Lagrangian mean curvature flow up to
$T_0 \ge t_0$. -/
theorem contDiffAt_lagrangianShiftedBlowdown {n : ℕ} {Θ₀ T₀ t₀ lam s : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsAncientLagrangianPotentialFlow Θ₀ T₀ u)
    (ht₀ : t₀ ≤ T₀) (hs : s ∈ Set.Icc 0 (1 / (n : ℝ))) (x₀ y : EuclideanSpace ℝ (Fin n)) :
    ContDiffAt ℝ ∞ (Function.uncurry (lagrangianShiftedBlowdown n u t₀ x₀ lam)) (s, y) := by
  have hbd := contDiffAt_lagrangianBlowdown (lam := lam) hu ht₀ (sub_nonpos.mpr hs.2) x₀ y
  have hshift : ContDiff ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (p.1 - 1 / (n : ℝ), p.2)) :=
    (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
  exact (hbd.comp (s, y) hshift.contDiffAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ⟨τ, z⟩ ↦ rfl)

/-- Scale invariance of the coordinate spatial Hessian under `lagrangianBlowdown` for
$\lambda \ne 0$. -/
@[simp, grind =]
theorem spatialHessianMatrix_lagrangianBlowdown {n : ℕ} (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.PDE.spatialHessianMatrix (lagrangianBlowdown u t₀ x₀ lam) t x =
      TauCeti.PDE.spatialHessianMatrix u (t₀ + lam ^ 2 * t) (x₀ + lam • x) := by
  have hlam_inv : lam⁻¹ ≠ 0 := inv_ne_zero hlam
  have hlam_inv2 : lam⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 hlam_inv
  have hf1 : fderiv ℝ (lagrangianBlowdown u t₀ x₀ lam t) =
      fun y ↦ lam⁻¹ • fderiv ℝ (u (t₀ + lam ^ 2 * t)) (x₀ + lam • y) := by
    ext y v
    have hstep := fderiv_const_smul_comp_affine (G := u (t₀ + lam ^ 2 * t)) hlam_inv2 hlam x₀ y
    have hmul : lam⁻¹ ^ 2 * lam = lam⁻¹ := by rw [sq, mul_assoc, inv_mul_cancel₀ hlam, mul_one]
    rw [hmul] at hstep
    exact DFunLike.congr_fun hstep v
  have hf2 : fderiv ℝ (fderiv ℝ (lagrangianBlowdown u t₀ x₀ lam t)) x =
      fderiv ℝ (fderiv ℝ (u (t₀ + lam ^ 2 * t))) (x₀ + lam • x) := by
    rw [hf1, fderiv_const_smul_comp_affine hlam_inv hlam x₀ x, inv_mul_cancel₀ hlam, one_smul]
  ext i j; simp only [TauCeti.PDE.spatialHessianMatrix_apply, hf2]

/-- Scale invariance of the coordinate spatial Hessian under `lagrangianShiftedBlowdown` for
$\lambda \ne 0$. -/
@[simp, grind =]
theorem spatialHessianMatrix_lagrangianShiftedBlowdown (n : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    {lam : ℝ} (hlam : lam ≠ 0) (s : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.PDE.spatialHessianMatrix (lagrangianShiftedBlowdown n u t₀ x₀ lam) s y =
      TauCeti.PDE.spatialHessianMatrix u (t₀ + lam ^ 2 * (s - 1 / (n : ℝ))) (x₀ + lam • y) := by
  ext i j
  rw [TauCeti.PDE.spatialHessianMatrix_apply, lagrangianShiftedBlowdown_def,
    ← TauCeti.PDE.spatialHessianMatrix_apply (lagrangianBlowdown u t₀ x₀ lam)
      (s - 1 / (n : ℝ)) y i j,
    spatialHessianMatrix_lagrangianBlowdown u t₀ x₀ hlam]

/-- At the top center $(s, y) = (\frac{1}{n}, 0)$, the spatial Hessian of
`lagrangianShiftedBlowdown` recovers $D^2_x u(t_0, x_0)$ whenever $\lambda \ne 0$. -/
theorem spatialHessianMatrix_lagrangianShiftedBlowdown_top (n : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    {lam : ℝ} (hlam : lam ≠ 0) :
    TauCeti.PDE.spatialHessianMatrix (lagrangianShiftedBlowdown n u t₀ x₀ lam)
      (1 / (n : ℝ)) 0 = TauCeti.PDE.spatialHessianMatrix u t₀ x₀ := by
  simp [hlam]

/-- Time-derivative scale invariance of `lagrangianBlowdown` for $\lambda \ne 0$. -/
theorem deriv_time_lagrangianBlowdown {n : ℕ} (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    deriv (fun τ ↦ lagrangianBlowdown u t₀ x₀ lam τ x) t =
      deriv (fun τ ↦ u τ (x₀ + lam • x)) (t₀ + lam ^ 2 * t) := by
  have hlam2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
  have hlam_inv2 : lam⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hlam)
  have hf := fderiv_const_smul_comp_affine (E := ℝ) (F := ℝ)
    (G := fun τ ↦ u τ (x₀ + lam • x)) hlam_inv2 hlam2 t₀ t
  have hcancel : lam⁻¹ ^ 2 * lam ^ 2 = 1 := by rw [inv_pow, inv_mul_cancel₀ hlam2]
  rw [hcancel, one_smul] at hf
  have h1 := DFunLike.congr_fun hf (1 : ℝ)
  simpa only [fderiv_apply_one_eq_deriv, smul_eq_mul, lagrangianBlowdown_def] using h1

/-- Potential Lagrangian mean curvature flow invariance of `lagrangianBlowdown` on $t \le 0$ for
$\lambda > 0$. -/
theorem deriv_lagrangianBlowdown_eq_angle {n : ℕ} {Θ₀ T₀ t₀ lam t : ℝ} (hlam : 0 < lam)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsAncientLagrangianPotentialFlow Θ₀ T₀ u)
    (ht₀ : t₀ ≤ T₀) (ht : t ≤ 0) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    deriv (fun τ ↦ lagrangianBlowdown u t₀ x₀ lam τ x) t =
      lagrangianHessianAngle
        (TauCeti.PDE.spatialHessianMatrix (lagrangianBlowdown u t₀ x₀ lam) t x) - Θ₀ := by
  have ht_scaled : t₀ + lam ^ 2 * t ≤ T₀ := by nlinarith [sq_nonneg lam]
  rw [deriv_time_lagrangianBlowdown u t₀ x₀ hlam.ne' t x,
    spatialHessianMatrix_lagrangianBlowdown u t₀ x₀ hlam.ne' t x]
  exact (isAncientLagrangianPotentialFlow_iff.mp hu).2 (t₀ + lam ^ 2 * t) ht_scaled (x₀ + lam • x)

/-- Potential Lagrangian mean curvature flow invariance of `lagrangianShiftedBlowdown` on
$s \in [0, \frac{1}{n}]$ for $\lambda > 0$. -/
theorem deriv_lagrangianShiftedBlowdown_eq_angle {n : ℕ} {Θ₀ T₀ t₀ lam s : ℝ} (hlam : 0 < lam)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsAncientLagrangianPotentialFlow Θ₀ T₀ u)
    (ht₀ : t₀ ≤ T₀) (hs : s ∈ Set.Icc 0 (1 / (n : ℝ))) (x₀ y : EuclideanSpace ℝ (Fin n)) :
    deriv (fun τ ↦ lagrangianShiftedBlowdown n u t₀ x₀ lam τ y) s =
      lagrangianHessianAngle
        (TauCeti.PDE.spatialHessianMatrix (lagrangianShiftedBlowdown n u t₀ x₀ lam) s y) - Θ₀ := by
  have hshift_f := fderiv_const_smul_comp_affine (E := ℝ) (F := ℝ)
    (G := fun τ ↦ lagrangianBlowdown u t₀ x₀ lam τ y) one_ne_zero one_ne_zero
    (-(1 / (n : ℝ))) s
  rw [mul_one, one_smul] at hshift_f
  have hshift : deriv (fun τ ↦ lagrangianShiftedBlowdown n u t₀ x₀ lam τ y) s =
      deriv (fun τ ↦ lagrangianBlowdown u t₀ x₀ lam τ y) (s - 1 / (n : ℝ)) := by
    have hfun : (fun τ : ℝ ↦ lagrangianShiftedBlowdown n u t₀ x₀ lam τ y) =
        fun z : ℝ ↦ (1 : ℝ) • lagrangianBlowdown u t₀ x₀ lam (-(1 / (n : ℝ)) + (1 : ℝ) • z) y := by
      ext τ; simp [lagrangianShiftedBlowdown_apply, sub_eq_neg_add]
    have h1 := DFunLike.congr_fun hshift_f (1 : ℝ)
    rw [fderiv_apply_one_eq_deriv, fderiv_apply_one_eq_deriv, ← hfun] at h1
    simpa only [smul_eq_mul, one_mul, neg_add_eq_sub] using h1
  rw [hshift, deriv_lagrangianBlowdown_eq_angle hlam hu ht₀ (sub_nonpos.mpr hs.2) x₀ y,
    spatialHessianMatrix_lagrangianShiftedBlowdown n u t₀ x₀ hlam.ne' s y,
    spatialHessianMatrix_lagrangianBlowdown u t₀ x₀ hlam.ne' (s - 1 / (n : ℝ)) y]

/-- Centering an ancient potential Lagrangian mean curvature flow at $t_0 \le T_0$ with scale
$\lambda > 0$ produces an ancient flow up to time $0$. -/
theorem isAncientLagrangianPotentialFlow_lagrangianBlowdown {n : ℕ} {Θ₀ T₀ t₀ lam : ℝ}
    (hlam : 0 < lam) {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsAncientLagrangianPotentialFlow Θ₀ T₀ u) (ht₀ : t₀ ≤ T₀)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsAncientLagrangianPotentialFlow Θ₀ 0 (lagrangianBlowdown u t₀ x₀ lam) :=
  isAncientLagrangianPotentialFlow_iff.mpr
    ⟨fun _ ht x ↦ contDiffAt_lagrangianBlowdown hu ht₀ ht x₀ x,
      fun _ ht x ↦ deriv_lagrangianBlowdown_eq_angle hlam hu ht₀ ht x₀ x⟩

/-- Global spatial convexity is preserved under `lagrangianBlowdown` for $t \le 0$ and
$t_0 \le T_0$. -/
theorem convexOn_univ_lagrangianBlowdown {n : ℕ} {T₀ t₀ lam t : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hconv : ∀ τ ≤ T₀, ConvexOn ℝ Set.univ (u τ)) (ht₀ : t₀ ≤ T₀) (ht : t ≤ 0)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (lagrangianBlowdown u t₀ x₀ lam t) := by
  have ht_scaled : t₀ + lam ^ 2 * t ≤ T₀ := by nlinarith [sq_nonneg lam]
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  have haff : x₀ + lam • (a • y₁ + b • y₂) = a • (x₀ + lam • y₁) + b • (x₀ + lam • y₂) := by
    calc x₀ + lam • (a • y₁ + b • y₂)
        = (a + b) • x₀ + lam • (a • y₁ + b • y₂) := by rw [hab, one_smul]
      _ = a • (x₀ + lam • y₁) + b • (x₀ + lam • y₂) := by module
  have hu_ineq := (hconv (t₀ + lam ^ 2 * t) ht_scaled).2
    (mem_univ (x₀ + lam • y₁)) (mem_univ (x₀ + lam • y₂)) ha hb hab
  rw [← haff] at hu_ineq
  simp only [lagrangianBlowdown_apply, smul_eq_mul] at hu_ineq ⊢
  have hmul := mul_le_mul_of_nonneg_left hu_ineq (sq_nonneg lam⁻¹)
  linarith

/-- Global spatial convexity is preserved under `lagrangianShiftedBlowdown` for
$s \in [0, \frac{1}{n}]$ and $t_0 \le T_0$. -/
theorem convexOn_univ_lagrangianShiftedBlowdown {n : ℕ} {T₀ t₀ lam s : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hconv : ∀ τ ≤ T₀, ConvexOn ℝ Set.univ (u τ)) (ht₀ : t₀ ≤ T₀)
    (hs : s ∈ Set.Icc 0 (1 / (n : ℝ))) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (lagrangianShiftedBlowdown n u t₀ x₀ lam s) :=
  convexOn_univ_lagrangianBlowdown hconv ht₀ (sub_nonpos.mpr hs.2) x₀

/-- Positive semidefiniteness of the spatial Hessian is preserved under
`lagrangianShiftedBlowdown` on $s \in [0, \frac{1}{n}]$ for $t_0 \le T_0$. -/
theorem posSemidef_spatialHessianMatrix_lagrangianShiftedBlowdown {n : ℕ} {T₀ t₀ lam s : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hpsd : ∀ τ ≤ T₀, ∀ z : EuclideanSpace ℝ (Fin n),
      (TauCeti.PDE.spatialHessianMatrix u τ z).PosSemidef)
    (ht₀ : t₀ ≤ T₀) (hs : s ∈ Set.Icc 0 (1 / (n : ℝ)))
    (x₀ y : EuclideanSpace ℝ (Fin n)) :
    (TauCeti.PDE.spatialHessianMatrix
      (lagrangianShiftedBlowdown n u t₀ x₀ lam) s y).PosSemidef := by
  rcases eq_or_ne lam 0 with rfl | hlam
  · have hzero : TauCeti.PDE.spatialHessianMatrix
        (lagrangianShiftedBlowdown n u t₀ x₀ 0) s y = 0 := by
      ext i j; simp [TauCeti.PDE.spatialHessianMatrix_apply, lagrangianShiftedBlowdown_def]
    rw [hzero]; exact Matrix.PosSemidef.zero
  · rw [spatialHessianMatrix_lagrangianShiftedBlowdown n u t₀ x₀ hlam s y]
    exact hpsd _ (by nlinarith [sq_nonneg lam, hs.2]) (x₀ + lam • y)

/-- **Parabolic blowdown ball supremum bound**: for $n > 0$, $\lambda > 0$, and $t_0 \le T_0$,
the image sets of $|\tilde{u}_\lambda(-\frac{1}{n}, \cdot)|$ on $B_{6\sqrt{n}+1}(0)$ and of
$|u(t_0 - \lambda^2 \frac{1}{n}, \cdot)|$ on $B_{(6\sqrt{n}+1)(\lambda + \lVert x_0 \rVert)}(0)$
are nonempty and bounded above, and satisfy
$$\sup_{x \in B_{6\sqrt{n}+1}(0)} \left|\tilde{u}_\lambda\!\left(-\frac{1}{n}, x\right)\right|
  \le \frac{1}{\lambda^2} \sup_{z \in B_{(6\sqrt{n}+1)(\lambda + \lVert x_0 \rVert)}(0)}
    \left|u\!\left(t_0 - \lambda^2 \frac{1}{n}, z\right)\right|.$$ -/
theorem lagrangianBlowdown_sup_ball_le {n : ℕ} (hn : 0 < n) {Θ₀ T₀ t₀ lam : ℝ} (hlam : 0 < lam)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsAncientLagrangianPotentialFlow Θ₀ T₀ u)
    (ht₀ : t₀ ≤ T₀) (x₀ : EuclideanSpace ℝ (Fin n)) :
    let R₁ := 6 * Real.sqrt (n : ℝ) + 1
    let S₁ := (fun x ↦ |lagrangianBlowdown u t₀ x₀ lam (-1 / (n : ℝ)) x|) '' Metric.ball 0 R₁
    let S₂ := (fun z ↦ |u (t₀ - lam ^ 2 * (1 / (n : ℝ))) z|) ''
      Metric.ball 0 (R₁ * (lam + ‖x₀‖))
    S₁.Nonempty ∧ BddAbove S₁ ∧ S₂.Nonempty ∧ BddAbove S₂ ∧
      sSup S₁ ≤ (1 / lam ^ 2) * sSup S₂ := by
  intro R₁ S₁ S₂
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hR₁_gt_one : 1 < R₁ := by dsimp only [R₁]; linarith
  have hR₁_pos : 0 < R₁ := by linarith
  have hR₂_pos : 0 < R₁ * (lam + ‖x₀‖) :=
    mul_pos hR₁_pos (add_pos_of_pos_of_nonneg hlam (norm_nonneg x₀))
  have hS₁_ne : S₁.Nonempty := (Metric.nonempty_ball.mpr hR₁_pos).image _
  have hS₂_ne : S₂.Nonempty := (Metric.nonempty_ball.mpr hR₂_pos).image _
  let τ : ℝ := t₀ - lam ^ 2 * (1 / (n : ℝ))
  have hτ_le : τ ≤ T₀ := by
    have hpos : 0 < lam ^ 2 * (1 / (n : ℝ)) := mul_pos (sq_pos_of_pos hlam) (one_div_pos.mpr hn_pos)
    dsimp only [τ]; linarith
  have hcont_abs : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ |u τ z|) :=
    continuous_abs.comp (continuous_iff_continuousAt.mpr fun z ↦
      (((isAncientLagrangianPotentialFlow_iff.mp hu).1 τ hτ_le z).comp z
        (contDiffAt_const.prodMk contDiffAt_id)).continuousAt)
  have hS₂_bdd : BddAbove S₂ :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n))
      (R₁ * (lam + ‖x₀‖))).image hcont_abs).bddAbove.mono
      (Set.image_mono Metric.ball_subset_closedBall)
  have hpt : ∀ y ∈ S₁, y ≤ (1 / lam ^ 2) * sSup S₂ := by
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    have hx_norm : ‖x‖ < R₁ := by simpa using hx
    have hz_mem : x₀ + lam • x ∈ Metric.ball 0 (R₁ * (lam + ‖x₀‖)) := by
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖x₀ + lam • x‖
          ≤ ‖x₀‖ + ‖lam • x‖ := norm_add_le x₀ (lam • x)
        _ = ‖x₀‖ + lam * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
        _ < 1 * ‖x₀‖ + lam * R₁ := by nlinarith [mul_lt_mul_of_pos_left hx_norm hlam]
        _ ≤ R₁ * ‖x₀‖ + R₁ * lam := by nlinarith [norm_nonneg x₀]
        _ = R₁ * (lam + ‖x₀‖) := by ring
    have htime : t₀ + lam ^ 2 * (-1 / (n : ℝ)) = τ := by dsimp only [τ]; ring
    rw [lagrangianBlowdown_apply, htime, abs_mul, abs_of_nonneg (sq_nonneg lam⁻¹), inv_pow,
      ← one_div]
    exact mul_le_mul_of_nonneg_left (le_csSup hS₂_bdd ⟨x₀ + lam • x, hz_mem, rfl⟩)
      (one_div_nonneg.mpr (sq_nonneg lam))
  exact ⟨hS₁_ne, ⟨(1 / lam ^ 2) * sSup S₂, hpt⟩, hS₂_ne, hS₂_bdd, csSup_le hS₁_ne hpt⟩

end ParabolicBlowdown

/-! ### Antiquity `EReal` `limsup` growth extraction and explicit blowdown scale -/

section AntiquityGrowth

/-- **Uniform past-time quadratic growth extraction**: if $R_0 > 0$, $c > 0$, and
$$\limsup_{t \to -\infty} \sup_{x \in \mathbb{R}^n}
  \frac{|u(t, x)|}{\lVert x \rVert^2 + R_0} < c$$
in `EReal`, then there exist $\theta \in [0, c)$ and $T_1 \in \mathbb{R}$ such that
$|u(t, z)| \le \theta (\lVert z \rVert^2 + R_0)$ for all $t \le T_1$ and $z \in \mathbb{R}^n$. -/
theorem exists_quadratic_bound_of_antiquity_limsup {n : ℕ} {R₀ c : ℝ}
    (hR₀ : 0 < R₀) (hc : 0 < c) {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hgrowth : Filter.limsup
      (fun t : ℝ ↦ ⨆ x : EuclideanSpace ℝ (Fin n),
        ((|u t x| / (‖x‖ ^ 2 + R₀) : ℝ) : EReal))
      Filter.atBot < (c : EReal)) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < c ∧
      ∃ T₁ : ℝ, ∀ t ≤ T₁, ∀ z : EuclideanSpace ℝ (Fin n),
        |u t z| ≤ θ * (‖z‖ ^ 2 + R₀) := by
  let g : ℝ → EReal := fun t ↦
    ⨆ x : EuclideanSpace ℝ (Fin n), ((|u t x| / (‖x‖ ^ 2 + R₀) : ℝ) : EReal)
  have hmax_nn : ((0 : ℝ) : EReal) ≤ max (Filter.limsup g Filter.atBot) ((0 : ℝ) : EReal) :=
    le_max_right _ _
  have hmax_lt : max (Filter.limsup g Filter.atBot) ((0 : ℝ) : EReal) < (c : EReal) :=
    max_lt hgrowth (EReal.coe_lt_coe_iff.mpr hc)
  have hmax_ge : Filter.limsup g Filter.atBot ≤
      max (Filter.limsup g Filter.atBot) ((0 : ℝ) : EReal) := le_max_left _ _
  induction hL : max (Filter.limsup g Filter.atBot) ((0 : ℝ) : EReal) using EReal.rec with
  | bot => rw [hL] at hmax_nn; simp at hmax_nn
  | top => rw [hL] at hmax_lt; simp at hmax_lt
  | coe r =>
    rw [hL] at hmax_nn hmax_lt hmax_ge
    have hr_nn : 0 ≤ r := EReal.coe_le_coe_iff.mp hmax_nn
    have hr_lt : r < c := EReal.coe_lt_coe_iff.mp hmax_lt
    let θ : ℝ := (r + c) / 2
    have hθ_nn : 0 ≤ θ := by dsimp only [θ]; linarith
    have hθ_lt : θ < c := by dsimp only [θ]; linarith
    have hr_lt_θ : r < θ := by dsimp only [θ]; linarith
    have hlimsup_lt : Filter.limsup g Filter.atBot < (θ : EReal) :=
      hmax_ge.trans_lt (EReal.coe_lt_coe_iff.mpr hr_lt_θ)
    obtain ⟨T₁, hT₁⟩ := Filter.eventually_atBot.mp (Filter.eventually_lt_of_limsup_lt hlimsup_lt)
    refine ⟨θ, hθ_nn, hθ_lt, T₁, fun t ht z ↦ ?_⟩
    have hz_le : ((|u t z| / (‖z‖ ^ 2 + R₀) : ℝ) : EReal) ≤ (θ : EReal) :=
      (le_iSup (fun x : EuclideanSpace ℝ (Fin n) ↦
        ((|u t x| / (‖x‖ ^ 2 + R₀) : ℝ) : EReal)) z).trans (hT₁ t ht).le
    exact (div_le_iff₀ (by positivity)).mp (EReal.coe_le_coe_iff.mp hz_le)

/-- **Blowdown normalization from small quadratic growth at antiquity**: if $n > 0$, $R_0 > 0$, and
$$\limsup_{t \to -\infty} \sup_{x \in \mathbb{R}^n}
  \frac{|u(t, x)|}{\lVert x \rVert^2 + R_0} < \frac{1}{(6\sqrt{n} + 2)^2},$$
then for any center $(t_0, x_0) \in \mathbb{R} \times \mathbb{R}^n$ there exists a scale
$\lambda > 0$ such that $t_0 - \frac{\lambda^2}{n} \le t_0$ and the shifted blowdown satisfies
$-1 \le \hat{u}_\lambda(0, y) \le 1$ for all $y \in B_{2(3\sqrt{n})+1}(0)$. -/
theorem exists_scale_shiftedBlowdown_abs_le_one {n : ℕ} (hn : 0 < n) {R₀ : ℝ} (hR₀ : 0 < R₀)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hgrowth : Filter.limsup
      (fun t : ℝ ↦ ⨆ x : EuclideanSpace ℝ (Fin n),
        ((|u t x| / (‖x‖ ^ 2 + R₀) : ℝ) : EReal))
      Filter.atBot < ((1 / (6 * Real.sqrt (n : ℝ) + 2) ^ 2 : ℝ) : EReal))
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ lam : ℝ, 0 < lam ∧ t₀ - lam ^ 2 / (n : ℝ) ≤ t₀ ∧
      ∀ y ∈ Metric.ball 0 (2 * (3 * Real.sqrt (n : ℝ)) + 1),
        -1 ≤ lagrangianShiftedBlowdown n u t₀ x₀ lam 0 y ∧
          lagrangianShiftedBlowdown n u t₀ x₀ lam 0 y ≤ 1 := by
  let s : ℝ := Real.sqrt (n : ℝ)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg (n : ℝ)
  have hden_pos : 0 < (6 * s + 2) ^ 2 := by positivity
  obtain ⟨θ, hθ_nn, hθ_lt, T₁, hT₁⟩ :=
    exists_quadratic_bound_of_antiquity_limsup hR₀ (one_div_pos.mpr hden_pos) hgrowth
  have hθ_prod : θ * (6 * s + 2) ^ 2 ≤ 1 := by
    linarith [(lt_div_iff₀ hden_pos).mp hθ_lt]
  let lam : ℝ := max (max 1 (2 * ‖x₀‖)) (max (4 * R₀) ((n : ℝ) * |t₀ - T₁|))
  have hlam_ge_one : 1 ≤ lam := le_trans (le_max_left _ _) (le_max_left _ _)
  have hlam_pos : 0 < lam := by linarith
  have hlam_le_sq : lam ≤ lam ^ 2 := by nlinarith
  have hx₀_le : 2 * ‖x₀‖ ≤ lam := le_trans (le_max_right _ _) (le_max_left _ _)
  have hR₀_le : 4 * R₀ ≤ lam ^ 2 :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans hlam_le_sq
  have ht_diff_le : (n : ℝ) * (t₀ - T₁) ≤ lam ^ 2 :=
    ((mul_le_mul_of_nonneg_left (le_abs_self (t₀ - T₁)) (Nat.cast_nonneg n)).trans
      (le_trans (le_max_right _ _) (le_max_right _ _))).trans hlam_le_sq
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have ht_past_T₁ : t₀ - lam ^ 2 / (n : ℝ) ≤ T₁ := by
    have hdiv : t₀ - T₁ ≤ lam ^ 2 / (n : ℝ) :=
      (le_div_iff₀ hn_pos).mpr (by linarith [mul_comm (t₀ - T₁) (n : ℝ)])
    linarith
  have ht_past_t₀ : t₀ - lam ^ 2 / (n : ℝ) ≤ t₀ := by
    have hnn : 0 ≤ lam ^ 2 / (n : ℝ) := by positivity
    linarith
  refine ⟨lam, hlam_pos, ht_past_t₀, fun y hy ↦ ?_⟩
  have hy_norm : ‖y‖ < 6 * s + 1 := by
    have h := Metric.mem_ball.mp hy
    rw [dist_zero_right] at h; linarith
  let z : EuclideanSpace ℝ (Fin n) := x₀ + lam • y
  have hz_norm : ‖z‖ ≤ (6 * s + 3 / 2) * lam := by
    calc ‖z‖ ≤ ‖x₀‖ + ‖lam • y‖ := norm_add_le x₀ (lam • y)
      _ = ‖x₀‖ + lam * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos]
      _ ≤ lam / 2 + lam * (6 * s + 1) := by
          linarith [mul_le_mul_of_nonneg_left hy_norm.le hlam_pos.le]
      _ = (6 * s + 3 / 2) * lam := by ring
  have hz_sq : ‖z‖ ^ 2 + R₀ ≤ (6 * s + 2) ^ 2 * lam ^ 2 := by
    have h1 : ‖z‖ ^ 2 ≤ ((6 * s + 3 / 2) * lam) ^ 2 := by nlinarith [norm_nonneg z]
    have hgap : ((6 * s + 3 / 2) ^ 2 + 1 / 4) * lam ^ 2 ≤ (6 * s + 2) ^ 2 * lam ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg lam)
    linarith
  have htime : t₀ + lam ^ 2 * ((0 : ℝ) - 1 / (n : ℝ)) = t₀ - lam ^ 2 / (n : ℝ) := by ring
  have habs : |lagrangianShiftedBlowdown n u t₀ x₀ lam 0 y| ≤ 1 := by
    rw [lagrangianShiftedBlowdown_apply, lagrangianBlowdown_apply, htime, abs_mul,
      abs_of_nonneg (sq_nonneg lam⁻¹)]
    have hu_bd := (hT₁ (t₀ - lam ^ 2 / (n : ℝ)) ht_past_T₁ z).trans
      (mul_le_mul_of_nonneg_left hz_sq hθ_nn)
    calc lam⁻¹ ^ 2 * |u (t₀ - lam ^ 2 / (n : ℝ)) z|
        ≤ lam⁻¹ ^ 2 * (θ * ((6 * s + 2) ^ 2 * lam ^ 2)) :=
          mul_le_mul_of_nonneg_left hu_bd (sq_nonneg lam⁻¹)
      _ = (θ * (6 * s + 2) ^ 2) * (lam⁻¹ ^ 2 * lam ^ 2) := by ring
      _ = θ * (6 * s + 2) ^ 2 := by
          rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hlam_pos.ne'), mul_one]
      _ ≤ 1 := hθ_prod
  exact abs_le.mp habs

end AntiquityGrowth

/-! ### Stationary quadratic rigidity from bounded Hessian and past-time origin bound -/

section StationaryQuadraticRigidity

/-- **Stationary quadratic rigidity under bounded Hessian and bounded past-time origin values**:
for any $n \in \mathbb{N}$ (including $n = 0$), if $u$ is a smooth convex ancient solution of
$\partial_t u = \Theta(D^2_x u) - \Theta_0$ on $(-\infty, T_0] \times \mathbb{R}^n$ with spatial
Hessian entries bounded by $\Lambda \ge 0$ and $|u(t, 0)| \le M_0$ for all $t \le T_1$, then $u$
is a stationary quadratic polynomial with symmetric positive-semidefinite Hessian $A$ satisfying
$\Theta(A) = \Theta_0$. -/
theorem quadratic_polynomial_of_ancient_hessian_bound {n : ℕ} {Θ₀ T₀ Λ M₀ : ℝ} (hΛ : 0 ≤ Λ)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsAncientLagrangianPotentialFlow Θ₀ T₀ u)
    (hu_psd : ∀ t ≤ T₀, ∀ x : EuclideanSpace ℝ (Fin n),
      (TauCeti.PDE.spatialHessianMatrix u t x).PosSemidef)
    (hu_bd : ∀ t ≤ T₀, ∀ x : EuclideanSpace ℝ (Fin n), ∀ i j : Fin n,
      |TauCeti.PDE.spatialHessianMatrix u t x i j| ≤ Λ)
    (hu0_bd : ∃ T₁ : ℝ, ∀ t ≤ T₁, |u t 0| ≤ M₀) :
    ∃ (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (c : ℝ),
      A.IsSymm ∧ A.PosSemidef ∧ lagrangianHessianAngle A = Θ₀ ∧
      (∀ t ≤ T₀, ∀ x : EuclideanSpace ℝ (Fin n),
        TauCeti.PDE.spatialHessianMatrix u t x = A) ∧
      ∀ t ≤ T₀, ∀ x : EuclideanSpace ℝ (Fin n),
        u t x = c + ⟪b, x⟫ + (2⁻¹ : ℝ) * TauCeti.PDE.quadForm A x ∧
          u t x = lagrangianQuadraticPotential A b c Θ₀ t x := by
  obtain ⟨_, A, b, c, hA_psd, hA_hess, hu_eq⟩ :=
    CurvatureFlow.nguyen_yuan_ancient_lagrangian_liouville hΛ hu hu_psd hu_bd
  have hA_symm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA_psd.isHermitian
  obtain ⟨T₁, hT₁⟩ := hu0_bd
  have hangle : lagrangianHessianAngle A = Θ₀ := by
    by_contra hne
    let δ : ℝ := lagrangianHessianAngle A - Θ₀
    have hδ_pos : 0 < |δ| := abs_pos.mpr (sub_ne_zero.mpr hne)
    let B : ℝ := |c| + max M₀ 0 + 1
    have hB_pos : 0 < B := by dsimp only [B]; positivity
    let t : ℝ := min (min T₀ T₁) (-(B / |δ|))
    have ht_T₀ : t ≤ T₀ := (min_le_left _ _).trans (min_le_left _ _)
    have ht_T₁ : t ≤ T₁ := (min_le_left _ _).trans (min_le_right _ _)
    have ht_neg : t ≤ -(B / |δ|) := min_le_right _ _
    have hquot_pos : 0 < B / |δ| := div_pos hB_pos hδ_pos
    have habs_t : B / |δ| ≤ |t| := by
      rw [abs_of_neg (ht_neg.trans_lt (neg_lt_zero.mpr hquot_pos))]
      exact le_neg.mp ht_neg
    have hprod_ge : B ≤ |δ * t| := by
      rw [abs_mul]
      calc B = |δ| * (B / |δ|) := (mul_div_cancel₀ B hδ_pos.ne').symm
        _ ≤ |δ| * |t| := mul_le_mul_of_nonneg_left habs_t hδ_pos.le
    have hu_t0 : u t 0 = c + δ * t := by
      rw [hu_eq t ht_T₀ 0, lagrangianQuadraticPotential_apply]
      simp [δ]
    have htri : |δ * t| ≤ |u t 0| + |c| := by
      calc |δ * t| = |(c + δ * t) - c| := by ring_nf
        _ ≤ |c + δ * t| + |c| := abs_sub _ _
        _ = |u t 0| + |c| := by rw [hu_t0]
    have hM : |u t 0| ≤ max M₀ 0 := (hT₁ t ht_T₁).trans (le_max_left _ _)
    dsimp only [B] at hprod_ge
    linarith
  refine ⟨A, b, c, hA_symm, hA_psd, hangle, hA_hess, fun t ht x ↦ ⟨?_, hu_eq t ht x⟩⟩
  rw [hu_eq t ht x, lagrangianQuadraticPotential_def, hangle, sub_self, zero_mul, add_zero]

/-- **Stationary quadratic rigidity under bounded Hessian and `EReal` antiquity `limsup` growth**:
combining `exists_quadratic_bound_of_antiquity_limsup` at $z = 0$ with
`quadratic_polynomial_of_ancient_hessian_bound` yields a stationary quadratic polynomial across all
dimensions $n \ge 0$. -/
theorem quadratic_polynomial_of_ancient_hessian_bound_and_limsup {n : ℕ} {Θ₀ T₀ Λ R₀ c₀ : ℝ}
    (hΛ : 0 ≤ Λ) (hR₀ : 0 < R₀) (hc₀ : 0 < c₀) {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsAncientLagrangianPotentialFlow Θ₀ T₀ u)
    (hu_psd : ∀ t ≤ T₀, ∀ x : EuclideanSpace ℝ (Fin n),
      (TauCeti.PDE.spatialHessianMatrix u t x).PosSemidef)
    (hu_bd : ∀ t ≤ T₀, ∀ x : EuclideanSpace ℝ (Fin n), ∀ i j : Fin n,
      |TauCeti.PDE.spatialHessianMatrix u t x i j| ≤ Λ)
    (hgrowth : Filter.limsup
      (fun t : ℝ ↦ ⨆ x : EuclideanSpace ℝ (Fin n),
        ((|u t x| / (‖x‖ ^ 2 + R₀) : ℝ) : EReal))
      Filter.atBot < (c₀ : EReal)) :
    ∃ (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (c : ℝ),
      A.IsSymm ∧ A.PosSemidef ∧ lagrangianHessianAngle A = Θ₀ ∧
      (∀ t ≤ T₀, ∀ x : EuclideanSpace ℝ (Fin n),
        TauCeti.PDE.spatialHessianMatrix u t x = A) ∧
      ∀ t ≤ T₀, ∀ x : EuclideanSpace ℝ (Fin n),
        u t x = c + ⟪b, x⟫ + (2⁻¹ : ℝ) * TauCeti.PDE.quadForm A x ∧
          u t x = lagrangianQuadraticPotential A b c Θ₀ t x := by
  obtain ⟨θ, _, _, T₁, hT₁⟩ := exists_quadratic_bound_of_antiquity_limsup hR₀ hc₀ hgrowth
  refine quadratic_polynomial_of_ancient_hessian_bound (M₀ := θ * R₀) hΛ hu hu_psd hu_bd
    ⟨T₁, fun t ht ↦ ?_⟩
  simpa using hT₁ t ht 0

end StationaryQuadraticRigidity

/-! ### Active non-vacuity witness on `Fin 2` -/

section Fin2Witness

/-- **Active non-vacuity witness on `Fin 2`**: the anisotropic strictly convex stationary
quadratic potential on $\mathbb{R} \times \mathbb{R}^2$ with
$A = \mathrm{diag}(\frac{1}{500}, \frac{1}{250})$, $b = \frac{1}{500} e_0$, $c = \frac{1}{1000}$,
and $\Theta_0 = \Theta(A)$ actively satisfies the blowdown evaluation, the ball supremum comparison
`lagrangianBlowdown_sup_ball_le` at $\lambda = 2$, the antiquity `EReal` `limsup` smallness bound
and `exists_scale_shiftedBlowdown_abs_le_one` with $R_0 = 1$, and
`quadratic_polynomial_of_ancient_hessian_bound`. -/
theorem lagrangianBlowdown_fin2_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 500, 1 / 250]
    let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 500)
    let Θ₀ : ℝ := lagrangianHessianAngle A
    let u := lagrangianQuadraticPotential A b (1 / 1000) Θ₀
    let R₁ : ℝ := 6 * Real.sqrt (2 : ℝ) + 1
    A.PosDef ∧
    IsAncientLagrangianPotentialFlow Θ₀ 0 u ∧
    lagrangianBlowdown u 0 0 2 0 0 = 1 / 4000 ∧
    sSup ((fun x ↦ |lagrangianBlowdown u 0 0 2 (-1 / (2 : ℝ)) x|) '' Metric.ball 0 R₁) ≤
      (1 / (2 : ℝ) ^ 2) *
        sSup ((fun z ↦ |u (0 - (2 : ℝ) ^ 2 * (1 / (2 : ℝ))) z|) ''
          Metric.ball 0 (R₁ * (2 + ‖(0 : EuclideanSpace ℝ (Fin 2))‖))) ∧
    Filter.limsup
      (fun t : ℝ ↦ ⨆ x : EuclideanSpace ℝ (Fin 2),
        ((|u t x| / (‖x‖ ^ 2 + 1) : ℝ) : EReal))
      Filter.atBot < ((1 / (6 * Real.sqrt (2 : ℝ) + 2) ^ 2 : ℝ) : EReal) ∧
    (∃ lam : ℝ, 0 < lam ∧ (0 : ℝ) - lam ^ 2 / (2 : ℝ) ≤ 0 ∧
      ∀ y ∈ Metric.ball 0 (2 * (3 * Real.sqrt (2 : ℝ)) + 1),
        -1 ≤ lagrangianShiftedBlowdown 2 u 0 0 lam 0 y ∧
          lagrangianShiftedBlowdown 2 u 0 0 lam 0 y ≤ 1) ∧
    (∃ (A' : Matrix (Fin 2) (Fin 2) ℝ) (b' : EuclideanSpace ℝ (Fin 2)) (c' : ℝ),
      A'.IsSymm ∧ A'.PosSemidef ∧ lagrangianHessianAngle A' = Θ₀ ∧
      ∀ t ≤ (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin 2),
        u t x = c' + ⟪b', x⟫ + (2⁻¹ : ℝ) * TauCeti.PDE.quadForm A' x) := by
  intro A b Θ₀ u R₁
  have hA_symm : A.IsSymm := Matrix.isSymm_diagonal _
  have hA_pd : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hu_flow : IsAncientLagrangianPotentialFlow Θ₀ 0 u :=
    isAncientLagrangianPotentialFlow_lagrangianQuadraticPotential hA_symm b (1 / 1000) Θ₀ 0
  have hbd_val : lagrangianBlowdown u 0 0 2 0 0 = 1 / 4000 := by
    simp only [u, Θ₀, lagrangianBlowdown_apply, lagrangianQuadraticPotential_apply,
      inner_zero_right, PiLp.zero_apply, mul_zero, add_zero, smul_zero, sub_self,
      Finset.sum_const_zero]
    norm_num
  obtain ⟨_, _, _, _, hsup_le⟩ :=
    lagrangianBlowdown_sup_ball_le (n := 2) (by decide) (by norm_num : (0 : ℝ) < 2) hu_flow
      le_rfl 0
  have hpt_bd : ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2),
      |u t x| / (‖x‖ ^ 2 + 1) ≤ 1 / 200 := fun t x ↦ by
    have hnorm_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have hx0_abs : 2 * |x 0| ≤ x 0 ^ 2 + 1 := by
      rcases le_total 0 (x 0) with hx0 | hx0
      · rw [abs_of_nonneg hx0]; nlinarith [sq_nonneg (x 0 - 1)]
      · rw [abs_of_nonpos hx0]; nlinarith [sq_nonneg (x 0 + 1)]
    have hu_eq : u t x = 1 / 1000 + (1 / 500) * x 0 + (1 / 1000) * x 0 ^ 2 +
        (1 / 500) * x 1 ^ 2 := by
      simp [u, Θ₀, A, b, lagrangianQuadraticPotential_apply, PiLp.inner_apply, Fin.sum_univ_two,
        Matrix.diagonal_apply, EuclideanSpace.single]
      ring
    have habs_u : |u t x| ≤ (1 / 200) * (‖x‖ ^ 2 + 1) := by
      rw [hu_eq, hnorm_sq]
      have h1 := abs_add_le
        (1 / 1000 + (1 / 500) * x 0 + (1 / 1000) * x 0 ^ 2) ((1 / 500) * x 1 ^ 2)
      have h2 := abs_add_le (1 / 1000 + (1 / 500) * x 0) ((1 / 1000) * x 0 ^ 2)
      have h3 := abs_add_le (1 / 1000 : ℝ) ((1 / 500) * x 0)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 500)] at h3
      rw [abs_of_nonneg (by positivity : 0 ≤ (1 / 1000 : ℝ) * x 0 ^ 2)] at h2
      rw [abs_of_nonneg (by positivity : 0 ≤ (1 / 500 : ℝ) * x 1 ^ 2)] at h1
      have h4 : |(1 / 1000 : ℝ)| = 1 / 1000 := by norm_num
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    exact (div_le_iff₀ (by positivity)).mpr habs_u
  have hlimsup_le : Filter.limsup
      (fun t : ℝ ↦ ⨆ x : EuclideanSpace ℝ (Fin 2),
        ((|u t x| / (‖x‖ ^ 2 + 1) : ℝ) : EReal)) Filter.atBot ≤ ((1 / 200 : ℝ) : EReal) :=
    Filter.limsup_le_of_le (by isBoundedDefault) (Filter.Eventually.of_forall fun t ↦
      iSup_le fun x ↦ EReal.coe_le_coe_iff.mpr (hpt_bd t x))
  have hsqrt2_lt : Real.sqrt (2 : ℝ) < 3 / 2 :=
    (Real.sqrt_lt' (by positivity)).mpr (by norm_num)
  have hconst_lt : ((1 / 200 : ℝ) : EReal) <
      ((1 / (6 * Real.sqrt (2 : ℝ) + 2) ^ 2 : ℝ) : EReal) := by
    rw [EReal.coe_lt_coe_iff]
    have hsq_lt : (6 * Real.sqrt (2 : ℝ) + 2) ^ 2 < 200 := by
      have hpos : 0 ≤ 6 * Real.sqrt (2 : ℝ) + 2 := by positivity
      nlinarith
    exact one_div_lt_one_div_of_lt (by positivity) hsq_lt
  have hgrowth : Filter.limsup
      (fun t : ℝ ↦ ⨆ x : EuclideanSpace ℝ (Fin 2),
        ((|u t x| / (‖x‖ ^ 2 + 1) : ℝ) : EReal)) Filter.atBot <
      ((1 / (6 * Real.sqrt (2 : ℝ) + 2) ^ 2 : ℝ) : EReal) :=
    hlimsup_le.trans_lt hconst_lt
  obtain ⟨A', b', c', hA'_symm, hA'_psd, hA'_ang, _, hA'_eq⟩ :=
    quadratic_polynomial_of_ancient_hessian_bound_and_limsup (Λ := 1 / 250) (by norm_num)
      zero_lt_one (by positivity) hu_flow
      (fun t _ x ↦ by
        dsimp only [u]; rw [spatialHessianMatrix_lagrangianQuadraticPotential hA_symm]
        exact hA_pd.posSemidef)
      (fun t _ x i j ↦ by
        dsimp only [u]; rw [spatialHessianMatrix_lagrangianQuadraticPotential hA_symm]
        fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.diagonal_apply])
      hgrowth
  exact ⟨hA_pd, hu_flow, hbd_val, by simpa only [Nat.cast_ofNat] using hsup_le, hgrowth,
    exists_scale_shiftedBlowdown_abs_le_one (n := 2) (by decide) zero_lt_one hgrowth 0 0,
    ⟨A', b', c', hA'_symm, hA'_psd, hA'_ang, fun t ht x ↦ (hA'_eq t ht x).1⟩⟩

end Fin2Witness

end Papers.arxiv_2407_12733
end
