module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin McInroe, Robert J. Full, Daniel E.
   Koditschek, Yuliy Baryshnikov, "Global dynamical structures from infinitesimal data",
   arXiv:2410.02111 (v1), https://arxiv.org/abs/2410.02111. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Fiberwise Distance Estimator and Error Bounds (`arXiv:2410.02111v1`)

This module formalizes the core mathematical theory of the Vielbein Recovery of Templates (VERT)
framework from McInroe, Full, Koditschek, and Baryshnikov (`arXiv:2410.02111v1`), proving
coordinate invariance and two-sided accuracy bounds for the fiberwise distance estimator near a
normally attracting invariant submanifold.

## Main declarations

* `fiberwiseDistanceEstimator`: the fiberwise distance estimator $f(z) = \Vert H(z) v(z) \Vert$,
  where $H(z) = D_z v$ is the Fréchet derivative of the vector field $v$.
* `fiberwiseDistanceEstimator_conj_linearIsometryEquiv`: invariance of $f$ under linear
  isometries (orthogonal frame / vielbein transformations).
* `linearizedLocalField` and `localDecomposedField`: the local coordinate splitting
  $v(x, y) = (u_0, A_1 y) + B(x, y)$ near a point $x_*$ on the invariant submanifold.
* `fderiv_localDecomposedField`: decomposition of the Jacobian $H(x_*, y_*)$ into the vertical
  block $\mathrm{diag}(0, A_1)$ and the residual Jacobian $G(x_*, y_*) = D_z B(x_*, y_*)$.
* `verticalLowerBoundOfEquiv`: the lower contraction bound $\Vert A_1^{-1} \Vert^{-1}$ for an
  invertible vertical operator $A_1$.
* `errorBound`: the residual error bound $E(\rho) = C_G ((2 C_+ + C_G)\rho + v_0)$.
* `fiberwiseDistanceEstimator_bounds` and `fiberwiseDistanceEstimator_bounds_of_equiv`: the
  two-sided error bounds $C_-^2 \Vert y_* \Vert - E(\Vert y_* \Vert) \le f(z_*) \le
  C_+^2 \Vert y_* \Vert + E(\Vert y_* \Vert)$.

## Source correspondence

* `fiberwiseDistanceEstimator` corresponds to Definition 1.
* `localDecomposedField` and `fderiv_localDecomposedField` correspond to Eq. (3) and the
  Jacobian expansion in Appendix A.
* `verticalLowerBoundOfEquiv` corresponds to the contraction constant $C_-$ in Definition 2.
* `errorBound` corresponds to Definition 3.
* `fiberwiseDistanceEstimator_bounds` corresponds to Theorem 1 and its
  proof in Appendix A.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_02111

section DistanceEstimator

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The fiberwise distance estimator $f(z) := \Vert H(z) v(z) \Vert$ of a vector field $v$ at
a state $z$, where $H(z) = D_z v$ is the Fréchet derivative of $v$ at $z$ (Definition 1). -/
noncomputable def fiberwiseDistanceEstimator (v : E → E) (z : E) : ℝ :=
  ‖fderiv ℝ v z (v z)‖

/-- Unfolding lemma for `fiberwiseDistanceEstimator`. -/
theorem fiberwiseDistanceEstimator_def (v : E → E) (z : E) :
    fiberwiseDistanceEstimator v z = ‖fderiv ℝ v z (v z)‖ := rfl

/-- The fiberwise distance estimator is always nonnegative. -/
@[simp]
theorem fiberwiseDistanceEstimator_nonneg (v : E → E) (z : E) :
    0 ≤ fiberwiseDistanceEstimator v z :=
  norm_nonneg _

/-- At any equilibrium point where $v(z) = 0$, the fiberwise distance estimator vanishes. -/
theorem fiberwiseDistanceEstimator_of_eq_zero {v : E → E} {z : E} (hv : v z = 0) :
    fiberwiseDistanceEstimator v z = 0 := by
  simp [fiberwiseDistanceEstimator, hv]

/-- Coordinate invariance of the fiberwise distance estimator under orthogonal / linear isometric
changes of coordinates $\Phi : E \simeqₗᵢ[\mathbb{R}] F$ (vielbein frame changes). -/
theorem fiberwiseDistanceEstimator_conj_linearIsometryEquiv
    (Φ : E ≃ₗᵢ[ℝ] F) {v : E → E} {z : E} (hv : DifferentiableAt ℝ v z) :
    fiberwiseDistanceEstimator (fun w ↦ Φ (v (Φ.symm w))) (Φ z) =
      fiberwiseDistanceEstimator v z := by
  let e : E ≃L[ℝ] F := Φ.toContinuousLinearEquiv
  have he_apply : ∀ x : E, e x = Φ x := fun _ ↦ rfl
  have h_eq : (fun w ↦ Φ (v (Φ.symm w))) = (e : E → F) ∘ (v ∘ (e.symm : F → E)) := by
    ext w
    rfl
  have hfderiv_left :
      fderiv ℝ ((e : E → F) ∘ (v ∘ (e.symm : F → E))) (e z) =
        (e : E →L[ℝ] F).comp (fderiv ℝ (v ∘ (e.symm : F → E)) (e z)) :=
    e.comp_fderiv
  have hfderiv_right :
      fderiv ℝ (v ∘ (e.symm : F → E)) (e z) =
        (fderiv ℝ v (e.symm (e z))).comp (fderiv ℝ (e.symm : F → E) (e z)) :=
    fderiv_comp (e z) (by simpa [ContinuousLinearEquiv.symm_apply_apply] using hv)
      e.symm.differentiableAt
  rw [fiberwiseDistanceEstimator, h_eq, ← he_apply z, hfderiv_left, hfderiv_right]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearEquiv.fderiv, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, fiberwiseDistanceEstimator_def]
  have hinner : e.symm (Φ (v (Φ.symm (e z)))) = v z := by
    rw [← he_apply, ContinuousLinearEquiv.symm_apply_apply, he_apply, Φ.symm_apply_apply]
  rw [hinner, he_apply, Φ.norm_map]

end DistanceEstimator

section LocalFieldDefs

variable {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The idealized local vector field $(x, y) \mapsto (u_0, A_1 y)$ on a product chart
$X \times Y$ with constant horizontal drift $u_0 \in X$ and linear vertical contraction
$A_1 : Y \toL[\mathbb{R}] Y$ (Eq. (3) with $B = 0$). -/
def linearizedLocalField (u₀ : X) (A₁ : Y →L[ℝ] Y) (p : X × Y) : X × Y :=
  (u₀, A₁ p.2)

/-- Unfolding lemma for `linearizedLocalField`. -/
theorem linearizedLocalField_def (u₀ : X) (A₁ : Y →L[ℝ] Y) (p : X × Y) :
    linearizedLocalField u₀ A₁ p = (u₀, A₁ p.2) := rfl

@[simp]
theorem linearizedLocalField_apply (u₀ : X) (A₁ : Y →L[ℝ] Y) (p : X × Y) :
    linearizedLocalField u₀ A₁ p = (u₀, A₁ p.2) := rfl

/-- The perturbed local vector field $v(x, y) = (u_0, A_1 y) + B(x, y)$ on a product chart
$X \times Y$ near an invariant submanifold $\{y = 0\}$ (Eq. (3)). -/
def localDecomposedField [Add X] (u₀ : X) (A₁ : Y →L[ℝ] Y) (B : X × Y → X × Y)
    (p : X × Y) : X × Y :=
  linearizedLocalField u₀ A₁ p + B p

/-- Unfolding lemma for `localDecomposedField`. -/
theorem localDecomposedField_def [Add X] (u₀ : X) (A₁ : Y →L[ℝ] Y) (B : X × Y → X × Y)
    (p : X × Y) :
    localDecomposedField u₀ A₁ B p = (u₀, A₁ p.2) + B p := rfl

@[simp]
theorem localDecomposedField_apply [Add X] (u₀ : X) (A₁ : Y →L[ℝ] Y) (B : X × Y → X × Y)
    (p : X × Y) :
    localDecomposedField u₀ A₁ B p = (u₀, A₁ p.2) + B p := rfl

/-- Componentwise local vector field $v(x, y) = (u_0 + S(x, y), A_1 y + T(x, y))$ on a product
chart $X \times Y$ (Eq. (3)). -/
def localDecomposedFieldOfSplit [Add X] (u₀ : X) (A₁ : Y →L[ℝ] Y)
    (S : X × Y → X) (T : X × Y → Y) (p : X × Y) : X × Y :=
  (u₀ + S p, A₁ p.2 + T p)

/-- Equivalence between the componentwise split $(S, T)$ and the combined residual
$B(x, y) = (S(x, y), T(x, y))$ in Eq. (3). -/
theorem localDecomposedFieldOfSplit_eq [Add X] (u₀ : X) (A₁ : Y →L[ℝ] Y)
    (S : X × Y → X) (T : X × Y → Y) :
    localDecomposedFieldOfSplit u₀ A₁ S T =
      localDecomposedField u₀ A₁ (fun p ↦ (S p, T p)) := by
  ext p <;> simp [localDecomposedFieldOfSplit]

end LocalFieldDefs

section LocalDecomposition

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The block-diagonal linear operator $\mathrm{diag}(0, A_1)$ on $X \times Y$ acting trivially
on the horizontal coordinate and by $A_1$ on the vertical coordinate. -/
def verticalBlockCLM (A₁ : Y →L[ℝ] Y) : (X × Y) →L[ℝ] (X × Y) :=
  ContinuousLinearMap.prod 0 (A₁.comp (ContinuousLinearMap.snd ℝ X Y))

@[simp]
theorem verticalBlockCLM_apply (A₁ : Y →L[ℝ] Y) (p : X × Y) :
    (verticalBlockCLM A₁ : (X × Y) →L[ℝ] (X × Y)) p = (0, A₁ p.2) := rfl

/-- Norm of `verticalBlockCLM A₁` applied to `(x, y)` equals `‖A₁ y‖`. -/
theorem norm_verticalBlockCLM_apply (A₁ : Y →L[ℝ] Y) (p : X × Y) :
    ‖(verticalBlockCLM A₁ : (X × Y) →L[ℝ] (X × Y)) p‖ = ‖A₁ p.2‖ := by
  simp [verticalBlockCLM, Prod.norm_def]

/-- If $\Vert A_1 \Vert \le C_+$ with $0 \le C_+$, then
$\Vert \mathrm{diag}(0, A_1) \Vert \le C_+$. -/
theorem norm_verticalBlockCLM_le
    {A₁ : Y →L[ℝ] Y} {C_plus : ℝ} (hC : 0 ≤ C_plus) (hA : ‖A₁‖ ≤ C_plus) :
    ‖(verticalBlockCLM A₁ : (X × Y) →L[ℝ] (X × Y))‖ ≤ C_plus := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun p ↦ ?_
  rw [norm_verticalBlockCLM_apply]
  calc
    ‖A₁ p.2‖ ≤ ‖A₁‖ * ‖p.2‖ := A₁.le_opNorm p.2
    _ ≤ C_plus * ‖p.2‖ := mul_le_mul_of_nonneg_right hA (norm_nonneg _)
    _ ≤ C_plus * ‖p‖ := mul_le_mul_of_nonneg_left (norm_snd_le p) hC

/-- Strict Fréchet differentiability of the idealized local vector field
$(x, y) \mapsto (u_0, A_1 y)$ with derivative $\mathrm{diag}(0, A_1)$. -/
theorem hasFDerivAt_linearizedLocalField (u₀ : X) (A₁ : Y →L[ℝ] Y) (p : X × Y) :
    HasFDerivAt (linearizedLocalField u₀ A₁) (verticalBlockCLM A₁) p := by
  have h1 : HasFDerivAt (fun _ : X × Y ↦ u₀) (0 : (X × Y) →L[ℝ] X) p := hasFDerivAt_const u₀ p
  have h2 : HasFDerivAt (fun q : X × Y ↦ A₁ q.2)
      (A₁.comp (ContinuousLinearMap.snd ℝ X Y)) p :=
    A₁.hasFDerivAt.comp p hasFDerivAt_snd
  exact h1.prodMk h2

/-- The Fréchet derivative of `linearizedLocalField u₀ A₁` is `verticalBlockCLM A₁`. -/
@[simp]
theorem fderiv_linearizedLocalField (u₀ : X) (A₁ : Y →L[ℝ] Y) (p : X × Y) :
    fderiv ℝ (linearizedLocalField u₀ A₁) p = verticalBlockCLM A₁ :=
  (hasFDerivAt_linearizedLocalField u₀ A₁ p).fderiv

/-- Jacobian decomposition $H(p) = \mathrm{diag}(0, A_1) + G(p)$ for the local vector field
$v(p) = (u_0, A_1 y) + B(p)$ whenever $B$ is Fréchet differentiable at $p$. -/
theorem fderiv_localDecomposedField {u₀ : X} {A₁ : Y →L[ℝ] Y} {B : X × Y → X × Y}
    {p : X × Y} (hB : DifferentiableAt ℝ B p) :
    fderiv ℝ (localDecomposedField u₀ A₁ B) p = verticalBlockCLM A₁ + fderiv ℝ B p := by
  have hlin : DifferentiableAt ℝ (linearizedLocalField u₀ A₁) p :=
    (hasFDerivAt_linearizedLocalField u₀ A₁ p).differentiableAt
  exact (fderiv_add (f := linearizedLocalField u₀ A₁) (g := B) hlin hB).trans
    (by rw [fderiv_linearizedLocalField])

/-- In the ideal linear setting ($B = 0$), the fiberwise distance estimator equals
$\Vert A_1^2 y \Vert$. -/
theorem fiberwiseDistanceEstimator_linearizedLocalField
    (u₀ : X) (A₁ : Y →L[ℝ] Y) (p : X × Y) :
    fiberwiseDistanceEstimator (linearizedLocalField u₀ A₁) p = ‖A₁ (A₁ p.2)‖ := by
  rw [fiberwiseDistanceEstimator, fderiv_linearizedLocalField, linearizedLocalField,
    verticalBlockCLM_apply, Prod.norm_def]
  simp

/-- Two-sided linear scaling bounds for the fiberwise distance estimator in the ideal linear
setting ($B = 0$) when $C_- \Vert y \Vert \le \Vert A_1 y \Vert \le C_+ \Vert y \Vert$. -/
theorem fiberwiseDistanceEstimator_linearizedLocalField_bounds
    {u₀ : X} {A₁ : Y →L[ℝ] Y} {C_minus C_plus : ℝ}
    (hC_minus : 0 ≤ C_minus)
    (hA_lower : ∀ y : Y, C_minus * ‖y‖ ≤ ‖A₁ y‖)
    (hA_upper : ∀ y : Y, ‖A₁ y‖ ≤ C_plus * ‖y‖)
    (p : X × Y) :
    C_minus ^ 2 * ‖p.2‖ ≤ fiberwiseDistanceEstimator (linearizedLocalField u₀ A₁) p ∧
      fiberwiseDistanceEstimator (linearizedLocalField u₀ A₁) p ≤ C_plus ^ 2 * ‖p.2‖ := by
  rw [fiberwiseDistanceEstimator_linearizedLocalField]
  constructor
  · calc
      C_minus ^ 2 * ‖p.2‖ = C_minus * (C_minus * ‖p.2‖) := by ring
      _ ≤ C_minus * ‖A₁ p.2‖ := mul_le_mul_of_nonneg_left (hA_lower p.2) hC_minus
      _ ≤ ‖A₁ (A₁ p.2)‖ := hA_lower (A₁ p.2)
  · by_cases hp2 : ‖p.2‖ = 0
    · have hp2_zero : p.2 = 0 := norm_eq_zero.mp hp2
      simp [hp2_zero]
    · have hp2_pos : 0 < ‖p.2‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp2)
      have hC_plus : 0 ≤ C_plus :=
        nonneg_of_mul_nonneg_left ((norm_nonneg (A₁ p.2)).trans (hA_upper p.2)) hp2_pos
      calc
        ‖A₁ (A₁ p.2)‖ ≤ C_plus * ‖A₁ p.2‖ := hA_upper (A₁ p.2)
        _ ≤ C_plus * (C_plus * ‖p.2‖) := mul_le_mul_of_nonneg_left (hA_upper p.2) hC_plus
        _ = C_plus ^ 2 * ‖p.2‖ := by ring

/-- The lower vertical contraction modulus $C_-(A_1) := \Vert A_1^{-1} \Vert^{-1}$ for an
invertible vertical operator $A_1 : Y \simeqL[\mathbb{R}] Y$ (Definition 2). -/
noncomputable def verticalLowerBoundOfEquiv (A₁ : Y ≃L[ℝ] Y) : ℝ :=
  ‖(A₁.symm : Y →L[ℝ] Y)‖⁻¹

/-- Unfolding lemma for `verticalLowerBoundOfEquiv`. -/
theorem verticalLowerBoundOfEquiv_def (A₁ : Y ≃L[ℝ] Y) :
    verticalLowerBoundOfEquiv A₁ = ‖(A₁.symm : Y →L[ℝ] Y)‖⁻¹ := rfl

/-- The lower vertical contraction modulus is nonnegative. -/
@[simp]
theorem verticalLowerBoundOfEquiv_nonneg (A₁ : Y ≃L[ℝ] Y) :
    0 ≤ verticalLowerBoundOfEquiv A₁ :=
  inv_nonneg.mpr (norm_nonneg _)

/-- For an invertible vertical operator $A_1 : Y \simeqL[\mathbb{R}] Y$, every $y \in Y$
satisfies $\Vert A_1^{-1} \Vert^{-1} \Vert y \Vert \le \Vert A_1 y \Vert$ (Definition 2). -/
theorem verticalLowerBoundOfEquiv_mul_norm_le (A₁ : Y ≃L[ℝ] Y) (y : Y) :
    verticalLowerBoundOfEquiv A₁ * ‖y‖ ≤ ‖A₁ y‖ := by
  rw [verticalLowerBoundOfEquiv]
  by_cases hnorm : ‖(A₁.symm : Y →L[ℝ] Y)‖ = 0
  · simp [hnorm]
  · have hpos : 0 < ‖(A₁.symm : Y →L[ℝ] Y)‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnorm)
    have hy : ‖y‖ ≤ ‖(A₁.symm : Y →L[ℝ] Y)‖ * ‖A₁ y‖ := by
      calc
        ‖y‖ = ‖A₁.symm (A₁ y)‖ := by simp
        _ ≤ ‖(A₁.symm : Y →L[ℝ] Y)‖ * ‖A₁ y‖ :=
          (A₁.symm : Y →L[ℝ] Y).le_opNorm (A₁ y)
    rw [inv_mul_eq_div, div_le_iff₀ hpos]
    simpa [mul_comm] using hy

/-- On any nontrivial vertical fiber $Y$, the lower contraction modulus satisfies
$\Vert A_1^{-1} \Vert^{-1} \le \Vert A_1 \Vert$, i.e. $C_- \le C_+$ (Definition 2). -/
theorem verticalLowerBoundOfEquiv_le_norm [Nontrivial Y] (A₁ : Y ≃L[ℝ] Y) :
    verticalLowerBoundOfEquiv A₁ ≤ ‖(A₁ : Y →L[ℝ] Y)‖ := by
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have h1 : verticalLowerBoundOfEquiv A₁ * ‖y‖ ≤ ‖A₁ y‖ :=
    verticalLowerBoundOfEquiv_mul_norm_le A₁ y
  have h2 : ‖A₁ y‖ ≤ ‖(A₁ : Y →L[ℝ] Y)‖ * ‖y‖ :=
    (A₁ : Y →L[ℝ] Y).le_opNorm y
  exact le_of_mul_le_mul_right (h1.trans h2) hy_pos

/-- Mean value bound on the residual vector field $B(x, y)$ over a convex neighborhood $U$
containing $(x_*, 0)$: when $B(x_*, 0) = 0$ and $\Vert D_z B \Vert \le C_G$ on $U$,
$\Vert B(x, y) \Vert \le C_G (\Vert y \Vert + \Vert x - x_* \Vert)$ (Appendix A). -/
theorem norm_residual_sub_le_of_convex
    {U : Set (X × Y)} (hU : Convex ℝ U)
    {x_star : X} (hx_star : (x_star, (0 : Y)) ∈ U)
    {B : X × Y → X × Y} (hB_zero : B (x_star, 0) = 0)
    (hB_diff : ∀ q ∈ U, DifferentiableAt ℝ B q)
    {C_G : ℝ} (hG_bound : ∀ q ∈ U, ‖fderiv ℝ B q‖ ≤ C_G)
    {p : X × Y} (hp : p ∈ U) :
    ‖B p‖ ≤ C_G * (‖p.2‖ + ‖p.1 - x_star‖) := by
  have hC_G : 0 ≤ C_G := (norm_nonneg _).trans (hG_bound (x_star, 0) hx_star)
  have hmvt : ‖B p - B (x_star, 0)‖ ≤ C_G * ‖p - (x_star, 0)‖ :=
    hU.norm_image_sub_le_of_norm_fderiv_le hB_diff hG_bound hx_star hp
  rw [hB_zero, sub_zero] at hmvt
  have hdist : ‖p - (x_star, 0)‖ ≤ ‖p.2‖ + ‖p.1 - x_star‖ := by
    rw [Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_zero]
    exact max_le (le_add_of_nonneg_left (norm_nonneg _))
      (le_add_of_nonneg_right (norm_nonneg _))
  exact hmvt.trans (mul_le_mul_of_nonneg_left hdist hC_G)

/-- Fiberwise specialization of the mean value bound at $x = x_*$:
$\Vert B(x_*, y_*) \Vert \le C_G \Vert y_* \Vert$ (Appendix A). -/
theorem norm_residual_fiber_le_of_convex
    {U : Set (X × Y)} (hU : Convex ℝ U)
    {x_star : X} {y_star : Y}
    (hx_star : (x_star, (0 : Y)) ∈ U) (hz_star : (x_star, y_star) ∈ U)
    {B : X × Y → X × Y} (hB_zero : B (x_star, 0) = 0)
    (hB_diff : ∀ q ∈ U, DifferentiableAt ℝ B q)
    {C_G : ℝ} (hG_bound : ∀ q ∈ U, ‖fderiv ℝ B q‖ ≤ C_G) :
    ‖B (x_star, y_star)‖ ≤ C_G * ‖y_star‖ := by
  have h := norm_residual_sub_le_of_convex hU hx_star hB_zero hB_diff hG_bound hz_star
  simpa using h

/-- The error bound function $E(\rho) := C_G ((2 C_+ + C_G) \rho + v_0)$ quantifying the
deviation of the fiberwise distance estimator from the ideal linear scaling (Definition 3). -/
def errorBound (C_G C_plus v₀ ρ : ℝ) : ℝ :=
  C_G * ((2 * C_plus + C_G) * ρ + v₀)

/-- Unfolding lemma for `errorBound`. -/
theorem errorBound_def (C_G C_plus v₀ ρ : ℝ) :
    errorBound C_G C_plus v₀ ρ = C_G * ((2 * C_plus + C_G) * ρ + v₀) := rfl

/-- The error bound $E(\rho)$ is nonnegative whenever $C_G, C_+, v_0, \rho \ge 0$. -/
theorem errorBound_nonneg {C_G C_plus v₀ ρ : ℝ}
    (hG : 0 ≤ C_G) (hplus : 0 ≤ C_plus) (hv : 0 ≤ v₀) (hρ : 0 ≤ ρ) :
    0 ≤ errorBound C_G C_plus v₀ ρ := by
  rw [errorBound]
  positivity

/-- Quadratic expansion of the error bound in $C_G$:
$E(\rho) = C_G^2 \rho + (2 C_+ \rho + v_0) C_G$. -/
theorem errorBound_eq_quadratic (C_G C_plus v₀ ρ : ℝ) :
    errorBound C_G C_plus v₀ ρ = C_G ^ 2 * ρ + (2 * C_plus * ρ + v₀) * C_G := by
  rw [errorBound]
  ring

/-- Monotonicity of `errorBound` with respect to the fiber distance $\rho$. -/
theorem errorBound_mono_radius {C_G C_plus v₀ ρ₁ ρ₂ : ℝ}
    (hG : 0 ≤ C_G) (hplus : 0 ≤ C_plus) (hρ : ρ₁ ≤ ρ₂) :
    errorBound C_G C_plus v₀ ρ₁ ≤ errorBound C_G C_plus v₀ ρ₂ := by
  rw [errorBound, errorBound]
  refine mul_le_mul_of_nonneg_left ?_ hG
  have hcoeff : 0 ≤ 2 * C_plus + C_G := by linarith
  nlinarith

/-- Core algebraic and differential estimate for Theorem 1:
given the residual bound $\Vert B(x_*, y_*) \Vert \le C_G \Vert y_* \Vert$ at
$z_* = (x_*, y_*)$, the fiberwise distance estimator satisfies
$C_-^2 \Vert y_* \Vert - E(\Vert y_* \Vert) \le f(z_*) \le
C_+^2 \Vert y_* \Vert + E(\Vert y_* \Vert)$. -/
theorem fiberwiseDistanceEstimator_bounds_of_residual_bound
    {u₀ : X} {A₁ : Y →L[ℝ] Y} {B : X × Y → X × Y}
    {x_star : X} {y_star : Y}
    {C_G C_minus C_plus v₀ : ℝ}
    (hC_G : 0 ≤ C_G)
    (hC_minus : 0 ≤ C_minus)
    (hC_plus : 0 ≤ C_plus)
    (hu₀ : ‖u₀‖ ≤ v₀)
    (hA_op : ‖A₁‖ ≤ C_plus)
    (hA_lower : ∀ y : Y, C_minus * ‖y‖ ≤ ‖A₁ y‖)
    (hB_diff : DifferentiableAt ℝ B (x_star, y_star))
    (hG_at : ‖fderiv ℝ B (x_star, y_star)‖ ≤ C_G)
    (hB_val : ‖B (x_star, y_star)‖ ≤ C_G * ‖y_star‖) :
    C_minus ^ 2 * ‖y_star‖ - errorBound C_G C_plus v₀ ‖y_star‖ ≤
        fiberwiseDistanceEstimator (localDecomposedField u₀ A₁ B) (x_star, y_star) ∧
      fiberwiseDistanceEstimator (localDecomposedField u₀ A₁ B) (x_star, y_star) ≤
        C_plus ^ 2 * ‖y_star‖ + errorBound C_G C_plus v₀ ‖y_star‖ := by
  set z_star : X × Y := (x_star, y_star)
  set D₀ : (X × Y) →L[ℝ] (X × Y) := verticalBlockCLM A₁
  set G : (X × Y) →L[ℝ] (X × Y) := fderiv ℝ B z_star
  set w₀ : X × Y := (u₀, 0)
  set w₁ : X × Y := (0, A₁ y_star)
  set b : X × Y := B z_star
  have hv_split : localDecomposedField u₀ A₁ B z_star = w₀ + w₁ + b := by
    ext <;> simp [localDecomposedField, linearizedLocalField, z_star, w₀, w₁, b]
  have hH_split : fderiv ℝ (localDecomposedField u₀ A₁ B) z_star = D₀ + G :=
    fderiv_localDecomposedField hB_diff
  have hD₀_w₀ : D₀ w₀ = 0 := by
    simp [D₀, w₀]
  have hD₀_w₁ : D₀ w₁ = (0, A₁ (A₁ y_star)) := by
    simp [D₀, w₁]
  set errVec : X × Y := D₀ b + G w₀ + G w₁ + G b
  have hHv_expand :
      fderiv ℝ (localDecomposedField u₀ A₁ B) z_star (localDecomposedField u₀ A₁ B z_star) =
        D₀ w₁ + errVec := by
    rw [hH_split, hv_split]
    simp only [add_apply, map_add, hD₀_w₀, zero_add, errVec]
    abel
  have hD₀_norm : ‖D₀‖ ≤ C_plus := norm_verticalBlockCLM_le hC_plus hA_op
  have hw₀_norm : ‖w₀‖ ≤ v₀ := by
    simpa [w₀, Prod.norm_def] using hu₀
  have hw₁_norm : ‖w₁‖ ≤ C_plus * ‖y_star‖ := by
    have h1 : ‖w₁‖ = ‖A₁ y_star‖ := by simp [w₁, Prod.norm_def]
    rw [h1]
    exact (A₁.le_opNorm y_star).trans (mul_le_mul_of_nonneg_right hA_op (norm_nonneg _))
  have hb_norm : ‖b‖ ≤ C_G * ‖y_star‖ := hB_val
  have herr1 : ‖D₀ b‖ ≤ C_plus * (C_G * ‖y_star‖) :=
    (D₀.le_opNorm b).trans (mul_le_mul hD₀_norm hb_norm (norm_nonneg _) hC_plus)
  have herr2 : ‖G w₀‖ ≤ C_G * v₀ :=
    (G.le_opNorm w₀).trans (mul_le_mul hG_at hw₀_norm (norm_nonneg _) hC_G)
  have herr3 : ‖G w₁‖ ≤ C_G * (C_plus * ‖y_star‖) :=
    (G.le_opNorm w₁).trans (mul_le_mul hG_at hw₁_norm (norm_nonneg _) hC_G)
  have herr4 : ‖G b‖ ≤ C_G * (C_G * ‖y_star‖) :=
    (G.le_opNorm b).trans (mul_le_mul hG_at hb_norm (norm_nonneg _) hC_G)
  have herr_sum : ‖errVec‖ ≤ errorBound C_G C_plus v₀ ‖y_star‖ := by
    have htri : ‖errVec‖ ≤ ‖D₀ b‖ + ‖G w₀‖ + ‖G w₁‖ + ‖G b‖ := by
      calc
        ‖D₀ b + G w₀ + G w₁ + G b‖ ≤ ‖D₀ b + G w₀ + G w₁‖ + ‖G b‖ := norm_add_le _ _
        _ ≤ ‖D₀ b + G w₀‖ + ‖G w₁‖ + ‖G b‖ := by gcongr; exact norm_add_le _ _
        _ ≤ ‖D₀ b‖ + ‖G w₀‖ + ‖G w₁‖ + ‖G b‖ := by gcongr; exact norm_add_le _ _
    have halg :
        C_plus * (C_G * ‖y_star‖) + C_G * v₀ + C_G * (C_plus * ‖y_star‖) +
            C_G * (C_G * ‖y_star‖) =
          errorBound C_G C_plus v₀ ‖y_star‖ := by
      rw [errorBound]
      ring
    linarith
  have hmain_lower : C_minus ^ 2 * ‖y_star‖ ≤ ‖D₀ w₁‖ := by
    have hnorm : ‖D₀ w₁‖ = ‖A₁ (A₁ y_star)‖ := by simp [hD₀_w₁, Prod.norm_def]
    rw [hnorm]
    calc
      C_minus ^ 2 * ‖y_star‖ = C_minus * (C_minus * ‖y_star‖) := by ring
      _ ≤ C_minus * ‖A₁ y_star‖ := mul_le_mul_of_nonneg_left (hA_lower y_star) hC_minus
      _ ≤ ‖A₁ (A₁ y_star)‖ := hA_lower (A₁ y_star)
  have hmain_upper : ‖D₀ w₁‖ ≤ C_plus ^ 2 * ‖y_star‖ := by
    have hnorm : ‖D₀ w₁‖ = ‖A₁ (A₁ y_star)‖ := by simp [hD₀_w₁, Prod.norm_def]
    rw [hnorm]
    calc
      ‖A₁ (A₁ y_star)‖ ≤ ‖A₁‖ * ‖A₁ y_star‖ := A₁.le_opNorm (A₁ y_star)
      _ ≤ C_plus * (C_plus * ‖y_star‖) :=
        mul_le_mul hA_op ((A₁.le_opNorm y_star).trans
          (mul_le_mul_of_nonneg_right hA_op (norm_nonneg _))) (norm_nonneg _) hC_plus
      _ = C_plus ^ 2 * ‖y_star‖ := by ring
  rw [fiberwiseDistanceEstimator_def, hHv_expand]
  constructor
  · have hrev : ‖D₀ w₁‖ - ‖errVec‖ ≤ ‖D₀ w₁ + errVec‖ := by
      have h := norm_sub_norm_le (D₀ w₁) (-errVec)
      simpa using h
    linarith
  · exact (norm_add_le (D₀ w₁) errVec).trans (add_le_add hmain_upper herr_sum)

/-- **Theorem 1**: On a convex neighborhood $U \subseteq X \times Y$
containing $(x_*, 0)$ and $z_* = (x_*, y_*)$ where the residual $B$ satisfies $B(x_*, 0) = 0$
and $\Vert D_z B \Vert \le C_G$, the fiberwise distance estimator
$f(z_*) = \Vert H(z_*) v(z_*) \Vert$ satisfies
$$C_-^2 \Vert y_* \Vert - E(\Vert y_* \Vert) \le f(z_*) \le
C_+^2 \Vert y_* \Vert + E(\Vert y_* \Vert),$$
where $E(\rho) = C_G ((2 C_+ + C_G) \rho + v_0)$. -/
theorem fiberwiseDistanceEstimator_bounds
    {U : Set (X × Y)} (hU : Convex ℝ U)
    {u₀ : X} {A₁ : Y →L[ℝ] Y} {B : X × Y → X × Y}
    {x_star : X} {y_star : Y}
    (hx_star : (x_star, (0 : Y)) ∈ U) (hz_star : (x_star, y_star) ∈ U)
    (hB_zero : B (x_star, 0) = 0)
    (hB_diff : ∀ q ∈ U, DifferentiableAt ℝ B q)
    {C_G C_minus C_plus v₀ : ℝ}
    (hC_minus : 0 ≤ C_minus)
    (hu₀ : ‖u₀‖ ≤ v₀)
    (hA_op : ‖A₁‖ ≤ C_plus)
    (hA_lower : ∀ y : Y, C_minus * ‖y‖ ≤ ‖A₁ y‖)
    (hG_bound : ∀ q ∈ U, ‖fderiv ℝ B q‖ ≤ C_G) :
    C_minus ^ 2 * ‖y_star‖ - errorBound C_G C_plus v₀ ‖y_star‖ ≤
        fiberwiseDistanceEstimator (localDecomposedField u₀ A₁ B) (x_star, y_star) ∧
      fiberwiseDistanceEstimator (localDecomposedField u₀ A₁ B) (x_star, y_star) ≤
        C_plus ^ 2 * ‖y_star‖ + errorBound C_G C_plus v₀ ‖y_star‖ := by
  have hC_G : 0 ≤ C_G := (norm_nonneg _).trans (hG_bound (x_star, 0) hx_star)
  have hC_plus : 0 ≤ C_plus := (norm_nonneg _).trans hA_op
  have hB_val : ‖B (x_star, y_star)‖ ≤ C_G * ‖y_star‖ :=
    norm_residual_fiber_le_of_convex hU hx_star hz_star hB_zero hB_diff hG_bound
  exact fiberwiseDistanceEstimator_bounds_of_residual_bound hC_G hC_minus hC_plus hu₀ hA_op
    hA_lower (hB_diff _ hz_star) (hG_bound _ hz_star) hB_val

/-- Version of Theorem 1 stated directly with an invertible vertical
linearization $A_1 : Y \simeqL[\mathbb{R}] Y$ and its contraction constant
$C_- = \Vert A_1^{-1} \Vert^{-1}$ from Definition 2. -/
theorem fiberwiseDistanceEstimator_bounds_of_equiv
    {U : Set (X × Y)} (hU : Convex ℝ U)
    {u₀ : X} (A₁ : Y ≃L[ℝ] Y) {B : X × Y → X × Y}
    {x_star : X} {y_star : Y}
    (hx_star : (x_star, (0 : Y)) ∈ U) (hz_star : (x_star, y_star) ∈ U)
    (hB_zero : B (x_star, 0) = 0)
    (hB_diff : ∀ q ∈ U, DifferentiableAt ℝ B q)
    {C_G C_plus v₀ : ℝ}
    (hu₀ : ‖u₀‖ ≤ v₀)
    (hA_op : ‖(A₁ : Y →L[ℝ] Y)‖ ≤ C_plus)
    (hG_bound : ∀ q ∈ U, ‖fderiv ℝ B q‖ ≤ C_G) :
    (verticalLowerBoundOfEquiv A₁) ^ 2 * ‖y_star‖ - errorBound C_G C_plus v₀ ‖y_star‖ ≤
        fiberwiseDistanceEstimator (localDecomposedField u₀ (A₁ : Y →L[ℝ] Y) B)
          (x_star, y_star) ∧
      fiberwiseDistanceEstimator (localDecomposedField u₀ (A₁ : Y →L[ℝ] Y) B)
          (x_star, y_star) ≤
        C_plus ^ 2 * ‖y_star‖ + errorBound C_G C_plus v₀ ‖y_star‖ :=
  fiberwiseDistanceEstimator_bounds hU hx_star hz_star hB_zero hB_diff
    (verticalLowerBoundOfEquiv_nonneg A₁) hu₀ hA_op
    (verticalLowerBoundOfEquiv_mul_norm_le A₁) hG_bound

/-- Finite-dimensional Euclidean specialization of Theorem 1 on a product of Euclidean spaces
$\mathbb{R}^a \times \mathbb{R}^b$ (`EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)`). -/
theorem fiberwiseDistanceEstimator_bounds_euclidean
    {a b : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))} (hU : Convex ℝ U)
    {u₀ : EuclideanSpace ℝ (Fin a)}
    {A₁ : EuclideanSpace ℝ (Fin b) →L[ℝ] EuclideanSpace ℝ (Fin b)}
    {B : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) →
      EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)}
    {x_star : EuclideanSpace ℝ (Fin a)} {y_star : EuclideanSpace ℝ (Fin b)}
    (hx_star : (x_star, (0 : EuclideanSpace ℝ (Fin b))) ∈ U)
    (hz_star : (x_star, y_star) ∈ U)
    (hB_zero : B (x_star, 0) = 0)
    (hB_diff : ∀ q ∈ U, DifferentiableAt ℝ B q)
    {C_G C_minus C_plus v₀ : ℝ}
    (hC_minus : 0 ≤ C_minus)
    (hu₀ : ‖u₀‖ ≤ v₀)
    (hA_op : ‖A₁‖ ≤ C_plus)
    (hA_lower : ∀ y : EuclideanSpace ℝ (Fin b), C_minus * ‖y‖ ≤ ‖A₁ y‖)
    (hG_bound : ∀ q ∈ U, ‖fderiv ℝ B q‖ ≤ C_G) :
    C_minus ^ 2 * ‖y_star‖ - errorBound C_G C_plus v₀ ‖y_star‖ ≤
        fiberwiseDistanceEstimator (localDecomposedField u₀ A₁ B) (x_star, y_star) ∧
      fiberwiseDistanceEstimator (localDecomposedField u₀ A₁ B) (x_star, y_star) ≤
        C_plus ^ 2 * ‖y_star‖ + errorBound C_G C_plus v₀ ‖y_star‖ :=
  fiberwiseDistanceEstimator_bounds hU hx_star hz_star hB_zero hB_diff
    hC_minus hu₀ hA_op hA_lower hG_bound

/-- Quantitative separation from zero (Section "VERT"): whenever $C_- > 0$, $\Vert y_* \Vert > 0$,
and the residual bound $C_G$ is small enough that $E(\Vert y_* \Vert) < C_-^2 \Vert y_* \Vert$,
the fiberwise distance estimator $f(x_*, y_*)$ is strictly positive. -/
theorem fiberwiseDistanceEstimator_pos_of_small_residual
    {U : Set (X × Y)} (hU : Convex ℝ U)
    {u₀ : X} {A₁ : Y →L[ℝ] Y} {B : X × Y → X × Y}
    {x_star : X} {y_star : Y}
    (hx_star : (x_star, (0 : Y)) ∈ U) (hz_star : (x_star, y_star) ∈ U)
    (hB_zero : B (x_star, 0) = 0)
    (hB_diff : ∀ q ∈ U, DifferentiableAt ℝ B q)
    {C_G C_minus C_plus v₀ : ℝ}
    (hC_minus : 0 ≤ C_minus)
    (hu₀ : ‖u₀‖ ≤ v₀)
    (hA_op : ‖A₁‖ ≤ C_plus)
    (hA_lower : ∀ y : Y, C_minus * ‖y‖ ≤ ‖A₁ y‖)
    (hG_bound : ∀ q ∈ U, ‖fderiv ℝ B q‖ ≤ C_G)
    (h_sep : errorBound C_G C_plus v₀ ‖y_star‖ < C_minus ^ 2 * ‖y_star‖) :
    0 < fiberwiseDistanceEstimator (localDecomposedField u₀ A₁ B) (x_star, y_star) := by
  have h := (fiberwiseDistanceEstimator_bounds hU hx_star hz_star hB_zero hB_diff
    hC_minus hu₀ hA_op hA_lower hG_bound).1
  linarith

/-- Sublevel-set proximity guarantee (Section "VERT"): whenever $C_-^2 > C_G(2C_+ + C_G)$ and
$f(x_*, y_*) \le \varepsilon$, the fiber distance $\Vert y_* \Vert$ to the invariant submanifold
is bounded above by $(\varepsilon + C_G v_0) / (C_-^2 - C_G(2C_+ + C_G))$. -/
theorem fiberwiseDistanceEstimator_norm_snd_le_of_le
    {U : Set (X × Y)} (hU : Convex ℝ U)
    {u₀ : X} {A₁ : Y →L[ℝ] Y} {B : X × Y → X × Y}
    {x_star : X} {y_star : Y}
    (hx_star : (x_star, (0 : Y)) ∈ U) (hz_star : (x_star, y_star) ∈ U)
    (hB_zero : B (x_star, 0) = 0)
    (hB_diff : ∀ q ∈ U, DifferentiableAt ℝ B q)
    {C_G C_minus C_plus v₀ ε : ℝ}
    (hC_minus : 0 ≤ C_minus)
    (hu₀ : ‖u₀‖ ≤ v₀)
    (hA_op : ‖A₁‖ ≤ C_plus)
    (hA_lower : ∀ y : Y, C_minus * ‖y‖ ≤ ‖A₁ y‖)
    (hG_bound : ∀ q ∈ U, ‖fderiv ℝ B q‖ ≤ C_G)
    (h_gap : 0 < C_minus ^ 2 - C_G * (2 * C_plus + C_G))
    (hf_le : fiberwiseDistanceEstimator (localDecomposedField u₀ A₁ B) (x_star, y_star) ≤ ε) :
    ‖y_star‖ ≤ (ε + C_G * v₀) / (C_minus ^ 2 - C_G * (2 * C_plus + C_G)) := by
  have hlow := (fiberwiseDistanceEstimator_bounds hU hx_star hz_star hB_zero hB_diff
    hC_minus hu₀ hA_op hA_lower hG_bound).1
  rw [le_div_iff₀ h_gap]
  have h1 : C_minus ^ 2 * ‖y_star‖ - errorBound C_G C_plus v₀ ‖y_star‖ ≤ ε := hlow.trans hf_le
  rw [errorBound] at h1
  nlinarith

/-- Supremum of the residual Jacobian norm $C_G := \sup_{(x,y) \in U} \Vert D_z B(x,y) \Vert$
on a neighborhood $U \subseteq X \times Y$ (Definition 2). -/
noncomputable def residualJacobianSupNorm (B : X × Y → X × Y) (U : Set (X × Y)) : ℝ :=
  sSup ((fun q ↦ ‖fderiv ℝ B q‖) '' U)

/-- Supremum of the vertical operator norm $C_+ := \sup_{x \in \mathcal{A}_U} \Vert A_1(x) \Vert$
over an attractor vicinity $\mathcal{A}_U \subseteq X$ (Definition 2). -/
noncomputable def verticalUpperSupNorm (A₁ : X → Y ≃L[ℝ] Y) (AU : Set X) : ℝ :=
  sSup ((fun x ↦ ‖(A₁ x : Y →L[ℝ] Y)‖) '' AU)

/-- Reciprocal supremum of the inverse vertical operator norm
$C_- := (\sup_{x \in \mathcal{A}_U} \Vert A_1(x)^{-1} \Vert)^{-1}$ over an attractor vicinity
$\mathcal{A}_U \subseteq X$ (Definition 2). -/
noncomputable def verticalLowerSupModulus (A₁ : X → Y ≃L[ℝ] Y) (AU : Set X) : ℝ :=
  (sSup ((fun x ↦ ‖((A₁ x).symm : Y →L[ℝ] Y)‖) '' AU))⁻¹

/-- Supremum speed $v_0 := \sup_{x \in \mathcal{A}_U} \Vert v(x, 0) \Vert$ along an attractor
vicinity $\mathcal{A}_U \subseteq X$ (Definition 2). -/
noncomputable def attractorSpeedSupNorm (v : X × Y → X × Y) (AU : Set X) : ℝ :=
  sSup ((fun x ↦ ‖v (x, 0)‖) '' AU)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- On a nontrivial vertical fiber $Y$, the supremum contraction constants of Definition 2
satisfy $C_- \le C_+$ over any nonempty bounded vicinity $\mathcal{A}_U \subseteq X$. -/
theorem verticalLowerSupModulus_le_verticalUpperSupNorm [Nontrivial Y]
    (A₁ : X → Y ≃L[ℝ] Y) {AU : Set X} (hAU : AU.Nonempty)
    (hBddPlus : BddAbove ((fun x ↦ ‖(A₁ x : Y →L[ℝ] Y)‖) '' AU))
    (hBddInv : BddAbove ((fun x ↦ ‖((A₁ x).symm : Y →L[ℝ] Y)‖) '' AU)) :
    verticalLowerSupModulus A₁ AU ≤ verticalUpperSupNorm A₁ AU := by
  obtain ⟨x₀, hx₀⟩ := hAU
  have h1 : verticalLowerBoundOfEquiv (A₁ x₀) ≤ ‖(A₁ x₀ : Y →L[ℝ] Y)‖ :=
    verticalLowerBoundOfEquiv_le_norm (A₁ x₀)
  have h2 : ‖(A₁ x₀ : Y →L[ℝ] Y)‖ ≤ verticalUpperSupNorm A₁ AU :=
    le_csSup hBddPlus ⟨x₀, hx₀, rfl⟩
  have hinv_le : ‖((A₁ x₀).symm : Y →L[ℝ] Y)‖ ≤
      sSup ((fun x ↦ ‖((A₁ x).symm : Y →L[ℝ] Y)‖) '' AU) :=
    le_csSup hBddInv ⟨x₀, hx₀, rfl⟩
  have hinv_ne : ‖((A₁ x₀).symm : Y →L[ℝ] Y)‖ ≠ 0 := by
    intro h0
    obtain ⟨y, hy⟩ := exists_ne (0 : Y)
    have hy0 : ‖y‖ ≤ 0 := by
      calc
        ‖y‖ = ‖(A₁ x₀).symm (A₁ x₀ y)‖ := by simp
        _ ≤ ‖((A₁ x₀).symm : Y →L[ℝ] Y)‖ * ‖A₁ x₀ y‖ :=
          ((A₁ x₀).symm : Y →L[ℝ] Y).le_opNorm _
        _ = 0 := by simp [h0]
    exact hy (norm_le_zero_iff.mp hy0)
  have hpos : 0 < ‖((A₁ x₀).symm : Y →L[ℝ] Y)‖ :=
    lt_of_le_of_ne (norm_nonneg _) (Ne.symm hinv_ne)
  have h3 : verticalLowerSupModulus A₁ AU ≤ verticalLowerBoundOfEquiv (A₁ x₀) :=
    inv_anti₀ hpos hinv_le
  exact h3.trans (h1.trans h2)

/-- Formulation of Theorem 1 directly in terms of the supremum constants
$C_G, C_+, C_-, v_0$ of Definition 2. -/
theorem fiberwiseDistanceEstimator_bounds_of_sSup
    {U : Set (X × Y)} (hU : Convex ℝ U)
    {AU : Set X}
    {u₀ : X} {A₁ : X → Y ≃L[ℝ] Y} {B : X × Y → X × Y}
    {x_star : X} {y_star : Y}
    (hx_AU : x_star ∈ AU)
    (hx_star : (x_star, (0 : Y)) ∈ U) (hz_star : (x_star, y_star) ∈ U)
    (hB_zero : B (x_star, 0) = 0)
    (hB_diff : ∀ q ∈ U, DifferentiableAt ℝ B q)
    (hBddG : BddAbove ((fun q ↦ ‖fderiv ℝ B q‖) '' U))
    (hBddPlus : BddAbove ((fun x ↦ ‖(A₁ x : Y →L[ℝ] Y)‖) '' AU))
    (hBddInv : BddAbove ((fun x ↦ ‖((A₁ x).symm : Y →L[ℝ] Y)‖) '' AU))
    (hBddV : BddAbove
      ((fun x ↦ ‖localDecomposedField u₀ (A₁ x_star : Y →L[ℝ] Y) B (x, 0)‖) '' AU)) :
    (verticalLowerSupModulus A₁ AU) ^ 2 * ‖y_star‖ -
        errorBound (residualJacobianSupNorm B U) (verticalUpperSupNorm A₁ AU)
          (attractorSpeedSupNorm (localDecomposedField u₀ (A₁ x_star : Y →L[ℝ] Y) B) AU)
          ‖y_star‖ ≤
      fiberwiseDistanceEstimator (localDecomposedField u₀ (A₁ x_star : Y →L[ℝ] Y) B)
        (x_star, y_star) ∧
    fiberwiseDistanceEstimator (localDecomposedField u₀ (A₁ x_star : Y →L[ℝ] Y) B)
        (x_star, y_star) ≤
      (verticalUpperSupNorm A₁ AU) ^ 2 * ‖y_star‖ +
        errorBound (residualJacobianSupNorm B U) (verticalUpperSupNorm A₁ AU)
          (attractorSpeedSupNorm (localDecomposedField u₀ (A₁ x_star : Y →L[ℝ] Y) B) AU)
          ‖y_star‖ := by
  have hC_minus : 0 ≤ verticalLowerSupModulus A₁ AU :=
    inv_nonneg.mpr (Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg _))
  have hu₀ : ‖u₀‖ ≤
      attractorSpeedSupNorm (localDecomposedField u₀ (A₁ x_star : Y →L[ℝ] Y) B) AU := by
    have hval : localDecomposedField u₀ (A₁ x_star : Y →L[ℝ] Y) B (x_star, 0) = (u₀, 0) := by
      simp [hB_zero]
    have hnorm : ‖localDecomposedField u₀ (A₁ x_star : Y →L[ℝ] Y) B (x_star, 0)‖ = ‖u₀‖ := by
      rw [hval, Prod.norm_def]
      simp
    rw [← hnorm]
    exact le_csSup hBddV ⟨x_star, hx_AU, rfl⟩
  have hA_op : ‖(A₁ x_star : Y →L[ℝ] Y)‖ ≤ verticalUpperSupNorm A₁ AU :=
    le_csSup hBddPlus ⟨x_star, hx_AU, rfl⟩
  have hA_lower : ∀ y : Y, verticalLowerSupModulus A₁ AU * ‖y‖ ≤ ‖(A₁ x_star : Y →L[ℝ] Y) y‖ := by
    intro y
    by_cases h0 : ‖((A₁ x_star).symm : Y →L[ℝ] Y)‖ = 0
    · have hy0 : ‖y‖ = 0 := by
        have hle : ‖y‖ ≤ 0 := by
          calc
            ‖y‖ = ‖(A₁ x_star).symm (A₁ x_star y)‖ := by simp
            _ ≤ ‖((A₁ x_star).symm : Y →L[ℝ] Y)‖ * ‖A₁ x_star y‖ :=
              ((A₁ x_star).symm : Y →L[ℝ] Y).le_opNorm _
            _ = 0 := by simp [h0]
        exact le_antisymm hle (norm_nonneg y)
      simp [hy0]
    · have hinv_le : ‖((A₁ x_star).symm : Y →L[ℝ] Y)‖ ≤
          sSup ((fun x ↦ ‖((A₁ x).symm : Y →L[ℝ] Y)‖) '' AU) :=
        le_csSup hBddInv ⟨x_star, hx_AU, rfl⟩
      have hpos : 0 < ‖((A₁ x_star).symm : Y →L[ℝ] Y)‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hmod : verticalLowerSupModulus A₁ AU ≤ verticalLowerBoundOfEquiv (A₁ x_star) :=
        inv_anti₀ hpos hinv_le
      exact (mul_le_mul_of_nonneg_right hmod (norm_nonneg y)).trans
        (verticalLowerBoundOfEquiv_mul_norm_le (A₁ x_star) y)
  have hG_bound : ∀ q ∈ U, ‖fderiv ℝ B q‖ ≤ residualJacobianSupNorm B U := fun q hq ↦
    le_csSup hBddG ⟨q, hq, rfl⟩
  exact fiberwiseDistanceEstimator_bounds hU hx_star hz_star hB_zero hB_diff
    hC_minus hu₀ hA_op hA_lower hG_bound

end LocalDecomposition

end Papers.arxiv_2410_02111
