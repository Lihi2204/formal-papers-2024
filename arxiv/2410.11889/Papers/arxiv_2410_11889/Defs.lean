module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey V. Stasenko, Alexander N. Kirdin,
   "Preservation of dissipativity in dimensionality reduction", arXiv:2410.11889,
   https://arxiv.org/abs/2410.11889. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection

/-!
# Foundations for Dissipativity-Preserving Dimensionality Reduction

This module establishes the core geometric and dynamical structures from Section 2
(`\label{Formal}`) of Stasenko and Kirdin (`arXiv:2410.11889`):

## Main declarations

* `StronglyConvexLyapunov`: a $C^2$ Lyapunov function $H$ on an open convex domain $U$ whose
  second Fréchet derivative is uniformly coercive on $U$.
* `shahshahaniInner`, `shahshahaniBilin`, `shahshahaniHessianOp`, `shahshahaniOrthoProj`:
  the Riemannian inner product $\langle y \mid z \rangle_x = D^2_x H(y, z)$ induced by the
  Hessian of $H$ (Shahshahani metric) and the corresponding orthogonal projector onto any
  subspace $W$.
* `IsDissipativeOn`: dissipativity $D_x H(W(x)) \le 0$ of a vector field $W$ along $H$ on $U$.
* `ImmersedAnsatzChart`, `chartTangentSpace`: $C^2$ injective immersion charts
  $F : B_m \to U$ of an $m$-dimensional ansatz submanifold and their tangent subspaces
  $T_{F(p)} M = \mathrm{range}(D_p F)$.
* `IsLinearProjectorOnto`, `PreservesDissipativityAt`, `PreservesDissipativityOnChart`: linear
  projectors onto tangent subspaces that preserve dissipativity for every $C^1$ dissipative
  vector field on $U$.

## Source correspondence

* Section 2 (`\label{Formal}`), equations `\eqref{Diss1}` and `\eqref{Diss2}`.
-/

@[expose] public section

namespace Papers.arxiv_2410_11889

section CoreDefinitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A twice-differentiable Lyapunov function $H$ on an open convex set $U \subseteq E$ whose
second Fréchet derivative $D^2_x H$ is uniformly positive definite on $U$. -/
structure StronglyConvexLyapunov (U : Set E) (H : E → ℝ) : Prop where
  /-- The domain $U$ is open. -/
  isOpen : IsOpen U
  /-- The domain $U$ is convex. -/
  convex : Convex ℝ U
  /-- $H$ is twice continuously differentiable on $U$. -/
  contDiffOn : ContDiffOn ℝ 2 H U
  /-- Uniform coercivity $\alpha \|y\|^2 \le D^2_x H(y, y)$ for some $\alpha > 0$ on $U$. -/
  exists_coercivity :
    ∃ α > 0, ∀ x ∈ U, ∀ y : E, α * ‖y‖ ^ 2 ≤ fderiv ℝ (fun z ↦ fderiv ℝ H z) x y y

/-- The Shahshahani bilinear form $\langle y \mid z \rangle_x = D^2_x H(y, z)$ induced by the
second Fréchet derivative of $H$ at $x$. -/
noncomputable def shahshahaniInner (H : E → ℝ) (x y z : E) : ℝ :=
  fderiv ℝ (fun w ↦ fderiv ℝ H w) x y z

/-- Unfolding lemma for `shahshahaniInner`. -/
theorem shahshahaniInner_def (H : E → ℝ) (x y z : E) :
    shahshahaniInner H x y z = fderiv ℝ (fun w ↦ fderiv ℝ H w) x y z :=
  rfl

/-- Symmetry of the Shahshahani inner product at any interior point $x \in U$. -/
theorem shahshahaniInner_symm {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) (y z : E) :
    shahshahaniInner H x y z = shahshahaniInner H x z y := by
  have hcont : ContDiffAt ℝ 2 H x := hH.contDiffOn.contDiffAt (hH.isOpen.mem_nhds hx)
  exact hcont.isSymmSndFDerivAt (by simp) y z

/-- The Shahshahani bilinear form bundled as a bilinear map
$E \to_{\mathbb{R}} E \to_{\mathbb{R}} \mathbb{R}$. -/
noncomputable def shahshahaniBilin (H : E → ℝ) (x : E) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ where
  toFun y :=
    { toFun := fun z ↦ shahshahaniInner H x y z
      map_add' := fun z₁ z₂ ↦ by simp [shahshahaniInner]
      map_smul' := fun r z ↦ by simp [shahshahaniInner] }
  map_add' y₁ y₂ := by
    ext z
    simp [shahshahaniInner]
  map_smul' r y := by
    ext z
    simp [shahshahaniInner]

@[simp]
theorem shahshahaniBilin_apply (H : E → ℝ) (x y z : E) :
    shahshahaniBilin H x y z = shahshahaniInner H x y z :=
  rfl

@[simp]
theorem shahshahaniInner_add_left (H : E → ℝ) (x y₁ y₂ z : E) :
    shahshahaniInner H x (y₁ + y₂) z =
      shahshahaniInner H x y₁ z + shahshahaniInner H x y₂ z := by
  simp [shahshahaniInner]

@[simp]
theorem shahshahaniInner_add_right (H : E → ℝ) (x y z₁ z₂ : E) :
    shahshahaniInner H x y (z₁ + z₂) =
      shahshahaniInner H x y z₁ + shahshahaniInner H x y z₂ := by
  simp [shahshahaniInner]

@[simp]
theorem shahshahaniInner_sub_left (H : E → ℝ) (x y₁ y₂ z : E) :
    shahshahaniInner H x (y₁ - y₂) z =
      shahshahaniInner H x y₁ z - shahshahaniInner H x y₂ z := by
  simp [shahshahaniInner]

@[simp]
theorem shahshahaniInner_sub_right (H : E → ℝ) (x y z₁ z₂ : E) :
    shahshahaniInner H x y (z₁ - z₂) =
      shahshahaniInner H x y z₁ - shahshahaniInner H x y z₂ := by
  simp [shahshahaniInner]

@[simp]
theorem shahshahaniInner_smul_left (H : E → ℝ) (x : E) (r : ℝ) (y z : E) :
    shahshahaniInner H x (r • y) z = r * shahshahaniInner H x y z := by
  simp [shahshahaniInner]

@[simp]
theorem shahshahaniInner_smul_right (H : E → ℝ) (x : E) (r : ℝ) (y z : E) :
    shahshahaniInner H x y (r • z) = r * shahshahaniInner H x y z := by
  simp [shahshahaniInner]

@[simp]
theorem shahshahaniInner_zero_left (H : E → ℝ) (x z : E) :
    shahshahaniInner H x 0 z = 0 := by
  simp [shahshahaniInner]

@[simp]
theorem shahshahaniInner_zero_right (H : E → ℝ) (x y : E) :
    shahshahaniInner H x y 0 = 0 := by
  simp [shahshahaniInner]

@[simp]
theorem shahshahaniInner_neg_left (H : E → ℝ) (x y z : E) :
    shahshahaniInner H x (-y) z = -shahshahaniInner H x y z := by
  simp [shahshahaniInner]

@[simp]
theorem shahshahaniInner_neg_right (H : E → ℝ) (x y z : E) :
    shahshahaniInner H x y (-z) = -shahshahaniInner H x y z := by
  simp [shahshahaniInner]

/-- Non-negativity of the Shahshahani quadratic form at $x \in U$. -/
theorem shahshahaniInner_self_nonneg {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) (y : E) :
    0 ≤ shahshahaniInner H x y y := by
  rcases hH.exists_coercivity with ⟨α, hα, hcoerc⟩
  exact le_trans (mul_nonneg hα.le (sq_nonneg _)) (hcoerc x hx y)

/-- Strict positivity of the Shahshahani quadratic form for nonzero vectors at $x \in U$. -/
theorem shahshahaniInner_self_pos {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) {y : E} (hy : y ≠ 0) :
    0 < shahshahaniInner H x y y := by
  rcases hH.exists_coercivity with ⟨α, hα, hcoerc⟩
  exact lt_of_lt_of_le (mul_pos hα (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hy))) (hcoerc x hx y)

/-- Definiteness of the Shahshahani quadratic form at $x \in U$. -/
theorem shahshahaniInner_self_eq_zero_iff {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) {y : E} :
    shahshahaniInner H x y y = 0 ↔ y = 0 := by
  constructor
  · intro h0
    by_contra hy
    exact (shahshahaniInner_self_pos hH hx hy).ne' h0
  · rintro rfl
    simp

/-- Cauchy–Schwarz inequality for the Shahshahani inner product at $x \in U$. -/
theorem shahshahaniInner_sq_le {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) (y z : E) :
    (shahshahaniInner H x y z) ^ 2 ≤
      shahshahaniInner H x y y * shahshahaniInner H x z z := by
  by_cases hz : z = 0
  · subst hz; simp
  have hzz : 0 < shahshahaniInner H x z z := shahshahaniInner_self_pos hH hx hz
  set t := shahshahaniInner H x y z / shahshahaniInner H x z z
  have hnn : 0 ≤ shahshahaniInner H x (y - t • z) (y - t • z) :=
    shahshahaniInner_self_nonneg hH hx (y - t • z)
  have hexp : shahshahaniInner H x (y - t • z) (y - t • z) =
      shahshahaniInner H x y y -
        (shahshahaniInner H x y z) ^ 2 / shahshahaniInner H x z z := by
    simp only [shahshahaniInner_sub_left, shahshahaniInner_sub_right,
      shahshahaniInner_smul_left, shahshahaniInner_smul_right]
    rw [shahshahaniInner_symm hH hx z y]
    dsimp [t]
    field_simp [hzz.ne']
    ring
  rw [hexp, sub_nonneg, div_le_iff₀ hzz] at hnn
  linarith

/-- A vector field $W : E \to E$ is dissipative on $U$ with respect to $H$ if
$D_x H(W(x)) \le 0$ for all $x \in U$ (`\eqref{Diss1}`). -/
def IsDissipativeOn (U : Set E) (H : E → ℝ) (W : E → E) : Prop :=
  ∀ x ∈ U, fderiv ℝ H x (W x) ≤ 0

@[simp]
theorem isDissipativeOn_iff (U : Set E) (H : E → ℝ) (W : E → E) :
    IsDissipativeOn U H W ↔ ∀ x ∈ U, fderiv ℝ H x (W x) ≤ 0 :=
  Iff.rfl

/-- Convex combinations of dissipative vector fields on $U$ are dissipative on $U$. -/
theorem IsDissipativeOn.convex_combo {U : Set E} {H : E → ℝ} {W₁ W₂ : E → E}
    (h₁ : IsDissipativeOn U H W₁) (h₂ : IsDissipativeOn U H W₂)
    {θ : E → ℝ} (hθ₀ : ∀ x ∈ U, 0 ≤ θ x) (hθ₁ : ∀ x ∈ U, θ x ≤ 1) :
    IsDissipativeOn U H (fun x ↦ θ x • W₁ x + (1 - θ x) • W₂ x) := by
  intro x hx
  simp only [map_add, map_smul, smul_eq_mul]
  exact add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (hθ₀ x hx) (h₁ x hx))
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hθ₁ x hx)) (h₂ x hx))

/-- The negative Euclidean gradient $-\nabla H(x)$ is globally dissipative for any
differentiable function $H$. -/
theorem neg_riesz_grad_isDissipativeOn [CompleteSpace E] (U : Set E) (H : E → ℝ) :
    IsDissipativeOn U H (fun x ↦ -(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ H x)) := by
  intro x _
  rw [map_neg, neg_nonpos, ← InnerProductSpace.toDual_symm_apply]
  exact real_inner_self_nonneg (x := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ H x))

/-- The Riesz Hessian operator $G_x : E \to_{\mathbb{R}} E$ representing the Shahshahani inner
product in the ambient Euclidean inner product:
$\langle G_x y, z \rangle = \langle y \mid z \rangle_x$. -/
noncomputable def shahshahaniHessianOp [CompleteSpace E] (H : E → ℝ) (x : E) : E →ₗ[ℝ] E where
  toFun y := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun w ↦ fderiv ℝ H w) x y)
  map_add' y₁ y₂ := by simp
  map_smul' r y := by simp

theorem shahshahaniHessianOp_inner [CompleteSpace E] (H : E → ℝ) (x y z : E) :
    inner ℝ (shahshahaniHessianOp H x y) z = shahshahaniInner H x y z := by
  dsimp [shahshahaniHessianOp, shahshahaniInner]
  rw [InnerProductSpace.toDual_symm_apply]

theorem inner_shahshahaniHessianOp [CompleteSpace E] {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) (y z : E) :
    inner ℝ y (shahshahaniHessianOp H x z) = shahshahaniInner H x y z := by
  rw [real_inner_comm, shahshahaniHessianOp_inner, shahshahaniInner_symm hH hx]

theorem shahshahaniHessianOp_isSymmetric [CompleteSpace E] {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) :
    (shahshahaniHessianOp H x).IsSymmetric := by
  intro y z
  rw [shahshahaniHessianOp_inner, inner_shahshahaniHessianOp hH hx]

theorem shahshahaniHessianOp_injective [CompleteSpace E] {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) :
    Function.Injective (shahshahaniHessianOp H x) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  have h0 : shahshahaniInner H x y y = 0 := by
    rw [← shahshahaniHessianOp_inner, hy, inner_zero_left]
  exact (shahshahaniInner_self_eq_zero_iff hH hx).mp h0

/-- The Shahshahani orthogonal complement
$W^{\perp_x} = \{y \in E \mid \forall w \in W, \langle y \mid w \rangle_x = 0\}$
of a subspace $W \le E$. -/
noncomputable def shahshahaniOrthoSubspace (H : E → ℝ) (x : E) (W : Submodule ℝ E) :
    Submodule ℝ E where
  carrier := {y | ∀ w ∈ W, shahshahaniInner H x y w = 0}
  add_mem' {y₁ y₂} h₁ h₂ w hw := by simp [h₁ w hw, h₂ w hw]
  zero_mem' w _ := by simp
  smul_mem' r {y} hy w hw := by simp [hy w hw]

@[simp]
theorem mem_shahshahaniOrthoSubspace_iff (H : E → ℝ) (x : E) (W : Submodule ℝ E) (y : E) :
    y ∈ shahshahaniOrthoSubspace H x W ↔ ∀ w ∈ W, shahshahaniInner H x y w = 0 :=
  Iff.rfl

theorem shahshahaniOrthoSubspace_eq_comap [CompleteSpace E] {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) (W : Submodule ℝ E) :
    shahshahaniOrthoSubspace H x W = Wᗮ.comap (shahshahaniHessianOp H x) := by
  ext y
  simp only [mem_shahshahaniOrthoSubspace_iff, Submodule.mem_comap, Submodule.mem_orthogonal,
    inner_shahshahaniHessianOp hH hx]
  constructor <;> intro h w hw <;> rw [shahshahaniInner_symm hH hx] <;> exact h w hw

/-- In finite dimensions, `W` and its Shahshahani orthogonal complement `W^{\perp_x}` are
complementary subspaces of `E`. -/
theorem isCompl_shahshahaniOrthoSubspace [FiniteDimensional ℝ E] {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) (W : Submodule ℝ E) :
    IsCompl W (shahshahaniOrthoSubspace H x W) := by
  have hdisj : Disjoint W (shahshahaniOrthoSubspace H x W) := by
    rw [Submodule.disjoint_def]
    intro v hvW hvO
    exact (shahshahaniInner_self_eq_zero_iff hH hx).mp (hvO v hvW)
  have hinj := shahshahaniHessianOp_injective hH hx
  have hbij : Function.Bijective (shahshahaniHessianOp H x) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let eG : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective (shahshahaniHessianOp H x) hbij
  have hcomap : shahshahaniOrthoSubspace H x W = Wᗮ.map eG.symm.toLinearMap := by
    rw [shahshahaniOrthoSubspace_eq_comap hH hx]
    ext y
    simp [eG]
  have hfin_perp : Module.finrank ℝ (shahshahaniOrthoSubspace H x W) = Module.finrank ℝ Wᗮ := by
    rw [hcomap]
    exact LinearEquiv.finrank_map_eq eG.symm Wᗮ
  have hfin_sum : Module.finrank ℝ W + Module.finrank ℝ (shahshahaniOrthoSubspace H x W) =
      Module.finrank ℝ E := by
    rw [hfin_perp]
    exact Submodule.finrank_add_finrank_orthogonal W
  have hsup : W ⊔ shahshahaniOrthoSubspace H x W = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h := Submodule.finrank_sup_add_finrank_inf_eq W (shahshahaniOrthoSubspace H x W)
    rw [hdisj.eq_bot, finrank_bot, add_zero] at h
    omega
  exact ⟨hdisj, codisjoint_iff.mpr hsup⟩

/-- Orthogonal projector onto a subspace $W \le E$ with respect to the Shahshahani inner
product $\langle \cdot \mid \cdot \rangle_x$ at $x \in U$. -/
noncomputable def shahshahaniOrthoProj [FiniteDimensional ℝ E] {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) (W : Submodule ℝ E) :
    E →ₗ[ℝ] E :=
  W.projection (shahshahaniOrthoSubspace H x W) (isCompl_shahshahaniOrthoSubspace hH hx W)

@[simp]
theorem shahshahaniOrthoProj_apply_mem [FiniteDimensional ℝ E] {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) (W : Submodule ℝ E) (v : E) :
    shahshahaniOrthoProj hH hx W v ∈ W :=
  Submodule.projection_apply_mem _ _

@[simp]
theorem shahshahaniOrthoProj_idem [FiniteDimensional ℝ E] {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) (W : Submodule ℝ E) (v : E) :
    shahshahaniOrthoProj hH hx W (shahshahaniOrthoProj hH hx W v) =
      shahshahaniOrthoProj hH hx W v :=
  Submodule.projection_apply_of_mem_left _ (shahshahaniOrthoProj_apply_mem hH hx W v)

@[simp]
theorem shahshahaniOrthoProj_eq_self_iff [FiniteDimensional ℝ E] {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) (W : Submodule ℝ E) {v : E} :
    shahshahaniOrthoProj hH hx W v = v ↔ v ∈ W := by
  constructor
  · intro h
    rw [← h]
    exact shahshahaniOrthoProj_apply_mem hH hx W v
  · exact Submodule.projection_apply_of_mem_left _

theorem shahshahaniOrthoProj_inner_sub_eq_zero [FiniteDimensional ℝ E] {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) (W : Submodule ℝ E)
    (v : E) {w : E} (hw : w ∈ W) :
    shahshahaniInner H x (v - shahshahaniOrthoProj hH hx W v) w = 0 := by
  set hpq := isCompl_shahshahaniOrthoSubspace hH hx W
  have hsum := Submodule.projection_add_projection_eq_self hpq v
  have hsub : v - shahshahaniOrthoProj hH hx W v =
      (shahshahaniOrthoSubspace H x W).projection W hpq.symm v := by
    dsimp [shahshahaniOrthoProj]
    exact (eq_sub_of_add_eq' hsum).symm
  rw [hsub]
  exact Submodule.projection_apply_mem hpq.symm v w hw

theorem shahshahaniOrthoProj_isSelfAdjoint [FiniteDimensional ℝ E] {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) (W : Submodule ℝ E) (y z : E) :
    shahshahaniInner H x (shahshahaniOrthoProj hH hx W y) z =
      shahshahaniInner H x y (shahshahaniOrthoProj hH hx W z) := by
  set P := shahshahaniOrthoProj hH hx W
  have h1 : shahshahaniInner H x (y - P y) (P z) = 0 :=
    shahshahaniOrthoProj_inner_sub_eq_zero hH hx W y (shahshahaniOrthoProj_apply_mem hH hx W z)
  have h2 : shahshahaniInner H x (P y) (z - P z) = 0 := by
    rw [shahshahaniInner_symm hH hx]
    exact shahshahaniOrthoProj_inner_sub_eq_zero hH hx W z
      (shahshahaniOrthoProj_apply_mem hH hx W y)
  simp only [shahshahaniInner_sub_left, shahshahaniInner_sub_right, sub_eq_zero] at h1 h2
  exact h2.trans h1.symm

/-- Uniqueness of the Shahshahani orthogonal projector onto `W` from residual orthogonality. -/
theorem shahshahaniOrthoProj_unique [FiniteDimensional ℝ E] {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) (W : Submodule ℝ E)
    {P : E →ₗ[ℝ] E} (hmem : ∀ v, P v ∈ W)
    (horth : ∀ v, ∀ w ∈ W, shahshahaniInner H x (v - P v) w = 0) :
    P = shahshahaniOrthoProj hH hx W := by
  ext v
  set d := P v - shahshahaniOrthoProj hH hx W v
  have hd_mem : d ∈ W := Submodule.sub_mem W (hmem v) (shahshahaniOrthoProj_apply_mem hH hx W v)
  have hd_orth : shahshahaniInner H x d d = 0 := by
    have h1 := horth v d hd_mem
    have h2 := shahshahaniOrthoProj_inner_sub_eq_zero hH hx W v hd_mem
    have hsub : d = (v - shahshahaniOrthoProj hH hx W v) - (v - P v) := by
      dsimp [d]; abel
    conv_lhs => arg 4; rw [hsub]
    rw [shahshahaniInner_sub_right, shahshahaniInner_symm hH hx d,
      shahshahaniInner_symm hH hx d, h2, h1, sub_zero]
  exact sub_eq_zero.mp ((shahshahaniInner_self_eq_zero_iff hH hx).mp hd_orth)

/-- Predicate that a linear endomorphism $P : E \to_{\mathbb{R}} E$ is a projector onto the
subspace $W \le E$, i.e., $\mathrm{range}(P) = W$ and $P^2 = P$. -/
def IsLinearProjectorOnto (W : Submodule ℝ E) (P : E →ₗ[ℝ] E) : Prop :=
  LinearMap.range P = W ∧ P ∘ₗ P = P

theorem isLinearProjectorOnto_iff (W : Submodule ℝ E) (P : E →ₗ[ℝ] E) :
    IsLinearProjectorOnto W P ↔ (∀ v, P v ∈ W) ∧ (∀ v ∈ W, P v = v) := by
  constructor
  · rintro ⟨hrange, hidem⟩
    refine ⟨fun v ↦ hrange ▸ LinearMap.mem_range_self P v, fun v hv ↦ ?_⟩
    rcases hrange ▸ hv with ⟨u, rfl⟩
    exact DFunLike.congr_fun hidem u
  · rintro ⟨hmem, hfix⟩
    refine ⟨le_antisymm ?_ ?_, ?_⟩
    · rintro _ ⟨v, rfl⟩
      exact hmem v
    · intro v hv
      exact ⟨v, hfix v hv⟩
    · ext v
      exact hfix (P v) (hmem v)

theorem IsLinearProjectorOnto.apply_mem {W : Submodule ℝ E} {P : E →ₗ[ℝ] E}
    (hP : IsLinearProjectorOnto W P) (v : E) : P v ∈ W :=
  (isLinearProjectorOnto_iff W P).mp hP |>.1 v

theorem IsLinearProjectorOnto.apply_eq_self {W : Submodule ℝ E} {P : E →ₗ[ℝ] E}
    (hP : IsLinearProjectorOnto W P) {v : E} (hv : v ∈ W) : P v = v :=
  (isLinearProjectorOnto_iff W P).mp hP |>.2 v hv

theorem IsLinearProjectorOnto.apply_idem {W : Submodule ℝ E} {P : E →ₗ[ℝ] E}
    (hP : IsLinearProjectorOnto W P) (v : E) : P (P v) = P v :=
  DFunLike.congr_fun hP.2 v

/-- The Shahshahani orthogonal projector onto $W$ is a linear projector onto $W$. -/
theorem shahshahaniOrthoProj_isLinearProjectorOnto [FiniteDimensional ℝ E] {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x : E} (hx : x ∈ U) (W : Submodule ℝ E) :
    IsLinearProjectorOnto W (shahshahaniOrthoProj hH hx W) :=
  (isLinearProjectorOnto_iff W _).mpr
    ⟨shahshahaniOrthoProj_apply_mem hH hx W,
      fun _ hv ↦ (shahshahaniOrthoProj_eq_self_iff hH hx W).mpr hv⟩

/-- Pointwise dissipativity preservation at $x \in U$: for every $C^1$ dissipative vector field
$Q$ on $U$, the projected vector $P(Q(x))$ satisfies $D_x H(P(Q(x))) \le 0$. -/
def PreservesDissipativityAt (U : Set E) (H : E → ℝ) (P : E →ₗ[ℝ] E) (x : E) : Prop :=
  ∀ Q : E → E, ContDiffOn ℝ 1 Q U → IsDissipativeOn U H Q → fderiv ℝ H x (P (Q x)) ≤ 0

end CoreDefinitions

section ChartDefinitions

variable {P E : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An $m$-dimensional $C^2$ ansatz submanifold chart $F : B_m \to U$ (`Section 2`). -/
structure ImmersedAnsatzChart (U : Set E) where
  /-- Parameter domain $B_m$. -/
  domain : Set P
  /-- The parameter domain is open. -/
  domain_isOpen : IsOpen domain
  /-- The parameter domain is convex. -/
  domain_convex : Convex ℝ domain
  /-- The immersion map $F : P \to E$. -/
  map : P → E
  /-- $F$ is twice continuously differentiable on $B_m$. -/
  contDiffOn : ContDiffOn ℝ 2 map domain
  /-- $F$ maps $B_m$ into $U$. -/
  mapsTo : Set.MapsTo map domain U
  /-- $F$ is injective on $B_m$. -/
  injOn : Set.InjOn map domain
  /-- $D_p F$ is injective at every $p \in B_m$. -/
  immersion : ∀ p ∈ domain, Function.Injective (fderiv ℝ map p)

/-- The tangent space $T_{F(p)} M = \mathrm{range}(D_p F) \le E$ of an ansatz chart at $p$. -/
noncomputable def chartTangentSpace {U : Set E} (F : ImmersedAnsatzChart (P := P) U) (p : P) :
    Submodule ℝ E :=
  LinearMap.range (fderiv ℝ F.map p).toLinearMap

/-- Chain rule for restricting $H$ to the chart $F$:
$D_p(H \circ F)(v) = D_{F(p)} H(D_p F(v))$. -/
theorem fderiv_comp_chart {U : Set E} {H : E → ℝ} (hH : StronglyConvexLyapunov U H)
    (F : ImmersedAnsatzChart (P := P) U) {p : P} (hp : p ∈ F.domain) (v : P) :
    fderiv ℝ (H ∘ F.map) p v = fderiv ℝ H (F.map p) (fderiv ℝ F.map p v) := by
  have hH_diff : DifferentiableAt ℝ H (F.map p) :=
    (hH.contDiffOn.contDiffAt (hH.isOpen.mem_nhds (F.mapsTo hp))).differentiableAt (by simp)
  have hF_diff : DifferentiableAt ℝ F.map p :=
    (F.contDiffOn.contDiffAt (F.domain_isOpen.mem_nhds hp)).differentiableAt (by simp)
  rw [fderiv_comp p hH_diff hF_diff, ContinuousLinearMap.comp_apply]

/-- A projector field $p \mapsto \mathcal{P}_p$ along an ansatz chart $F : B_m \to U$ preserves
dissipativity if for every $p \in B_m$, $\mathcal{P}_p$ is a linear projector onto
$T_{F(p)} M$ and preserves dissipativity at $F(p)$. -/
def PreservesDissipativityOnChart (U : Set E) (H : E → ℝ) (F : ImmersedAnsatzChart (P := P) U)
    (proj : P → E →ₗ[ℝ] E) : Prop :=
  ∀ p ∈ F.domain,
    IsLinearProjectorOnto (chartTangentSpace F p) (proj p) ∧
      PreservesDissipativityAt U H (proj p) (F.map p)

end ChartDefinitions

end Papers.arxiv_2410_11889
