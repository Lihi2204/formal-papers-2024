module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brayan M. Shali, Henk J. van Waarde,
   "Towards a representer theorem for identification of passive systems", arXiv:2404.08297 (v1),
   https://arxiv.org/abs/2404.08297. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2404_08297.Operators

import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Operator-Valued Reproducing Kernel Hilbert Spaces, Feature Maps, and Representer Theory

This module formalizes the theory of operator-valued reproducing kernel Hilbert spaces on a
real Hilbert space `U` (without any finite-dimensionality restriction), including symmetry and
positive semidefiniteness of operator-valued kernels, the Moore–Aronszajn correspondence,
associated Gram operators on `Uⁿ`, feature-map factorizations and closed feature-span realizations,
and regularized least-squares representer theory, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_08297.IsReproducingKernel`,
  `Papers.arxiv_2404_08297.isReproducingKernel_kernel`,
  `Papers.arxiv_2404_08297.isReproducingKernel_iff_eq_kernel`,
  `Papers.arxiv_2404_08297.norm_eval_le_of_reproducing_property`,
  `Papers.arxiv_2404_08297.rkhsOfReproducingProperty`: reproducing-kernel predicate matching the
  source inner-product identity, automatic boundedness of pointwise evaluation from the algebraic
  reproducing property, lifting to `RKHS ℝ H U U`, and uniqueness.
* `Papers.arxiv_2404_08297.IsSymmetricKernel`, `Papers.arxiv_2404_08297.IsPosSemidefKernel`,
  `Papers.arxiv_2404_08297.posSemidef_matrix_of_iff`,
  `Papers.arxiv_2404_08297.exists_rkhs_isReproducingKernel_iff`: operator-kernel symmetry and
  positive semidefiniteness, equivalence with `Matrix.PosSemidef`, and the Moore–Aronszajn theorem.
* `Papers.arxiv_2404_08297.gramOp`,
  `Papers.arxiv_2404_08297.isSymmetricKernel_and_isPosSemidefKernel_iff_gramOp`: the block Gram
  operator `K ∈ ℬ(Uⁿ)` and characterization of kernel symmetry and positive semidefiniteness via
  self-adjointness and nonnegativity of all Gram operators.
* `Papers.arxiv_2404_08297.featureKernel`,
  `Papers.arxiv_2404_08297.isSymmetricKernel_and_isPosSemidefKernel_iff_exists_featureMap`,
  `Papers.arxiv_2404_08297.featureClosure`, `Papers.arxiv_2404_08297.featureOp`,
  `Papers.arxiv_2404_08297.instRKHSFeatureClosure`,
  `Papers.arxiv_2404_08297.featureRKHSEquiv`: feature-map kernel factorization
  `k(u, v) = φ(u)* φ(v)`, equivalence with symmetric positive semidefinite kernels, canonical
  `RKHS` structure on the closed feature span `W̄`, and isometric equivalence with any RKHS having
  reproducing kernel `featureKernel φ`.
* `Papers.arxiv_2404_08297.rkhsUnsquaredCost`, `Papers.arxiv_2404_08297.rkhsRidgeCost`,
  `Papers.arxiv_2404_08297.gramResolventEquiv`, `Papers.arxiv_2404_08297.representerCoeff`,
  `Papers.arxiv_2404_08297.representerOp`, `Papers.arxiv_2404_08297.featureRidgeCost`,
  `Papers.arxiv_2404_08297.representerWeight`: literal unsquared and standard squared-norm
  regularized least-squares objectives, unique normal-equation coefficients `(K + γ I) c = y`,
  counterexample to the literal unsquared formula, and unique global optimality for the
  squared-norm objective in both operator and feature-space forms.

## Source correspondence

* Section IV (`sec:RKHS`, `arXiv:2404.08297v1`, lines 229–251, Definitions 1–3, equation (13) /
  `eq:reproducing_property`, equation (14) / `eq:pos_ker`): `IsReproducingKernel`,
  `norm_eval_le_of_reproducing_property`, `rkhsOfReproducingProperty`, `IsSymmetricKernel`,
  `IsPosSemidefKernel`, `posSemidef_matrix_of_iff`, `exists_rkhs_isReproducingKernel_iff`.
* Section IV-A (lines 252–263, equations (15)–(16) / `eq:Gram`): `gramOp`, `inner_gramOp`,
  `isSymmetricKernel_and_isPosSemidefKernel_iff_gramOp`.
* Section IV-B (lines 264–275, Proposition 1, equation (17)): `featureKernel`,
  `gramOp_featureKernel_eq_adjoint_comp_rowCLM`,
  `isSymmetricKernel_and_isPosSemidefKernel_iff_exists_featureMap`, `featureClosure`, `featureOp`,
  `instRKHSFeatureClosure`, `featureRKHSEquiv`,
  `existsUnique_featureClosure_of_isReproducingKernel`.
* Section IV-C (lines 276–317, Proposition 2 / `prop:representer`, equations (18)–(24) /
  `eq:min`, `eq:Ghat_k`, `eq:representer_coeff`, `eq:min_w`, `eq:w_representer`):
  `rkhsUnsquaredCost`, `rkhsRidgeCost`, `gramResolventEquiv`, `existsUnique_representerCoeff`,
  `representerCoeff`, `representerOp`, `isMinOn_rkhsRidgeCost_iff_eq_representerOp`,
  `featureRidgeCost`, `representerWeight`,
  `mem_and_isMinOn_featureRidgeCost_iff_eq_representerWeight`.

## Formalization Notes

* In Section IV-C (`arXiv:2404.08297v1`, equations (18) / `eq:min` and (23) / `eq:min_w`, and
  Proposition 2 / `prop:representer`), the regularized least-squares objectives are written with an
  unsquared Hilbert norm `L(G) + γ ‖G‖` and `L(w) + γ ‖w‖`, whereas the linear normal system
  `(K + γ I) c = y` in Proposition 2 is the first-order optimality condition for the squared-norm
  ridge objective `L(G) + γ ‖G‖²` (`L(w) + γ ‖w‖²`). On `U = EuclideanSpace ℝ (Fin 1)` with identity
  feature map, `u₀ = y₀ = e₀`, and `γ = 2`, the formula `Ĝ` has unsquared cost `10 / 9 > 1`,
  strictly larger than the unsquared cost `1` of the zero operator
  (`rkhsUnsquaredCost_zero_lt_representer`, `not_isMinOn_rkhsUnsquaredCost_representer`). Both the
  literal unsquared functional and the repaired squared-norm functional (with unique global
  optimality) are formalized below.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2404_08297

universe u

/-! ### Reproducing kernels, symmetry, positive semidefiniteness, and Moore–Aronszajn -/

section ReproducingKernels

section AlgebraicBound

variable {U H : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If a linear map `ι : H →ₗ[ℝ] (U → U)` admits a kernel `k : U → U → (U →L[ℝ] U)` whose
sections `x ↦ k x u v` lie in the image of `ι` and satisfy `⟪v, ι G u⟫_ℝ = ⟪G, h⟫_ℝ`, then every
pointwise evaluation `G ↦ ι G u` is automatically bounded with norm at most `√‖k u u‖`. -/
theorem norm_eval_le_of_reproducing_property (ι : H →ₗ[ℝ] (U → U))
    (k : U → U → (U →L[ℝ] U))
    (hex : ∀ u v : U, ∃ h : H, ∀ x : U, ι h x = k x u v)
    (hrep : ∀ (u v : U) (G h : H), (∀ x : U, ι h x = k x u v) → ⟪v, ι G u⟫_ℝ = ⟪G, h⟫_ℝ)
    (G : H) (u : U) :
    ‖ι G u‖ ≤ Real.sqrt ‖k u u‖ * ‖G‖ := by
  set v : U := ι G u
  by_cases hv : v = 0
  · rw [hv, norm_zero]
    positivity
  obtain ⟨h, hh⟩ := hex u v
  have hh_sq : ‖h‖ ^ 2 ≤ (Real.sqrt ‖k u u‖ * ‖v‖) ^ 2 := by
    calc ‖h‖ ^ 2 = ⟪h, h⟫_ℝ := (real_inner_self_eq_norm_sq h).symm
      _ = ⟪v, ι h u⟫_ℝ := (hrep u v h h hh).symm
      _ = ⟪v, k u u v⟫_ℝ := by rw [hh u]
      _ ≤ ‖v‖ * ‖k u u v‖ := real_inner_le_norm v (k u u v)
      _ ≤ ‖v‖ * (‖k u u‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left ((k u u).le_opNorm v) (norm_nonneg v)
      _ = ‖k u u‖ * ‖v‖ ^ 2 := by ring
      _ = (Real.sqrt ‖k u u‖ * ‖v‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (norm_nonneg (k u u))]
  have hh_norm : ‖h‖ ≤ Real.sqrt ‖k u u‖ * ‖v‖ :=
    (sq_le_sq₀ (norm_nonneg h) (by positivity)).mp hh_sq
  have hv_sq : ‖v‖ * ‖v‖ ≤ (Real.sqrt ‖k u u‖ * ‖G‖) * ‖v‖ := by
    calc ‖v‖ * ‖v‖ = ⟪v, v⟫_ℝ := by rw [real_inner_self_eq_norm_sq, sq]
      _ = ⟪G, h⟫_ℝ := hrep u v G h hh
      _ ≤ ‖G‖ * ‖h‖ := real_inner_le_norm G h
      _ ≤ ‖G‖ * (Real.sqrt ‖k u u‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left hh_norm (norm_nonneg G)
      _ = (Real.sqrt ‖k u u‖ * ‖G‖) * ‖v‖ := by ring
  exact le_of_mul_le_mul_right hv_sq (norm_pos_iff.mpr hv)

/-- Any injective linear map `ι : H →ₗ[ℝ] (U → U)` admitting a kernel `k` with the reproducing
property lifts canonically to an `RKHS ℝ H U U` structure because pointwise evaluation is
automatically continuous. -/
@[instance_reducible]
def rkhsOfReproducingProperty (ι : H →ₗ[ℝ] (U → U)) (hι : Function.Injective ι)
    (k : U → U → (U →L[ℝ] U))
    (hex : ∀ u v : U, ∃ h : H, ∀ x : U, ι h x = k x u v)
    (hrep : ∀ (u v : U) (G h : H), (∀ x : U, ι h x = k x u v) → ⟪v, ι G u⟫_ℝ = ⟪G, h⟫_ℝ) :
    RKHS ℝ H U U where
  coeCLM := ContinuousLinearMap.pi fun u : U ↦
    LinearMap.mkContinuous
      ((LinearMap.proj u).comp ι)
      (Real.sqrt ‖k u u‖)
      (fun G ↦ norm_eval_le_of_reproducing_property ι k hex hrep G u)
  coeCLM_injective := hι

theorem coeCLM_rkhsOfReproducingProperty_apply (ι : H →ₗ[ℝ] (U → U))
    (hι : Function.Injective ι) (k : U → U → (U →L[ℝ] U))
    (hex : ∀ u v : U, ∃ h : H, ∀ x : U, ι h x = k x u v)
    (hrep : ∀ (u v : U) (G h : H), (∀ x : U, ι h x = k x u v) → ⟪v, ι G u⟫_ℝ = ⟪G, h⟫_ℝ)
    (G : H) (u : U) :
    @RKHS.coeCLM ℝ H U U _ _ _ _ _ (rkhsOfReproducingProperty ι hι k hex hrep) G u = ι G u := by
  rfl

end AlgebraicBound

/-- A map `k : U → U → (U →L[ℝ] U)` is a reproducing kernel for an operator-valued reproducing
kernel Hilbert space `H` on `U` if every section `x ↦ k x u v` belongs to `H` and satisfies the
reproducing identity `⟪v, G u⟫_ℝ = ⟪G, h⟫_ℝ` for all `G : H`. -/
def IsReproducingKernel {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H U U]
    (k : U → U → (U →L[ℝ] U)) : Prop :=
  (∀ u v : U, ∃ h : H, ∀ x : U, h x = k x u v) ∧
    ∀ (u v : U) (G h : H), (∀ x : U, h x = k x u v) → ⟪v, G u⟫_ℝ = ⟪G, h⟫_ℝ

theorem isReproducingKernel_def {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H U U]
    (k : U → U → (U →L[ℝ] U)) :
    IsReproducingKernel H k =
      ((∀ u v : U, ∃ h : H, ∀ x : U, h x = k x u v) ∧
        ∀ (u v : U) (G h : H), (∀ x : U, h x = k x u v) → ⟪v, G u⟫_ℝ = ⟪G, h⟫_ℝ) := by
  rfl

@[simp, grind =]
theorem isReproducingKernel_iff {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H U U]
    {k : U → U → (U →L[ℝ] U)} :
    IsReproducingKernel H k ↔
      (∀ u v : U, ∃ h : H, ∀ x : U, h x = k x u v) ∧
        ∀ (u v : U) (G h : H), (∀ x : U, h x = k x u v) → ⟪v, G u⟫_ℝ = ⟪G, h⟫_ℝ := by
  rfl

/-- An operator-valued kernel `k : U → U → (U →L[ℝ] U)` is symmetric if `(k u v)* = k v u` for
all `u, v : U`. -/
def IsSymmetricKernel {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] (k : U → U → (U →L[ℝ] U)) : Prop :=
  ∀ u v : U, (k u v).adjoint = k v u

theorem isSymmetricKernel_def {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] (k : U → U → (U →L[ℝ] U)) :
    IsSymmetricKernel k = ∀ u v : U, (k u v).adjoint = k v u := by
  rfl

@[simp, grind =]
theorem isSymmetricKernel_iff {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] {k : U → U → (U →L[ℝ] U)} :
    IsSymmetricKernel k ↔ ∀ u v : U, (k u v).adjoint = k v u := by
  rfl

/-- An operator-valued kernel `k : U → U → (U →L[ℝ] U)` is positive semidefinite if
`0 ≤ ∑ i, ∑ j, ⟪v i, k (u i) (u j) (v j)⟫_ℝ` for every finite family of inputs and test vectors. -/
def IsPosSemidefKernel {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (k : U → U → (U →L[ℝ] U)) : Prop :=
  ∀ (n : ℕ) (u v : Fin n → U), 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ⟪v i, k (u i) (u j) (v j)⟫_ℝ

theorem isPosSemidefKernel_def {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (k : U → U → (U →L[ℝ] U)) :
    IsPosSemidefKernel k =
      ∀ (n : ℕ) (u v : Fin n → U), 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ⟪v i, k (u i) (u j) (v j)⟫_ℝ := by
  rfl

@[simp, grind =]
theorem isPosSemidefKernel_iff {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {k : U → U → (U →L[ℝ] U)} :
    IsPosSemidefKernel k ↔
      ∀ (n : ℕ) (u v : Fin n → U), 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ⟪v i, k (u i) (u j) (v j)⟫_ℝ := by
  rfl

/-- When `H` is lifted to `RKHS ℝ H U U` via `rkhsOfReproducingProperty`, `k` is a reproducing
kernel for `H`. -/
theorem isReproducingKernel_rkhsOfReproducingProperty
    {U H : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : H →ₗ[ℝ] (U → U)) (hι : Function.Injective ι) (k : U → U → (U →L[ℝ] U))
    (hex : ∀ u v : U, ∃ h : H, ∀ x : U, ι h x = k x u v)
    (hrep : ∀ (u v : U) (G h : H), (∀ x : U, ι h x = k x u v) → ⟪v, ι G u⟫_ℝ = ⟪G, h⟫_ℝ) :
    let _ : RKHS ℝ H U U := rkhsOfReproducingProperty ι hι k hex hrep
    IsReproducingKernel H k := by
  let _ : RKHS ℝ H U U := rkhsOfReproducingProperty ι hι k hex hrep
  exact ⟨hex, hrep⟩

section CompleteU

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- The canonical kernel `RKHS.kernel H` of a complete operator-valued RKHS `H` satisfies
`IsReproducingKernel H`. -/
theorem isReproducingKernel_kernel (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H U U] :
    IsReproducingKernel H (fun x y ↦ RKHS.kernel H x y) := by
  refine ⟨fun u v ↦ ⟨RKHS.kerFun H u v, fun x ↦ RKHS.kerFun_apply H u v x⟩,
    fun u v G h hh ↦ ?_⟩
  have h_eq : h = RKHS.kerFun H u v :=
    RKHS.ext fun x ↦ by rw [hh x, RKHS.kerFun_apply]
  rw [h_eq, RKHS.inner_kerFun, real_inner_comm]

/-- If `k₁` and `k₂` are reproducing kernels for `H`, then `k₁ x y = (k₂ y x).adjoint`. -/
private theorem adjoint_eq_of_isReproducingKernel
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H U U]
    {k₁ k₂ : U → U → (U →L[ℝ] U)}
    (hk₁ : IsReproducingKernel H k₁) (hk₂ : IsReproducingKernel H k₂) (x y : U) :
    k₁ x y = (k₂ y x).adjoint := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℝ fun w ↦ ?_
  obtain ⟨h₁, hh₁⟩ := hk₁.1 y v
  obtain ⟨h₂, hh₂⟩ := hk₂.1 x w
  calc ⟪w, k₁ x y v⟫_ℝ = ⟪w, h₁ x⟫_ℝ := by rw [hh₁ x]
    _ = ⟪h₁, h₂⟫_ℝ := hk₂.2 x w h₁ h₂ hh₂
    _ = ⟪h₂, h₁⟫_ℝ := real_inner_comm h₂ h₁
    _ = ⟪v, h₂ y⟫_ℝ := (hk₁.2 y v h₂ h₁ hh₁).symm
    _ = ⟪v, k₂ y x w⟫_ℝ := by rw [hh₂ y]
    _ = ⟪w, (k₂ y x).adjoint v⟫_ℝ := by
        rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_right]

/-- Every reproducing kernel on `H` is symmetric. -/
theorem IsReproducingKernel.isSymmetricKernel
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H U U]
    {k : U → U → (U →L[ℝ] U)} (hk : IsReproducingKernel H k) :
    IsSymmetricKernel k := fun u v ↦
  (adjoint_eq_of_isReproducingKernel hk hk v u).symm

omit [CompleteSpace U] in
/-- Every reproducing kernel on `H` is positive semidefinite. -/
theorem IsReproducingKernel.isPosSemidefKernel
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H U U]
    {k : U → U → (U →L[ℝ] U)} (hk : IsReproducingKernel H k) :
    IsPosSemidefKernel k := by
  intro n u v
  choose h hh using fun i : Fin n ↦ hk.1 (u i) (v i)
  have hinner : ∀ i j : Fin n, ⟪v i, k (u i) (u j) (v j)⟫_ℝ = ⟪h i, h j⟫_ℝ := fun i j ↦ by
    rw [← hh j (u i), hk.2 (u i) (v i) (h j) (h i) (hh i), real_inner_comm]
  simp_rw [hinner, ← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq]
  exact sq_nonneg _

/-- Every reproducing kernel is both symmetric and positive semidefinite. -/
theorem IsReproducingKernel.isSymmetricKernel_and_isPosSemidefKernel
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H U U]
    {k : U → U → (U →L[ℝ] U)} (hk : IsReproducingKernel H k) :
    IsSymmetricKernel k ∧ IsPosSemidefKernel k :=
  ⟨hk.isSymmetricKernel, hk.isPosSemidefKernel⟩

/-- Uniqueness of the reproducing kernel of an operator-valued RKHS `H`. -/
theorem IsReproducingKernel.eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H U U]
    {k₁ k₂ : U → U → (U →L[ℝ] U)}
    (hk₁ : IsReproducingKernel H k₁) (hk₂ : IsReproducingKernel H k₂) :
    k₁ = k₂ := by
  funext x y
  rw [adjoint_eq_of_isReproducingKernel hk₁ hk₂ x y, hk₂.isSymmetricKernel y x]

/-- On a complete RKHS `H`, `IsReproducingKernel H k` holds if and only if `k` agrees pointwise
with `RKHS.kernel H`. -/
theorem isReproducingKernel_iff_eq_kernel
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H U U]
    {k : U → U → (U →L[ℝ] U)} :
    IsReproducingKernel H k ↔ ∀ x y : U, k x y = RKHS.kernel H x y := by
  constructor
  · intro hk x y
    exact congr_fun (congr_fun (hk.eq (isReproducingKernel_kernel H)) x) y
  · intro hk
    have hfun : k = fun x y ↦ RKHS.kernel H x y := funext fun x ↦ funext (hk x)
    rw [hfun]
    exact isReproducingKernel_kernel H

omit [InnerProductSpace ℝ U] [CompleteSpace U] in
private theorem finsupp_sum_finset_sum {α : Type*} {s : Finset α}
    (f : α → U →₀ U) (g : U → U → ℝ)
    (hg0 : ∀ x, g x 0 = 0) (hg_add : ∀ x w₁ w₂, g x (w₁ + w₂) = g x w₁ + g x w₂) :
    (∑ i ∈ s, f i).sum g = ∑ i ∈ s, (f i).sum g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finsupp.sum_add_index' hg0 hg_add, ih, Finset.sum_insert ha]

/-- Bridge between Mathlib's `Matrix.PosSemidef` on operator matrices and the kernel symmetry and
positive-semidefiniteness conditions. -/
theorem posSemidef_matrix_of_iff {k : U → U → (U →L[ℝ] U)} :
    (Matrix.of k).PosSemidef ↔ IsSymmetricKernel k ∧ IsPosSemidefKernel k := by
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  have hHerm : (Matrix.of k).IsHermitian ↔ IsSymmetricKernel k := by
    rw [Matrix.IsHermitian, isSymmetricKernel_iff]
    constructor
    · intro h u v
      have huv := congr_fun (congr_fun h v) u
      simpa [Matrix.conjTranspose_apply, ContinuousLinearMap.star_eq_adjoint] using huv
    · intro h
      ext u v x
      have hvu := h v u
      simpa [Matrix.conjTranspose_apply, ContinuousLinearMap.star_eq_adjoint] using
        congr_arg (fun T : U →L[ℝ] U ↦ T x) hvu
  rw [hHerm]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hpsd n u v
    classical
    let vv : U →₀ U := ∑ i : Fin n, Finsupp.single (u i) (v i)
    have hre := hpsd vv
    simp only [RCLike.re_to_real, Matrix.of_apply] at hre
    have hinner1 : ∀ x' w',
        vv.sum (fun x w ↦ ⟪k x' x w, w'⟫_ℝ) = ∑ j : Fin n, ⟪k x' (u j) (v j), w'⟫_ℝ := by
      intro x' w'
      rw [finsupp_sum_finset_sum (fun j ↦ Finsupp.single (u j) (v j))
        (fun x w ↦ ⟪k x' x w, w'⟫_ℝ)
        (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [map_add, inner_add_left])]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finsupp.sum_single_index (by simp)]
    have hinner2 :
        (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪k x' x w, w'⟫_ℝ) =
          ∑ i : Fin n, ∑ j : Fin n, ⟪v i, k (u i) (u j) (v j)⟫_ℝ := by
      rw [Finsupp.sum_comm]
      simp_rw [hinner1]
      rw [finsupp_sum_finset_sum (fun i ↦ Finsupp.single (u i) (v i))
        (fun x' w' ↦ ∑ j : Fin n, ⟪k x' (u j) (v j), w'⟫_ℝ)
        (fun _ ↦ by simp)
        (fun _ _ _ ↦ by simp_rw [inner_add_right, Finset.sum_add_distrib])]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_single_index (by simp)]
      exact Finset.sum_congr rfl fun j _ ↦ real_inner_comm _ _
    rwa [hinner2] at hre
  · intro hpsd vv
    classical
    simp only [RCLike.re_to_real, Matrix.of_apply, Finsupp.sum]
    let e := vv.support.equivFin.symm
    let u : Fin vv.support.card → U := fun i ↦ (e i : U)
    let v : Fin vv.support.card → U := fun i ↦ vv (e i)
    have hsum :
        (∑ x ∈ vv.support, ∑ x' ∈ vv.support, ⟪k x' x (vv x), vv x'⟫_ℝ) =
          ∑ i : Fin vv.support.card, ∑ j : Fin vv.support.card,
            ⟪v i, k (u i) (u j) (v j)⟫_ℝ := by
      rw [← Finset.sum_coe_sort vv.support]
      simp_rw [← Finset.sum_coe_sort vv.support]
      rw [← Equiv.sum_comp e]
      simp_rw [← Equiv.sum_comp e]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      exact real_inner_comm _ _
    rw [hsum]
    exact hpsd vv.support.card u v

/-- Moore–Aronszajn existence theorem for operator-valued kernels on a complete real Hilbert space:
if `k` is symmetric and positive semidefinite, there exists a complete RKHS `H` on `U` admitting
`k` as its reproducing kernel. -/
theorem exists_rkhs_isReproducingKernel_of_isSymmetricKernel_of_isPosSemidefKernel
    {k : U → U → (U →L[ℝ] U)} (hk_sym : IsSymmetricKernel k) (hk_psd : IsPosSemidefKernel k) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H U U), IsReproducingKernel H k := by
  let : Fact (Matrix.of k).PosSemidef := ⟨posSemidef_matrix_of_iff.mpr ⟨hk_sym, hk_psd⟩⟩
  refine ⟨RKHS.OfKernel (Matrix.of k), inferInstance, inferInstance, inferInstance, inferInstance,
    isReproducingKernel_iff_eq_kernel.mpr fun x y ↦ ?_⟩
  rw [RKHS.OfKernel.kernel_ofKernel]
  rfl

/-- Full Moore–Aronszajn equivalence: an operator-valued map `k : U → U → (U →L[ℝ] U)` is the
reproducing kernel of some complete RKHS `H` on `U` if and only if `k` is symmetric and positive
semidefinite. -/
theorem exists_rkhs_isReproducingKernel_iff {k : U → U → (U →L[ℝ] U)} :
    (∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H U U), IsReproducingKernel H k) ↔
      IsSymmetricKernel k ∧ IsPosSemidefKernel k :=
  ⟨fun ⟨_, _, _, _, _, hk⟩ ↦ hk.isSymmetricKernel_and_isPosSemidefKernel,
    fun ⟨hk_sym, hk_psd⟩ ↦
      exists_rkhs_isReproducingKernel_of_isSymmetricKernel_of_isPosSemidefKernel hk_sym hk_psd⟩

end CompleteU

end ReproducingKernels

/-! ### Gram operator on `Uⁿ` -/

section GramOperator

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The block Gram operator `K ∈ ℬ(Uⁿ)` associated with an operator-valued kernel `k` and sample
inputs `u : Fin n → U`, with `(i, j)`-th block `k (u i) (u j)`. -/
def gramOp {n : ℕ} (k : U → U → (U →L[ℝ] U)) (u : Fin n → U) :
    SignalTuple n U →L[ℝ] SignalTuple n U :=
  blockCLM (Matrix.of fun i j ↦ k (u i) (u j))

theorem gramOp_def {n : ℕ} (k : U → U → (U →L[ℝ] U)) (u : Fin n → U) :
    gramOp k u = blockCLM (Matrix.of fun i j ↦ k (u i) (u j)) := by
  rfl

@[simp, grind =]
theorem gramOp_apply {n : ℕ} (k : U → U → (U →L[ℝ] U)) (u : Fin n → U)
    (v : SignalTuple n U) (i : Fin n) :
    gramOp k u v i = ∑ j : Fin n, k (u i) (u j) (v j) := by
  simp [gramOp_def]

@[simp]
theorem blockEntries_gramOp {n : ℕ} (k : U → U → (U →L[ℝ] U)) (u : Fin n → U) :
    blockEntries (gramOp k u) = Matrix.of fun i j ↦ k (u i) (u j) := by
  rw [gramOp_def, blockEntries_blockCLM]

/-- Quadratic-form expansion of the Gram operator:
`⟪gramOp k u v, v⟫_ℝ = ∑ i, ∑ j, ⟪v i, k (u i) (u j) (v j)⟫_ℝ`. -/
theorem inner_gramOp {n : ℕ} (k : U → U → (U →L[ℝ] U)) (u : Fin n → U)
    (v : SignalTuple n U) :
    ⟪gramOp k u v, v⟫_ℝ = ∑ i : Fin n, ∑ j : Fin n, ⟪v i, k (u i) (u j) (v j)⟫_ℝ := by
  rw [gramOp_def, inner_blockCLM]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.of_apply, real_inner_comm]

theorem gramOp_mem_nonnegCLMSet_of_isPosSemidefKernel {n : ℕ} {k : U → U → (U →L[ℝ] U)}
    (hk : IsPosSemidefKernel k) (u : Fin n → U) :
    gramOp k u ∈ nonnegCLMSet (SignalTuple n U) := by
  rw [mem_nonnegCLMSet_iff, isNonnegOp_iff]
  intro v
  rw [inner_gramOp]
  exact hk n u (fun i ↦ v i)

theorem isPosSemidefKernel_iff_forall_gramOp_mem_nonnegCLMSet {k : U → U → (U →L[ℝ] U)} :
    IsPosSemidefKernel k ↔
      ∀ (n : ℕ) (u : Fin n → U), gramOp k u ∈ nonnegCLMSet (SignalTuple n U) := by
  constructor
  · exact fun hk n u ↦ gramOp_mem_nonnegCLMSet_of_isPosSemidefKernel hk u
  · intro h n u v
    have hv := isNonnegOp_iff.mp (mem_nonnegCLMSet_iff.mp (h n u)) (WithLp.toLp 2 v)
    rwa [inner_gramOp] at hv

section CompleteGram

variable [CompleteSpace U]

theorem isSelfAdjoint_gramOp_of_isSymmetricKernel {n : ℕ} {k : U → U → (U →L[ℝ] U)}
    (hk : IsSymmetricKernel k) (u : Fin n → U) :
    IsSelfAdjoint (gramOp k u) := by
  rw [gramOp_def, isSelfAdjoint_blockCLM_iff]
  intro i j
  exact hk (u i) (u j)

theorem isSymmetricKernel_iff_forall_isSelfAdjoint_gramOp {k : U → U → (U →L[ℝ] U)} :
    IsSymmetricKernel k ↔ ∀ (n : ℕ) (u : Fin n → U), IsSelfAdjoint (gramOp k u) := by
  constructor
  · exact fun hk n u ↦ isSelfAdjoint_gramOp_of_isSymmetricKernel hk u
  · intro h x y
    have h2 := h 2 ![x, y]
    rw [gramOp_def, isSelfAdjoint_blockCLM_iff] at h2
    exact h2 0 1

/-- When `k` is symmetric and positive semidefinite, every Gram operator `gramOp k u` is a
self-adjoint positive operator on `SignalTuple n U`. -/
theorem isPositive_gramOp {n : ℕ} {k : U → U → (U →L[ℝ] U)}
    (hk_sym : IsSymmetricKernel k) (hk_psd : IsPosSemidefKernel k) (u : Fin n → U) :
    (gramOp k u).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff']
  refine ⟨isSelfAdjoint_gramOp_of_isSymmetricKernel hk_sym u, fun v ↦ ?_⟩
  rw [RCLike.nonneg_iff]
  refine ⟨?_, rfl⟩
  simp only [RCLike.re_to_real]
  exact isNonnegOp_iff.mp
    (mem_nonnegCLMSet_iff.mp (gramOp_mem_nonnegCLMSet_of_isPosSemidefKernel hk_psd u)) v

/-- An operator-valued kernel `k` is symmetric and positive semidefinite if and only if for every
`n : ℕ` and `u : Fin n → U`, the Gram operator `gramOp k u` is self-adjoint and nonnegative. -/
theorem isSymmetricKernel_and_isPosSemidefKernel_iff_gramOp {k : U → U → (U →L[ℝ] U)} :
    IsSymmetricKernel k ∧ IsPosSemidefKernel k ↔
      ∀ (n : ℕ) (u : Fin n → U),
        IsSelfAdjoint (gramOp k u) ∧ gramOp k u ∈ nonnegCLMSet (SignalTuple n U) := by
  rw [isSymmetricKernel_iff_forall_isSelfAdjoint_gramOp,
    isPosSemidefKernel_iff_forall_gramOp_mem_nonnegCLMSet]
  exact ⟨fun ⟨h₁, h₂⟩ n u ↦ ⟨h₁ n u, h₂ n u⟩, fun h ↦ ⟨fun n u ↦ (h n u).1, fun n u ↦ (h n u).2⟩⟩

end CompleteGram

end GramOperator

/-! ### Feature maps, kernel factorization, and feature-space RKHS realization -/

section FeatureMap

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- The operator-valued kernel `featureKernel ϕ u v = (ϕ u)* (ϕ v)` induced by a feature map
`ϕ : U → (U →L[ℝ] W)` into a complete real Hilbert space `W`. -/
def featureKernel (ϕ : U → (U →L[ℝ] W)) (u v : U) : U →L[ℝ] U :=
  (ϕ u).adjoint.comp (ϕ v)

theorem featureKernel_def (ϕ : U → (U →L[ℝ] W)) (u v : U) :
    featureKernel ϕ u v = (ϕ u).adjoint.comp (ϕ v) := by
  rfl

@[simp, grind =]
theorem featureKernel_apply (ϕ : U → (U →L[ℝ] W)) (u v x : U) :
    featureKernel ϕ u v x = (ϕ u).adjoint (ϕ v x) := by
  rfl

theorem inner_featureKernel (ϕ : U → (U →L[ℝ] W)) (u v x y : U) :
    ⟪x, featureKernel ϕ u v y⟫_ℝ = ⟪ϕ u x, ϕ v y⟫_ℝ := by
  rw [featureKernel_apply, ContinuousLinearMap.adjoint_inner_right]

theorem isSymmetricKernel_featureKernel (ϕ : U → (U →L[ℝ] W)) :
    IsSymmetricKernel (featureKernel ϕ) := by
  intro u v
  rw [featureKernel_def, featureKernel_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

theorem isPosSemidefKernel_featureKernel (ϕ : U → (U →L[ℝ] W)) :
    IsPosSemidefKernel (featureKernel ϕ) := by
  intro n u v
  simp_rw [inner_featureKernel, ← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq]
  exact sq_nonneg _

theorem posSemidef_matrix_of_featureKernel (ϕ : U → (U →L[ℝ] W)) :
    (Matrix.of (featureKernel ϕ)).PosSemidef :=
  posSemidef_matrix_of_iff.mpr
    ⟨isSymmetricKernel_featureKernel ϕ, isPosSemidefKernel_featureKernel ϕ⟩

/-- Typeclass wrapper recording positive semidefiniteness of `Matrix.of (featureKernel ϕ)`. -/
instance instFactPosSemidefFeatureKernel (ϕ : U → (U →L[ℝ] W)) :
    Fact (Matrix.of (featureKernel ϕ)).PosSemidef :=
  ⟨posSemidef_matrix_of_featureKernel ϕ⟩

/-- The Gram operator of `featureKernel ϕ` at `u : Fin n → U` factors as `Φ* Φ`, where
`Φ = rowCLM (fun i ↦ ϕ (u i))`. -/
theorem gramOp_featureKernel_eq_adjoint_comp_rowCLM {n : ℕ} (ϕ : U → (U →L[ℝ] W))
    (u : Fin n → U) :
    gramOp (featureKernel ϕ) u =
      (rowCLM (fun i ↦ ϕ (u i))).adjoint.comp (rowCLM (fun i ↦ ϕ (u i))) := by
  rw [gramOp_def, adjoint_rowCLM_comp_rowCLM]
  rfl

/-- An operator-valued map `k : U → U → (U →L[ℝ] U)` is symmetric and positive semidefinite if and
only if there exist a real Hilbert space `W` and a feature map `ϕ : U → (U →L[ℝ] W)` such that
`k u v = (ϕ u)* (ϕ v)` for all `u, v : U`. -/
theorem isSymmetricKernel_and_isPosSemidefKernel_iff_exists_featureMap
    {k : U → U → (U →L[ℝ] U)} :
    IsSymmetricKernel k ∧ IsPosSemidefKernel k ↔
      ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W) (_ : CompleteSpace W)
        (ϕ : U → (U →L[ℝ] W)), ∀ u v : U, k u v = featureKernel ϕ u v := by
  constructor
  · rintro ⟨hk_sym, hk_psd⟩
    let : Fact (Matrix.of k).PosSemidef := ⟨posSemidef_matrix_of_iff.mpr ⟨hk_sym, hk_psd⟩⟩
    let W := RKHS.OfKernel (Matrix.of k)
    refine ⟨W, inferInstance, inferInstance, inferInstance, RKHS.kerFun W, fun u v ↦ ?_⟩
    rw [featureKernel_def, ← RKHS.kernel_apply W u v, RKHS.OfKernel.kernel_ofKernel]
    rfl
  · rintro ⟨W, _, _, _, ϕ, hk⟩
    have hfun : k = featureKernel ϕ := funext fun u ↦ funext (hk u)
    rw [hfun]
    exact ⟨isSymmetricKernel_featureKernel ϕ, isPosSemidefKernel_featureKernel ϕ⟩

omit [CompleteSpace U] [CompleteSpace W] in
/-- The closed linear span `W̄ ⊆ W` of all feature vectors `{ϕ v₁ v₂ | v₁, v₂ ∈ U}`. -/
def featureClosure (ϕ : U → (U →L[ℝ] W)) : Submodule ℝ W :=
  (Submodule.span ℝ {w : W | ∃ v₁ v₂ : U, w = ϕ v₁ v₂}).topologicalClosure

omit [CompleteSpace U] [CompleteSpace W] in
theorem featureClosure_def (ϕ : U → (U →L[ℝ] W)) :
    featureClosure ϕ =
      (Submodule.span ℝ {w : W | ∃ v₁ v₂ : U, w = ϕ v₁ v₂}).topologicalClosure := by
  rfl

omit [CompleteSpace U] [CompleteSpace W] in
theorem apply_mem_featureClosure (ϕ : U → (U →L[ℝ] W)) (v₁ v₂ : U) :
    ϕ v₁ v₂ ∈ featureClosure ϕ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨v₁, v₂, rfl⟩)

omit [CompleteSpace U] [CompleteSpace W] in
theorem isClosed_featureClosure (ϕ : U → (U →L[ℝ] W)) :
    IsClosed (featureClosure ϕ : Set W) :=
  Submodule.isClosed_topologicalClosure _

omit [CompleteSpace U] in
/-- Completeness of `featureClosure ϕ` as a closed subspace of the complete Hilbert space `W`. -/
instance instCompleteSpaceFeatureClosure (ϕ : U → (U →L[ℝ] W)) :
    CompleteSpace (featureClosure ϕ) :=
  (isClosed_featureClosure ϕ).completeSpace_coe

/-- The input-output operator `u ↦ (ϕ u)* w` associated with a feature weight `w : W`. -/
def featureOp (ϕ : U → (U →L[ℝ] W)) (w : W) (u : U) : U :=
  (ϕ u).adjoint w

theorem featureOp_def (ϕ : U → (U →L[ℝ] W)) (w : W) (u : U) :
    featureOp ϕ w u = (ϕ u).adjoint w := by
  rfl

@[grind =]
theorem featureOp_apply (ϕ : U → (U →L[ℝ] W)) (w : W) (u : U) :
    featureOp ϕ w u = (ϕ u).adjoint w := by
  rfl

/-- Canonical `RKHS ℝ (featureClosure ϕ) U U` structure on the closed feature span `W̄`, coercing
each `w : featureClosure ϕ` to the operator `featureOp ϕ (w : W)`. -/
instance instRKHSFeatureClosure (ϕ : U → (U →L[ℝ] W)) :
    RKHS ℝ (featureClosure ϕ) U U where
  coeCLM := ContinuousLinearMap.pi fun u : U ↦ (ϕ u).adjoint.comp (featureClosure ϕ).subtypeL
  coeCLM_injective := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hadj : ∀ v₁ : U, (ϕ v₁).adjoint (w : W) = 0 := fun v₁ ↦ congr_fun hw v₁
    let S : Set W := {z : W | ⟪(w : W), z⟫_ℝ = 0}
    have hS_closed : IsClosed S :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    have hspan :
        (Submodule.span ℝ {z : W | ∃ v₁ v₂ : U, z = ϕ v₁ v₂} : Set W) ⊆ S := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨v₁, v₂, rfl⟩
        change ⟪(w : W), ϕ v₁ v₂⟫_ℝ = 0
        rw [← ContinuousLinearMap.adjoint_inner_left, hadj v₁, inner_zero_left]
      · exact inner_zero_right (w : W)
      · intro x y _ _ hx hy
        change ⟪(w : W), x + y⟫_ℝ = 0
        rw [inner_add_right, hx, hy, add_zero]
      · intro r x _ hx
        change ⟪(w : W), r • x⟫_ℝ = 0
        rw [real_inner_smul_right, hx, mul_zero]
    have hw_mem : (w : W) ∈ S := by
      have hcl : (featureClosure ϕ : Set W) ⊆ S := by
        rw [featureClosure_def, Submodule.topologicalClosure_coe]
        exact closure_minimal hspan hS_closed
      exact hcl w.2
    exact Subtype.ext (inner_self_eq_zero.mp hw_mem)

theorem featureClosure_coe_apply (ϕ : U → (U →L[ℝ] W)) (w : featureClosure ϕ) (u : U) :
    (w : featureClosure ϕ) u = featureOp ϕ (w : W) u := by
  rw [← congr_fun (RKHS.coeCLM_apply w) u, featureOp_def]
  change (ContinuousLinearMap.pi fun x : U ↦ (ϕ x).adjoint.comp (featureClosure ϕ).subtypeL) w u =
    (ϕ u).adjoint (w : W)
  simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply]

theorem kerFun_featureClosure (ϕ : U → (U →L[ℝ] W)) (u v : U) :
    RKHS.kerFun (featureClosure ϕ) u v = ⟨ϕ u v, apply_mem_featureClosure ϕ u v⟩ := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [RKHS.kerFun_inner, featureClosure_coe_apply, featureOp_def,
    ContinuousLinearMap.adjoint_inner_right]
  rfl

@[simp]
theorem kernel_featureClosure (ϕ : U → (U →L[ℝ] W)) :
    RKHS.kernel (featureClosure ϕ) = Matrix.of (featureKernel ϕ) := by
  ext x y v
  rw [← RKHS.kerFun_apply, kerFun_featureClosure, featureClosure_coe_apply, featureOp_def]
  rfl

theorem isReproducingKernel_featureClosure (ϕ : U → (U →L[ℝ] W)) :
    IsReproducingKernel (featureClosure ϕ) (featureKernel ϕ) :=
  isReproducingKernel_iff_eq_kernel.mpr fun x y ↦ by rw [kernel_featureClosure]; rfl

/-- Linear isometric equivalence `featureClosure ϕ ≃ₗᵢ[ℝ] H` between the closed feature span `W̄`
and any complete operator-valued RKHS `H` with reproducing kernel `featureKernel ϕ`. -/
def featureRKHSEquiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H U U] {ϕ : U → (U →L[ℝ] W)} (hk : IsReproducingKernel H (featureKernel ϕ)) :
    featureClosure ϕ ≃ₗᵢ[ℝ] H :=
  RKHS.equiv <| by
    ext x y v
    rw [kernel_featureClosure, Matrix.of_apply, isReproducingKernel_iff_eq_kernel.mp hk x y]

@[simp, grind =]
theorem featureRKHSEquiv_apply_eval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H U U] {ϕ : U → (U →L[ℝ] W)}
    (hk : IsReproducingKernel H (featureKernel ϕ)) (w : featureClosure ϕ) (u : U) :
    featureRKHSEquiv hk w u = featureOp ϕ (w : W) u := by
  unfold featureRKHSEquiv
  rw [RKHS.coe_equiv, featureClosure_coe_apply]

theorem norm_featureRKHSEquiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H U U] {ϕ : U → (U →L[ℝ] W)}
    (hk : IsReproducingKernel H (featureKernel ϕ)) (w : featureClosure ϕ) :
    ‖featureRKHSEquiv hk w‖ = ‖(w : W)‖ :=
  (featureRKHSEquiv hk).norm_map w

theorem featureRKHSEquiv_kerFun {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H U U] {ϕ : U → (U →L[ℝ] W)}
    (hk : IsReproducingKernel H (featureKernel ϕ)) (u v : U) :
    featureRKHSEquiv hk ⟨ϕ u v, apply_mem_featureClosure ϕ u v⟩ = RKHS.kerFun H u v := by
  rw [← kerFun_featureClosure, featureRKHSEquiv, RKHS.equiv_kerFun]

/-- Every element `G` of a complete RKHS `H` with reproducing kernel `featureKernel ϕ` is uniquely
represented as `G u = (ϕ u)* w` for `w ∈ featureClosure ϕ`, with `‖G‖ = ‖w‖`. -/
theorem existsUnique_featureClosure_of_isReproducingKernel
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H U U]
    {ϕ : U → (U →L[ℝ] W)} (hk : IsReproducingKernel H (featureKernel ϕ)) (G : H) :
    ∃! w : featureClosure ϕ, (∀ u : U, G u = featureOp ϕ (w : W) u) ∧ ‖G‖ = ‖(w : W)‖ := by
  refine ⟨(featureRKHSEquiv hk).symm G, ⟨fun u ↦ ?_, ?_⟩, fun w ⟨hw, _⟩ ↦ ?_⟩
  · rw [← featureRKHSEquiv_apply_eval hk, (featureRKHSEquiv hk).apply_symm_apply]
  · exact ((featureRKHSEquiv hk).symm.norm_map G).symm
  · apply (featureRKHSEquiv hk).injective
    rw [(featureRKHSEquiv hk).apply_symm_apply]
    exact RKHS.ext fun u ↦ by rw [featureRKHSEquiv_apply_eval, hw u]

end FeatureMap

/-! ### Representer theorem: unsquared-norm counterexample and squared-norm optimality -/

section RepresenterTheorem

section CostFunctionals

variable {U H : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H U U]

/-- Literal regularized least-squares functional `L(G) + γ ‖G‖` with an unsquared RKHS norm. -/
def rkhsUnsquaredCost {n : ℕ} (u y : Fin n → U) (γ : ℝ) (G : H) : ℝ :=
  dataMisfit u y G + γ * ‖G‖

theorem rkhsUnsquaredCost_def {n : ℕ} (u y : Fin n → U) (γ : ℝ) (G : H) :
    rkhsUnsquaredCost u y γ G = dataMisfit u y G + γ * ‖G‖ := by
  rfl

/-- Standard squared-norm ridge regularized least-squares functional `L(G) + γ ‖G‖ ^ 2`. -/
def rkhsRidgeCost {n : ℕ} (u y : Fin n → U) (γ : ℝ) (G : H) : ℝ :=
  dataMisfit u y G + γ * ‖G‖ ^ 2

theorem rkhsRidgeCost_def {n : ℕ} (u y : Fin n → U) (γ : ℝ) (G : H) :
    rkhsRidgeCost u y γ G = dataMisfit u y G + γ * ‖G‖ ^ 2 := by
  rfl

end CostFunctionals

section NormalEquationAndOptimality

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- For any symmetric positive semidefinite operator kernel `k` and regularization parameter
`0 < γ`, the shifted Gram operator `gramOp k u + γ • 1` on `SignalTuple n U` is a bounded linear
equivalence. -/
def gramResolventEquiv {n : ℕ} {k : U → U → (U →L[ℝ] U)}
    (hk_sym : IsSymmetricKernel k) (hk_psd : IsPosSemidefKernel k)
    (u : Fin n → U) {γ : ℝ} (hγ : 0 < γ) :
    SignalTuple n U ≃L[ℝ] SignalTuple n U :=
  let hPos := isPositive_gramOp hk_sym hk_psd u
  ContinuousLinearEquiv.ofUnit <|
    (ContinuousLinearMap.isUnit_of_coercive
      (gramOp k u + γ • (1 : SignalTuple n U →L[ℝ] SignalTuple n U)) hγ fun c ↦ by
        have hKc : 0 ≤ ⟪gramOp k u c, c⟫_ℝ := by simpa using hPos.re_inner_nonneg_left c
        simp only [add_apply, smul_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
          inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, RCLike.re_to_real]
        linarith).unit

@[simp, grind =]
theorem gramResolventEquiv_apply {n : ℕ} {k : U → U → (U →L[ℝ] U)}
    (hk_sym : IsSymmetricKernel k) (hk_psd : IsPosSemidefKernel k)
    (u : Fin n → U) {γ : ℝ} (hγ : 0 < γ) (c : SignalTuple n U) :
    gramResolventEquiv hk_sym hk_psd u hγ c =
      (gramOp k u + γ • (1 : SignalTuple n U →L[ℝ] SignalTuple n U)) c := by
  rfl

theorem gramResolventEquiv_toCLM {n : ℕ} {k : U → U → (U →L[ℝ] U)}
    (hk_sym : IsSymmetricKernel k) (hk_psd : IsPosSemidefKernel k)
    (u : Fin n → U) {γ : ℝ} (hγ : 0 < γ) :
    (gramResolventEquiv hk_sym hk_psd u hγ : SignalTuple n U →L[ℝ] SignalTuple n U) =
      gramOp k u + γ • (1 : SignalTuple n U →L[ℝ] SignalTuple n U) := by
  rfl

/-- Unique solvability of the linear normal system `(K + γ I) c = y` in `SignalTuple n U` for any
symmetric positive semidefinite kernel `k` and `0 < γ`. -/
theorem existsUnique_representerCoeff {n : ℕ} {k : U → U → (U →L[ℝ] U)}
    (hk_sym : IsSymmetricKernel k) (hk_psd : IsPosSemidefKernel k)
    (u y : Fin n → U) {γ : ℝ} (hγ : 0 < γ) :
    ∃! c : SignalTuple n U,
      (gramOp k u + γ • (1 : SignalTuple n U →L[ℝ] SignalTuple n U)) c = WithLp.toLp 2 y :=
  (gramResolventEquiv hk_sym hk_psd u hγ).bijective.existsUnique (WithLp.toLp 2 y)

/-- Scoped typeclass wrapper recording positive semidefiniteness of `Matrix.of (RKHS.kernel H)`. -/
scoped instance instFactPosSemidefMatrixOfKernel
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H U U] :
    Fact (Matrix.of (RKHS.kernel H)).PosSemidef :=
  ⟨RKHS.posSemidef_kernel H⟩

/-- The unique coefficient tuple `c : SignalTuple n U` solving `(gramOp k u + γ • 1) c = y` for a
positive semidefinite operator kernel `k` and `0 < γ`. -/
def representerCoeff {n : ℕ} (k : U → U → (U →L[ℝ] U)) [Fact (Matrix.of k).PosSemidef]
    {γ : ℝ} (hγ : 0 < γ) (u y : Fin n → U) : SignalTuple n U :=
  (gramResolventEquiv
    (posSemidef_matrix_of_iff.mp (Fact.out : (Matrix.of k).PosSemidef)).1
    (posSemidef_matrix_of_iff.mp (Fact.out : (Matrix.of k).PosSemidef)).2 u hγ).symm
    (WithLp.toLp 2 y)

theorem representerCoeff_def {n : ℕ} (k : U → U → (U →L[ℝ] U)) [Fact (Matrix.of k).PosSemidef]
    {γ : ℝ} (hγ : 0 < γ) (u y : Fin n → U) :
    representerCoeff k hγ u y =
      (gramResolventEquiv
        (posSemidef_matrix_of_iff.mp (Fact.out : (Matrix.of k).PosSemidef)).1
        (posSemidef_matrix_of_iff.mp (Fact.out : (Matrix.of k).PosSemidef)).2 u hγ).symm
        (WithLp.toLp 2 y) := by
  rfl

/-- The tuple `representerCoeff k hγ u y` solves `(gramOp k u + γ • 1) c = y`. -/
theorem gramOp_add_smul_representerCoeff {n : ℕ} (k : U → U → (U →L[ℝ] U))
    [Fact (Matrix.of k).PosSemidef] {γ : ℝ} (hγ : 0 < γ) (u y : Fin n → U) :
    (gramOp k u + γ • (1 : SignalTuple n U →L[ℝ] SignalTuple n U))
        (representerCoeff k hγ u y) =
      WithLp.toLp 2 y := by
  rw [representerCoeff_def, ← gramResolventEquiv_apply
    (posSemidef_matrix_of_iff.mp (Fact.out : (Matrix.of k).PosSemidef)).1
    (posSemidef_matrix_of_iff.mp (Fact.out : (Matrix.of k).PosSemidef)).2 u hγ]
  exact ContinuousLinearEquiv.apply_symm_apply _ (WithLp.toLp 2 y)

/-- Coordinate normal equation `(∑ j, k (u i) (u j) (c j)) + γ • c i = y i` for
`representerCoeff k hγ u y`. -/
theorem representerCoeff_normal_eq_apply {n : ℕ} (k : U → U → (U →L[ℝ] U))
    [Fact (Matrix.of k).PosSemidef] {γ : ℝ} (hγ : 0 < γ) (u y : Fin n → U) (i : Fin n) :
    (∑ j : Fin n, k (u i) (u j) (representerCoeff k hγ u y j)) +
        γ • representerCoeff k hγ u y i =
      y i := by
  have h := congr_arg (fun z : SignalTuple n U ↦ z i) (gramOp_add_smul_representerCoeff k hγ u y)
  simpa [gramOp_apply] using h

/-- Uniqueness characterization of `representerCoeff k hγ u y` by `(gramOp k u + γ • 1) c = y`. -/
theorem eq_representerCoeff_iff {n : ℕ} (k : U → U → (U →L[ℝ] U))
    [Fact (Matrix.of k).PosSemidef] {γ : ℝ} (hγ : 0 < γ) (u y : Fin n → U)
    (c : SignalTuple n U) :
    c = representerCoeff k hγ u y ↔
      (gramOp k u + γ • (1 : SignalTuple n U →L[ℝ] SignalTuple n U)) c = WithLp.toLp 2 y := by
  let R := gramResolventEquiv
    (posSemidef_matrix_of_iff.mp (Fact.out : (Matrix.of k).PosSemidef)).1
    (posSemidef_matrix_of_iff.mp (Fact.out : (Matrix.of k).PosSemidef)).2 u hγ
  constructor
  · rintro rfl
    exact gramOp_add_smul_representerCoeff k hγ u y
  · intro hc
    apply R.injective
    rw [representerCoeff_def, R.apply_symm_apply]
    exact (gramResolventEquiv_apply _ _ u hγ c).trans hc

/-- The finite-dimensional kernel expansion `Ĝ = ∑ i, kerFun H (u i) (c i)` in `H` associated
with the normal-equation coefficients `c = representerCoeff (RKHS.kernel H) hγ u y`. -/
def representerOp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H U U] {n : ℕ} {γ : ℝ} (hγ : 0 < γ) (u y : Fin n → U) : H :=
  ∑ i : Fin n, RKHS.kerFun H (u i) (representerCoeff (RKHS.kernel H) hγ u y i)

theorem representerOp_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H U U] {n : ℕ} {γ : ℝ} (hγ : 0 < γ) (u y : Fin n → U) :
    representerOp H hγ u y =
      ∑ i : Fin n, RKHS.kerFun H (u i) (representerCoeff (RKHS.kernel H) hγ u y i) := by
  rfl

@[simp, grind =]
theorem representerOp_apply (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H U U] {n : ℕ} {γ : ℝ} (hγ : 0 < γ) (u y : Fin n → U) (v : U) :
    representerOp H hγ u y v =
      ∑ i : Fin n, RKHS.kernel H v (u i) (representerCoeff (RKHS.kernel H) hγ u y i) := by
  rw [← RKHS.eval_apply (H := H) v, representerOp_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RKHS.eval_apply, RKHS.kerFun_apply]

/-- Residual identity at the sample inputs: `Ĝ (u i) - y i = -(γ • c i)`. -/
theorem representerOp_apply_sub_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H U U] {n : ℕ} {γ : ℝ} (hγ : 0 < γ) (u y : Fin n → U) (i : Fin n) :
    representerOp H hγ u y (u i) - y i =
      -(γ • representerCoeff (RKHS.kernel H) hγ u y i) := by
  have hnorm := representerCoeff_normal_eq_apply (RKHS.kernel H) hγ u y i
  rw [representerOp_apply, ← hnorm]
  abel

/-- Exact quadratic excess identity for `rkhsRidgeCost`: for every `G : H`,
`rkhsRidgeCost u y γ G - rkhsRidgeCost u y γ Ĝ = dataMisfit u 0 ⇑(G - Ĝ) + γ * ‖G - Ĝ‖ ^ 2`. -/
theorem rkhsRidgeCost_sub_representerOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H U U] {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (u y : Fin n → U) (G : H) :
    rkhsRidgeCost u y γ G - rkhsRidgeCost u y γ (representerOp H hγ u y) =
      dataMisfit u 0 ⇑(G - representerOp H hγ u y) + γ * ‖G - representerOp H hγ u y‖ ^ 2 := by
  set G₀ := representerOp H hγ u y
  set D : H := G - G₀
  set c := representerCoeff (RKHS.kernel H) hγ u y
  have hdata : dataMisfit u y G =
      dataMisfit u y G₀ + 2 * (∑ i : Fin n, ⟪G₀ (u i) - y i, D (u i)⟫_ℝ) +
        dataMisfit u 0 D := by
    rw [dataMisfit_apply, dataMisfit_apply, dataMisfit_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsplit : G (u i) - y i = (G₀ (u i) - y i) + D (u i) := by
      simp [D]
    rw [hsplit, norm_add_sq_real, Pi.zero_apply, sub_zero]
  have hcross : (∑ i : Fin n, ⟪G₀ (u i) - y i, D (u i)⟫_ℝ) = -γ * ⟪G₀, D⟫_ℝ := by
    have hterm : ∀ i : Fin n,
        ⟪G₀ (u i) - y i, D (u i)⟫_ℝ = -γ * ⟪RKHS.kerFun H (u i) (c i), D⟫_ℝ := fun i ↦ by
      rw [representerOp_apply_sub_eq hγ u y i, inner_neg_left, real_inner_smul_left,
        RKHS.kerFun_inner]
      ring
    simp_rw [hterm, ← Finset.mul_sum, ← sum_inner]
    rfl
  have hnorm : ‖G‖ ^ 2 = ‖G₀‖ ^ 2 + 2 * ⟪G₀, D⟫_ℝ + ‖D‖ ^ 2 := by
    have hG : G = G₀ + D := (add_sub_cancel G₀ G).symm
    rw [hG, norm_add_sq_real]
  rw [rkhsRidgeCost_def, rkhsRidgeCost_def, hdata, hcross, hnorm]
  ring

/-- Global non-strict optimality of `representerOp H hγ u y` for `rkhsRidgeCost u y γ`. -/
theorem rkhsRidgeCost_representerOp_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H U U] {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (u y : Fin n → U) (G : H) :
    rkhsRidgeCost u y γ (representerOp H hγ u y) ≤ rkhsRidgeCost u y γ G := by
  have hid := rkhsRidgeCost_sub_representerOp hγ u y G
  have hmis : 0 ≤ dataMisfit u 0 ⇑(G - representerOp H hγ u y) := dataMisfit_nonneg u 0 _
  have hreg : 0 ≤ γ * ‖G - representerOp H hγ u y‖ ^ 2 :=
    mul_nonneg hγ.le (sq_nonneg _)
  linarith

/-- Strict global optimality: every `G ≠ representerOp H hγ u y` has strictly larger squared-norm
ridge cost than `representerOp H hγ u y`. -/
theorem rkhsRidgeCost_lt_of_ne_representerOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H U U] {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (u y : Fin n → U) {G : H} (hG : G ≠ representerOp H hγ u y) :
    rkhsRidgeCost u y γ (representerOp H hγ u y) < rkhsRidgeCost u y γ G := by
  have hid := rkhsRidgeCost_sub_representerOp hγ u y G
  have hmis : 0 ≤ dataMisfit u 0 ⇑(G - representerOp H hγ u y) := dataMisfit_nonneg u 0 _
  have hpos : 0 < ‖G - representerOp H hγ u y‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hG))
  nlinarith

/-- `representerOp H hγ u y` achieves the global minimum (`IsLeast`) of `rkhsRidgeCost u y γ`. -/
theorem isLeast_rkhsRidgeCost (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H U U] {n : ℕ} {γ : ℝ} (hγ : 0 < γ) (u y : Fin n → U) :
    IsLeast (Set.range (rkhsRidgeCost (H := H) u y γ))
      (rkhsRidgeCost u y γ (representerOp H hγ u y)) :=
  ⟨⟨representerOp H hγ u y, rfl⟩, by
    rintro _ ⟨G, rfl⟩
    exact rkhsRidgeCost_representerOp_le hγ u y G⟩

/-- Unique global minimizer characterization for the squared-norm ridge objective on `H`:
`IsMinOn (rkhsRidgeCost u y γ) Set.univ G` holds if and only if `G = representerOp H hγ u y`. -/
theorem isMinOn_rkhsRidgeCost_iff_eq_representerOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H U U] {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (u y : Fin n → U) {G : H} :
    IsMinOn (rkhsRidgeCost u y γ) Set.univ G ↔ G = representerOp H hγ u y := by
  constructor
  · intro hmin
    by_contra hne
    exact (rkhsRidgeCost_lt_of_ne_representerOp hγ u y hne).not_ge (hmin (Set.mem_univ _))
  · rintro rfl G' _
    exact rkhsRidgeCost_representerOp_le hγ u y G'

theorem existsUnique_isMinOn_rkhsRidgeCost (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H U U] {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (u y : Fin n → U) :
    ∃! G : H, IsMinOn (rkhsRidgeCost u y γ) Set.univ G :=
  ⟨representerOp H hγ u y, (isMinOn_rkhsRidgeCost_iff_eq_representerOp hγ u y).mpr rfl,
    fun _ hG ↦ (isMinOn_rkhsRidgeCost_iff_eq_representerOp hγ u y).mp hG⟩

end NormalEquationAndOptimality

/-! ### Counterexample to the literal unsquared-norm formula -/

section UnsquaredCounterexample

/-- On `U = EuclideanSpace ℝ (Fin 1)` with identity feature map `ϕ _ = id`, one sample
`u 0 = y 0 = e₀`, and `γ = 2 > 0`, the zero operator has literal unsquared cost `1`, strictly
less than the unsquared cost `10 / 9` of `representerOp`. -/
theorem rkhsUnsquaredCost_zero_lt_representer :
    let ϕ : EuclideanSpace ℝ (Fin 1) →
        (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
      fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    let u : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
    let y : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
    rkhsUnsquaredCost u y 2 (0 : featureClosure ϕ) <
      rkhsUnsquaredCost u y 2
        (representerOp (featureClosure ϕ) (by norm_num : (0 : ℝ) < 2) u y) := by
  intro ϕ u y
  set e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hγ : (0 : ℝ) < 2 := by norm_num
  have hker : ∀ a b : EuclideanSpace ℝ (Fin 1),
      RKHS.kernel (featureClosure ϕ) a b =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    intro a b
    rw [kernel_featureClosure, Matrix.of_apply, featureKernel_def]
    simp [ϕ, ContinuousLinearMap.adjoint_id]
  have hc_eq : representerCoeff (RKHS.kernel (featureClosure ϕ)) hγ u y =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 3 : ℝ) • e₀) := by
    symm
    refine (eq_representerCoeff_iff (RKHS.kernel (featureClosure ϕ)) hγ u y _).mpr ?_
    have hgram : gramOp (RKHS.kernel (featureClosure ϕ)) u = gramOp (featureKernel ϕ) u := by
      simp only [gramOp_def, kernel_featureClosure]
      rfl
    change (gramOp (RKHS.kernel (featureClosure ϕ)) u +
        (2 : ℝ) • (1 : SignalTuple 1 (EuclideanSpace ℝ (Fin 1)) →L[ℝ]
          SignalTuple 1 (EuclideanSpace ℝ (Fin 1)))) _ = _
    rw [hgram]
    refine PiLp.ext fun i ↦ ?_
    fin_cases i
    rw [add_apply, smul_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
      PiLp.add_apply, PiLp.smul_apply, gramOp_apply, Fin.sum_univ_one]
    simp only [featureKernel_apply, ϕ, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_apply]
    change (1 / 3 : ℝ) • e₀ + (2 : ℝ) • ((1 / 3 : ℝ) • e₀) = e₀
    rw [smul_smul, ← add_smul]
    norm_num
  let Ghat := representerOp (featureClosure ϕ) hγ u y
  have hG_coe : (Ghat : EuclideanSpace ℝ (Fin 1)) = (1 / 3 : ℝ) • e₀ := by
    change ((representerOp (featureClosure ϕ) hγ u y : featureClosure ϕ) :
      EuclideanSpace ℝ (Fin 1)) = (1 / 3 : ℝ) • e₀
    rw [representerOp_def, Fin.sum_univ_one, kerFun_featureClosure, hc_eq]
    simp [ϕ, e₀]
  have hG_norm : ‖Ghat‖ = 1 / 3 := by
    change ‖(Ghat : EuclideanSpace ℝ (Fin 1))‖ = 1 / 3
    rw [hG_coe, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
    norm_num
  have hG_eval : Ghat (u 0) = (1 / 3 : ℝ) • e₀ := by
    change representerOp (featureClosure ϕ) hγ u y (u 0) = (1 / 3 : ℝ) • e₀
    rw [representerOp_apply, Fin.sum_univ_one, hker, hc_eq]
    rfl
  have hcost0 : rkhsUnsquaredCost u y 2 (0 : featureClosure ϕ) = 1 := by
    rw [rkhsUnsquaredCost_def, dataMisfit_apply, Fin.sum_univ_one]
    simp [y, e₀, he₀_norm]
  have hcostG : rkhsUnsquaredCost u y 2 Ghat = 10 / 9 := by
    rw [rkhsUnsquaredCost_def, dataMisfit_apply, Fin.sum_univ_one, hG_eval, hG_norm]
    have hsub : (1 / 3 : ℝ) • e₀ - y 0 = (-2 / 3 : ℝ) • e₀ := by
      have hy0 : y 0 = (1 : ℝ) • e₀ := by simp [y, e₀]
      rw [hy0, ← sub_smul]
      norm_num
    rw [hsub, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
    norm_num
  rw [hcost0, hcostG]
  norm_num

/-- Consequently, `representerOp` is not a global minimizer of the literal unsquared objective
`rkhsUnsquaredCost` for all `γ > 0`. -/
theorem not_isMinOn_rkhsUnsquaredCost_representer :
    let ϕ : EuclideanSpace ℝ (Fin 1) →
        (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
      fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    let u : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
    let y : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
    ¬ IsMinOn (rkhsUnsquaredCost u y 2) Set.univ
        (representerOp (featureClosure ϕ) (by norm_num : (0 : ℝ) < 2) u y) := by
  intro ϕ u y hmin
  exact rkhsUnsquaredCost_zero_lt_representer.not_ge (hmin (Set.mem_univ (0 : featureClosure ϕ)))

end UnsquaredCounterexample

/-! ### Feature-space regularized least squares and representer weight -/

section FeatureSpaceRepresenter

variable {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Literal unsquared-norm feature-space objective
`L(w) + γ ‖w‖ = (∑ i, ‖(ϕ (u i))* w - y i‖ ^ 2) + γ ‖w‖`. -/
def featureUnsquaredCost {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u y : Fin n → U) (γ : ℝ) (w : W) : ℝ :=
  (∑ i : Fin n, ‖(ϕ (u i)).adjoint w - y i‖ ^ 2) + γ * ‖w‖

theorem featureUnsquaredCost_def {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u y : Fin n → U) (γ : ℝ)
    (w : W) :
    featureUnsquaredCost ϕ u y γ w =
      (∑ i : Fin n, ‖(ϕ (u i)).adjoint w - y i‖ ^ 2) + γ * ‖w‖ := by
  rfl

/-- Squared-norm feature-space ridge objective
`(∑ i, ‖(ϕ (u i))* w - y i‖ ^ 2) + γ ‖w‖ ^ 2`. -/
def featureRidgeCost {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u y : Fin n → U) (γ : ℝ) (w : W) : ℝ :=
  (∑ i : Fin n, ‖(ϕ (u i)).adjoint w - y i‖ ^ 2) + γ * ‖w‖ ^ 2

theorem featureRidgeCost_def {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u y : Fin n → U) (γ : ℝ) (w : W) :
    featureRidgeCost ϕ u y γ w =
      (∑ i : Fin n, ‖(ϕ (u i)).adjoint w - y i‖ ^ 2) + γ * ‖w‖ ^ 2 := by
  rfl

theorem featureRidgeCost_coe_eq_rkhsRidgeCost {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u y : Fin n → U)
    (γ : ℝ) (w : featureClosure ϕ) :
    featureRidgeCost ϕ u y γ (w : W) = rkhsRidgeCost u y γ w := by
  rw [featureRidgeCost_def, rkhsRidgeCost_def, dataMisfit_apply]
  simp_rw [featureClosure_coe_apply, featureOp_def]
  rfl

/-- The feature-space representer weight `ŵ = ∑ i, ϕ (u i) (c i) ∈ W`, where `c` is the unique
solution of `(K + γ I) c = y` for `K = gramOp (featureKernel ϕ) u`. -/
def representerWeight {n : ℕ} (ϕ : U → (U →L[ℝ] W)) {γ : ℝ} (hγ : 0 < γ)
    (u y : Fin n → U) : W :=
  ∑ i : Fin n, ϕ (u i) (representerCoeff (featureKernel ϕ) hγ u y i)

theorem representerWeight_def {n : ℕ} (ϕ : U → (U →L[ℝ] W)) {γ : ℝ} (hγ : 0 < γ)
    (u y : Fin n → U) :
    representerWeight ϕ hγ u y =
      ∑ i : Fin n, ϕ (u i) (representerCoeff (featureKernel ϕ) hγ u y i) := by
  rfl

theorem representerWeight_mem_featureClosure {n : ℕ} (ϕ : U → (U →L[ℝ] W)) {γ : ℝ} (hγ : 0 < γ)
    (u y : Fin n → U) :
    representerWeight ϕ hγ u y ∈ featureClosure ϕ :=
  Submodule.sum_mem _ fun i _ ↦ apply_mem_featureClosure ϕ (u i) _

/-- Under the canonical `RKHS` structure on `featureClosure ϕ`, `representerOp` coincides with the
subtype element `⟨representerWeight ϕ hγ u y, ...⟩`. -/
theorem representerOp_featureClosure_eq {n : ℕ} (ϕ : U → (U →L[ℝ] W)) {γ : ℝ} (hγ : 0 < γ)
    (u y : Fin n → U) :
    representerOp (featureClosure ϕ) hγ u y =
      ⟨representerWeight ϕ hγ u y, representerWeight_mem_featureClosure ϕ hγ u y⟩ := by
  apply Subtype.ext
  have hc : representerCoeff (RKHS.kernel (featureClosure ϕ)) hγ u y =
      representerCoeff (featureKernel ϕ) hγ u y := by
    symm
    refine (eq_representerCoeff_iff (RKHS.kernel (featureClosure ϕ)) hγ u y _).mpr ?_
    have hgram : gramOp (RKHS.kernel (featureClosure ϕ)) u = gramOp (featureKernel ϕ) u := by
      simp only [gramOp_def, kernel_featureClosure]
      rfl
    have h1 := gramOp_add_smul_representerCoeff (featureKernel ϕ) hγ u y
    rwa [← hgram] at h1
  change (featureClosure ϕ).subtype (representerOp (featureClosure ϕ) hγ u y) =
    representerWeight ϕ hγ u y
  rw [representerOp_def, map_sum, representerWeight_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [kerFun_featureClosure, hc]
  rfl

/-- Strict optimality of `representerWeight ϕ hγ u y` among all `w ∈ featureClosure ϕ` for
`featureRidgeCost ϕ u y γ`. -/
theorem featureRidgeCost_lt_of_mem_featureClosure_of_ne {n : ℕ} (ϕ : U → (U →L[ℝ] W))
    {γ : ℝ} (hγ : 0 < γ) (u y : Fin n → U) {w : W} (hw : w ∈ featureClosure ϕ)
    (hne : w ≠ representerWeight ϕ hγ u y) :
    featureRidgeCost ϕ u y γ (representerWeight ϕ hγ u y) < featureRidgeCost ϕ u y γ w := by
  let wSub : featureClosure ϕ := ⟨w, hw⟩
  have hsub_ne : wSub ≠ representerOp (featureClosure ϕ) hγ u y := by
    rw [representerOp_featureClosure_eq]
    intro heq
    exact hne (congr_arg Subtype.val heq)
  have hlt := rkhsRidgeCost_lt_of_ne_representerOp hγ u y hsub_ne
  rwa [representerOp_featureClosure_eq, ← featureRidgeCost_coe_eq_rkhsRidgeCost,
    ← featureRidgeCost_coe_eq_rkhsRidgeCost] at hlt

/-- Unique global minimizer characterization of `featureRidgeCost ϕ u y γ` over `featureClosure ϕ`
as a subset of `W`. -/
theorem mem_and_isMinOn_featureRidgeCost_iff_eq_representerWeight {n : ℕ} (ϕ : U → (U →L[ℝ] W))
    {γ : ℝ} (hγ : 0 < γ) (u y : Fin n → U) {w : W} :
    (w ∈ featureClosure ϕ ∧ IsMinOn (featureRidgeCost ϕ u y γ) (featureClosure ϕ : Set W) w) ↔
      w = representerWeight ϕ hγ u y := by
  constructor
  · rintro ⟨hw, hmin⟩
    by_contra hne
    exact (featureRidgeCost_lt_of_mem_featureClosure_of_ne ϕ hγ u y hw hne).not_ge
      (hmin (representerWeight_mem_featureClosure ϕ hγ u y))
  · rintro rfl
    refine ⟨representerWeight_mem_featureClosure ϕ hγ u y, fun z hz ↦ ?_⟩
    change featureRidgeCost ϕ u y γ (representerWeight ϕ hγ u y) ≤ featureRidgeCost ϕ u y γ z
    by_cases hzeq : z = representerWeight ϕ hγ u y
    · rw [hzeq]
    · exact (featureRidgeCost_lt_of_mem_featureClosure_of_ne ϕ hγ u y hz hzeq).le

/-- Subtype formulation of unique global optimality of `representerWeight` on `featureClosure ϕ`. -/
theorem isMinOn_featureRidgeCost_iff_eq_representerWeight {n : ℕ} (ϕ : U → (U →L[ℝ] W))
    {γ : ℝ} (hγ : 0 < γ) (u y : Fin n → U) {w : featureClosure ϕ} :
    IsMinOn (fun z : featureClosure ϕ ↦ featureRidgeCost ϕ u y γ (z : W)) Set.univ w ↔
      w = ⟨representerWeight ϕ hγ u y, representerWeight_mem_featureClosure ϕ hγ u y⟩ := by
  simp_rw [featureRidgeCost_coe_eq_rkhsRidgeCost]
  rw [isMinOn_rkhsRidgeCost_iff_eq_representerOp hγ u y, representerOp_featureClosure_eq]

end FeatureSpaceRepresenter

end RepresenterTheorem

end Papers.arxiv_2404_08297
