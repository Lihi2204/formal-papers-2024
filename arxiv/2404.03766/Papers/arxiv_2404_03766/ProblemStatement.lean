module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ala' Alalabi and Kirsten Morris, "Finite-time Linear-Quadratic optimal control of partial
differential-algebraic equations", arXiv:2404.03766 (v1), https://arxiv.org/abs/2404.03766.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.Semigroups.CommutingPerturbation
public import PaperLib.Analysis.Semigroups.Duhamel
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.Positive
public import TauCeti.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Problem Statement and Weierstrass Decomposition for Radial Degree-0 PDAEs

This module formalizes Section 2 ("Problem statement") of Ala' Alalabi and Kirsten Morris,
*Finite-time Linear-Quadratic optimal control of partial differential-algebraic equations*
(`arXiv:2404.03766v1`).

We work on real Hilbert spaces `X`, `Z`, and `U` with a bounded operator `E : X →L[ℝ] Z`, a closed
densely defined linear operator `A : X →ₗ.[ℝ] Z`, and a bounded input operator `B : U →L[ℝ] Z`.
A radial degree-0 PDAE (`IsRadialDegreeZeroPDAE`) is equipped with continuous idempotent projections
`PX1 : X →L[ℝ] X` and `PZ1 : Z →L[ℝ] Z` whose complementary projections `PX0 = I - PX1` and
`PZ0 = I - PZ1` decompose `X = X₁ ⊕ X₀` and `Z = Z₁ ⊕ Z₀`, intertwine `E` and `A` (Assumption 1),
and satisfy the Weierstrass invertibility and semigroup-generation conditions (Assumption 2):
`E|_{X₀} = 0`, `E₁ : X₁ ≃L[ℝ] Z₁`, `A₀ : D(A₀) → Z₀` has a bounded inverse `A₀⁻¹ : Z₀ →L[ℝ] X₀`,
and `E₁⁻¹ A₁` generates a strongly continuous semigroup `T` on `X₁`.

We also define the quadratic cost functional `J(x_i, u; t_0, t_f)` with self-adjoint nonnegative
state weights `G, Q : X →L[ℝ] X` satisfying the block-diagonal decoupling conditions on
`X₁ ⊕ X₀`, and a self-adjoint uniformly coercive control weight `R : U →L[ℝ] U`, together with the
reduced control weight `R̃ = R + B̃₀† Q₀ B̃₀`, admissible controls `𝒰_a`, and admissible variations
`𝒱_a`.

## Main declarations

* `RadialPDAE`: canonical structure for a radial degree-0 linear PDAE `(E, A, B)` on real Hilbert
  spaces `X`, `Z`, `U` with projections `PX1`, `PZ1`, invertible restrictions `E1`, `A0Inv`, and
  generated `C₀`-semigroup `T` on `X₁`.
* `RadialPDAE.PX0`, `RadialPDAE.PZ0`, `RadialPDAE.X1`, `RadialPDAE.X0`, `RadialPDAE.Z1`,
  `RadialPDAE.Z0`: complementary projections and closed range subspaces.
* `RadialPDAE.projX1`, `RadialPDAE.projX0`, `RadialPDAE.projZ1`, `RadialPDAE.projZ0`: projections
  into the closed subspaces `X₁`, `X₀`, `Z₁`, `Z₀`.
* `RadialPDAE.B0`, `RadialPDAE.B1`, `RadialPDAE.B1Tilde`, `RadialPDAE.B0Tilde`: projected and
  Weierstrass-transformed control operators `B₀`, `B₁`, `B̃₁ = E₁⁻¹ B₁`, `B̃₀ = A₀⁻¹ B₀`.
* `RadialPDAE.TAdj`: the Hilbert-space adjoint `C₀`-semigroup `T†` on `X₁`.
* `RadialPDAE.state1`, `RadialPDAE.state0`, `RadialPDAE.state`: mild dynamical trajectory `x₁`,
  consistent algebraic trajectory `x₀ = -B̃₀ u`, and combined PDAE state `x = x₁ + x₀` on
  `[t₀, t_f]`.
* `RadialPDAE.IsAdmissibleControl`, `RadialPDAE.IsAdmissibleVariation`: continuity on `[t₀, t_f]`
  and initial-value consistency `(x_i)₀ = -B̃₀ u(t₀)` (respectively `0 = -B̃₀ h(t₀)`).
* `RadialPDAE.QuadraticWeights`: self-adjoint nonnegative `G, Q` satisfying the projection
  decoupling hypotheses and self-adjoint coercive `R`, with restrictions `G1`, `Q1`, `Q0`,
  reduced control weight `RTilde`, and continuous inverse equivalences `REquiv`, `RTildeEquiv`.
* `RadialPDAE.cost`: the finite-horizon quadratic cost functional `J(x_i, u; t₀, t_f)`.

## Source correspondence

Corresponds to `ex_article.tex` (`arXiv:2404.03766v1`):
* `\label{section1}` (Section 2, Problem statement): `RadialPDAE`, `RadialPDAE.B0`,
  `RadialPDAE.B1`, `RadialPDAE.B1Tilde`, `RadialPDAE.B0Tilde`, `RadialPDAE.state1`,
  `RadialPDAE.state0`, `RadialPDAE.state`, `RadialPDAE.IsAdmissibleControl`,
  `RadialPDAE.QuadraticWeights`, `RadialPDAE.cost`.
* `\label{admissible-variation}` (Section 3): `RadialPDAE.IsAdmissibleVariation`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped Topology NNReal RealInnerProductSpace

namespace Papers.arxiv_2404_03766

/-! ### 1. Radial Degree-0 PDAE Structure and Weierstrass Decomposition -/

/-- A **radial degree-0 linear partial differential-algebraic equation (PDAE)** on real Hilbert
spaces `X`, `Z`, and `U`,
$$\frac{d}{dt} E x(t) = A x(t) + B u(t), \qquad E x(0) = E x_i,$$
equipped with continuous idempotent projections `PX1 : X →L[ℝ] X` and `PZ1 : Z →L[ℝ] Z`
satisfying Assumptions 1 and 2 of Alalabi–Morris (Section 2):
- `PX1` and `PZ1` are idempotent, yielding direct-sum decompositions `X = X₁ ⊕ X₀` and
  `Z = Z₁ ⊕ Z₀`, where `X₁ = range PX1`, `X₀ = range (I - PX1)`, `Z₁ = range PZ1`,
  `Z₀ = range (I - PZ1)`.
- Assumption 1 (intertwining): `PZ1 ∘ E = E ∘ PX1`, `PX1` preserves `D(A)`, and
  `PZ1 (A x) = A (PX1 x)` for all `x ∈ D(A)`.
- Assumption 2 (Weierstrass form and semigroup generation): `E` vanishes on `X₀`, the restriction
  `E₁ : X₁ ≃L[ℝ] Z₁` has a bounded inverse, `A₀ : D(A) ∩ X₀ → Z₀` has a bounded inverse
  `A₀⁻¹ : Z₀ →L[ℝ] X₀`, and `E₁⁻¹ A₁` is the infinitesimal generator of a strongly continuous
  semigroup `T` on `X₁`. -/
structure RadialPDAE (X Z U : Type*)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] where
  /-- Bounded descriptor operator `E ∈ ℒ(X, Z)`. -/
  E : X →L[ℝ] Z
  /-- Unbounded linear operator `A : D(A) ⊂ X → Z`. -/
  A : X →ₗ.[ℝ] Z
  /-- `A` is closed. -/
  isClosed_A : A.IsClosed
  /-- `A` is densely defined. -/
  dense_domain_A : Dense (A.domain : Set X)
  /-- Bounded input operator `B ∈ ℒ(U, Z)`. -/
  B : U →L[ℝ] Z
  /-- State projection `P^{X₁} ∈ ℒ(X)` onto the dynamical subspace `X₁`. -/
  PX1 : X →L[ℝ] X
  /-- Output/codomain projection `P^{Z₁} ∈ ℒ(Z)` onto `Z₁`. -/
  PZ1 : Z →L[ℝ] Z
  /-- `P^{X₁}` is idempotent: `P^{X₁} ∘ P^{X₁} = P^{X₁}`. -/
  PX1_idem : PX1.comp PX1 = PX1
  /-- `P^{Z₁}` is idempotent: `P^{Z₁} ∘ P^{Z₁} = P^{Z₁}`. -/
  PZ1_idem : PZ1.comp PZ1 = PZ1
  /-- Assumption 1(a): `P^{Z₁} E x = E P^{X₁} x` for all `x ∈ X`. -/
  intertwine_E : PZ1.comp E = E.comp PX1
  /-- Assumption 1(b), domain invariance: `P^{X₁} x ∈ D(A)` for all `x ∈ D(A)`. -/
  PX1_mem_domain : ∀ x : A.domain, PX1 (x : X) ∈ A.domain
  /-- Assumption 1(b), intertwining: `P^{Z₁} (A x) = A (P^{X₁} x)` for all `x ∈ D(A)`. -/
  intertwine_A : ∀ x : A.domain, PZ1 (A x) = A ⟨PX1 (x : X), PX1_mem_domain x⟩
  /-- Assumption 2: `E` vanishes on `X₀ = ker P^{X₁} = range (I - P^{X₁})`. -/
  E_comp_PX0 : E.comp (ContinuousLinearMap.id ℝ X - PX1) = 0
  /-- Bounded inverse `E₁⁻¹` of `E₁ = E|_{X₁}`, given on `Z` with range in `X₁`. -/
  E1Inv : Z →L[ℝ] X
  /-- `E1Inv` takes values in `range PX1`. -/
  PX1_comp_E1Inv : PX1.comp E1Inv = E1Inv
  /-- `E1Inv` vanishes on `Z₀ = ker PZ1`. -/
  E1Inv_comp_PZ1 : E1Inv.comp PZ1 = E1Inv
  /-- Left inverse identity `E₁⁻¹ E x = P^{X₁} x`. -/
  E1Inv_comp_E : E1Inv.comp E = PX1
  /-- Right inverse identity `E E₁⁻¹ z = P^{Z₁} z`. -/
  E_comp_E1Inv : E.comp E1Inv = PZ1
  /-- Bounded inverse `A₀⁻¹` of `A₀ = A|_{D(A) ∩ X₀}`, given on `Z` with range in `X₀`. -/
  A0Inv : Z →L[ℝ] X
  /-- `A0Inv` takes values in `X₀ = ker PX1`. -/
  PX1_comp_A0Inv : PX1.comp A0Inv = 0
  /-- `A0Inv` vanishes on `Z₁ = range PZ1`. -/
  A0Inv_comp_PZ1 : A0Inv.comp PZ1 = 0
  /-- `A0Inv z ∈ D(A)` for every `z ∈ Z`. -/
  A0Inv_mem_domain : ∀ z : Z, A0Inv z ∈ A.domain
  /-- Right inverse identity `A (A₀⁻¹ z) = (I - P^{Z₁}) z`. -/
  A_A0Inv : ∀ z : Z, A ⟨A0Inv z, A0Inv_mem_domain z⟩ = z - PZ1 z
  /-- Left inverse identity `A₀⁻¹ (A x) = (I - P^{X₁}) x` for every `x ∈ D(A)`. -/
  A0Inv_A : ∀ x : A.domain, A0Inv (A x) = (x : X) - PX1 (x : X)
  /-- The `C₀`-semigroup `T(t)` generated by `E₁⁻¹ A₁` on the closed subspace `range PX1`. -/
  T : StronglyContinuousSemigroup (LinearMap.range PX1.toLinearMap)
  /-- Domain identification: `x₁ ∈ D(T.generator)` iff `(x₁ : X) ∈ D(A)`. -/
  mem_T_domain_iff : ∀ x₁ : LinearMap.range PX1.toLinearMap,
    x₁ ∈ T.domain ↔ (x₁ : X) ∈ A.domain
  /-- Generator identification: `T.generator x₁ = E₁⁻¹ A x₁` for every `x₁ ∈ D(T.generator)`. -/
  T_generator_apply : ∀ (x₁ : LinearMap.range PX1.toLinearMap) (hx₁ : x₁ ∈ T.domain),
    ((T.generator ⟨x₁, T.generator_domain.symm ▸ hx₁⟩ :
        LinearMap.range PX1.toLinearMap) : X) =
      E1Inv (A ⟨(x₁ : X), (mem_T_domain_iff x₁).mp hx₁⟩)

namespace RadialPDAE

section Basic

variable {X Z U : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Complementary state projection `P^{X₀} = I^X - P^{X₁}`. -/
def PX0 (sys : RadialPDAE X Z U) : X →L[ℝ] X :=
  ContinuousLinearMap.id ℝ X - sys.PX1

/-- Complementary codomain projection `P^{Z₀} = I^Z - P^{Z₁}`. -/
def PZ0 (sys : RadialPDAE X Z U) : Z →L[ℝ] Z :=
  ContinuousLinearMap.id ℝ Z - sys.PZ1

/-- The dynamical state subspace `X₁ = range P^{X₁}`. -/
abbrev X1 (sys : RadialPDAE X Z U) : Submodule ℝ X :=
  LinearMap.range sys.PX1.toLinearMap

/-- The algebraic state subspace `X₀ = range P^{X₀}`. -/
abbrev X0 (sys : RadialPDAE X Z U) : Submodule ℝ X :=
  LinearMap.range sys.PX0.toLinearMap

/-- The dynamical codomain subspace `Z₁ = range P^{Z₁}`. -/
abbrev Z1 (sys : RadialPDAE X Z U) : Submodule ℝ Z :=
  LinearMap.range sys.PZ1.toLinearMap

/-- The algebraic codomain subspace `Z₀ = range P^{Z₀}`. -/
abbrev Z0 (sys : RadialPDAE X Z U) : Submodule ℝ Z :=
  LinearMap.range sys.PZ0.toLinearMap

theorem PX0_def (sys : RadialPDAE X Z U) :
    sys.PX0 = ContinuousLinearMap.id ℝ X - sys.PX1 := by rfl

theorem PZ0_def (sys : RadialPDAE X Z U) :
    sys.PZ0 = ContinuousLinearMap.id ℝ Z - sys.PZ1 := by rfl

@[simp, grind =]
theorem PX0_apply (sys : RadialPDAE X Z U) (x : X) : sys.PX0 x = x - sys.PX1 x := by rfl

@[simp, grind =]
theorem PZ0_apply (sys : RadialPDAE X Z U) (z : Z) : sys.PZ0 z = z - sys.PZ1 z := by rfl

@[simp]
theorem PX1_apply_PX1 (sys : RadialPDAE X Z U) (x : X) :
    sys.PX1 (sys.PX1 x) = sys.PX1 x :=
  DFunLike.congr_fun sys.PX1_idem x

@[simp]
theorem PZ1_apply_PZ1 (sys : RadialPDAE X Z U) (z : Z) :
    sys.PZ1 (sys.PZ1 z) = sys.PZ1 z :=
  DFunLike.congr_fun sys.PZ1_idem z

@[simp]
theorem PX0_idem (sys : RadialPDAE X Z U) : sys.PX0.comp sys.PX0 = sys.PX0 := by
  ext x; simp [PX0_apply, sys.PX1_apply_PX1]

@[simp]
theorem PZ0_idem (sys : RadialPDAE X Z U) : sys.PZ0.comp sys.PZ0 = sys.PZ0 := by
  ext z; simp [PZ0_apply, sys.PZ1_apply_PZ1]

theorem PX0_apply_PX0 (sys : RadialPDAE X Z U) (x : X) :
    sys.PX0 (sys.PX0 x) = sys.PX0 x :=
  DFunLike.congr_fun sys.PX0_idem x

theorem PZ0_apply_PZ0 (sys : RadialPDAE X Z U) (z : Z) :
    sys.PZ0 (sys.PZ0 z) = sys.PZ0 z :=
  DFunLike.congr_fun sys.PZ0_idem z

@[simp]
theorem PX1_comp_PX0 (sys : RadialPDAE X Z U) : sys.PX1.comp sys.PX0 = 0 := by
  ext x; simp [PX0_apply, sys.PX1_apply_PX1]

@[simp]
theorem PX0_comp_PX1 (sys : RadialPDAE X Z U) : sys.PX0.comp sys.PX1 = 0 := by
  ext x; simp [PX0_apply, sys.PX1_apply_PX1]

@[simp]
theorem PZ1_comp_PZ0 (sys : RadialPDAE X Z U) : sys.PZ1.comp sys.PZ0 = 0 := by
  ext z; simp [PZ0_apply, sys.PZ1_apply_PZ1]

@[simp]
theorem PZ0_comp_PZ1 (sys : RadialPDAE X Z U) : sys.PZ0.comp sys.PZ1 = 0 := by
  ext z; simp [PZ0_apply, sys.PZ1_apply_PZ1]

@[simp]
theorem PX1_add_PX0 (sys : RadialPDAE X Z U) :
    sys.PX1 + sys.PX0 = ContinuousLinearMap.id ℝ X := by
  ext x; simp [PX0_apply]

@[simp]
theorem PZ1_add_PZ0 (sys : RadialPDAE X Z U) :
    sys.PZ1 + sys.PZ0 = ContinuousLinearMap.id ℝ Z := by
  ext z; simp [PZ0_apply]

theorem PX1_add_PX0_apply (sys : RadialPDAE X Z U) (x : X) :
    sys.PX1 x + sys.PX0 x = x := by
  simp [PX0_apply]

theorem PZ1_add_PZ0_apply (sys : RadialPDAE X Z U) (z : Z) :
    sys.PZ1 z + sys.PZ0 z = z := by
  simp [PZ0_apply]

/-- A vector `x` lies in `X₁` iff `P^{X₁} x = x`. -/
theorem mem_X1_iff (sys : RadialPDAE X Z U) {x : X} :
    x ∈ sys.X1 ↔ sys.PX1 x = x := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ⟨x, hx⟩⟩
  rw [← hy]; exact sys.PX1_apply_PX1 y

/-- A vector `x` lies in `X₀` iff `P^{X₀} x = x`. -/
theorem mem_X0_iff (sys : RadialPDAE X Z U) {x : X} :
    x ∈ sys.X0 ↔ sys.PX0 x = x := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ⟨x, hx⟩⟩
  rw [← hy]; exact sys.PX0_apply_PX0 y

/-- A vector `z` lies in `Z₁` iff `P^{Z₁} z = z`. -/
theorem mem_Z1_iff (sys : RadialPDAE X Z U) {z : Z} :
    z ∈ sys.Z1 ↔ sys.PZ1 z = z := by
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun hz ↦ ⟨z, hz⟩⟩
  rw [← hw]; exact sys.PZ1_apply_PZ1 w

/-- A vector `z` lies in `Z₀` iff `P^{Z₀} z = z`. -/
theorem mem_Z0_iff (sys : RadialPDAE X Z U) {z : Z} :
    z ∈ sys.Z0 ↔ sys.PZ0 z = z := by
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun hz ↦ ⟨z, hz⟩⟩
  rw [← hw]; exact sys.PZ0_apply_PZ0 w

/-- `X₁` is a closed subspace of `X` (hence a complete Hilbert space). -/
theorem isClosed_X1 (sys : RadialPDAE X Z U) : _root_.IsClosed (sys.X1 : Set X) := by
  have heq : (sys.X1 : Set X) = {x : X | sys.PX1 x = x} := Set.ext fun _ ↦ sys.mem_X1_iff
  rw [heq]
  exact isClosed_eq sys.PX1.continuous continuous_id

/-- `X₀` is a closed subspace of `X`. -/
theorem isClosed_X0 (sys : RadialPDAE X Z U) : _root_.IsClosed (sys.X0 : Set X) := by
  have heq : (sys.X0 : Set X) = {x : X | sys.PX0 x = x} := Set.ext fun _ ↦ sys.mem_X0_iff
  rw [heq]
  exact isClosed_eq sys.PX0.continuous continuous_id

/-- `Z₁` is a closed subspace of `Z`. -/
theorem isClosed_Z1 (sys : RadialPDAE X Z U) : _root_.IsClosed (sys.Z1 : Set Z) := by
  have heq : (sys.Z1 : Set Z) = {z : Z | sys.PZ1 z = z} := Set.ext fun _ ↦ sys.mem_Z1_iff
  rw [heq]
  exact isClosed_eq sys.PZ1.continuous continuous_id

/-- `Z₀` is a closed subspace of `Z`. -/
theorem isClosed_Z0 (sys : RadialPDAE X Z U) : _root_.IsClosed (sys.Z0 : Set Z) := by
  have heq : (sys.Z0 : Set Z) = {z : Z | sys.PZ0 z = z} := Set.ext fun _ ↦ sys.mem_Z0_iff
  rw [heq]
  exact isClosed_eq sys.PZ0.continuous continuous_id

instance instCompleteSpaceX1 (sys : RadialPDAE X Z U) : CompleteSpace sys.X1 :=
  sys.isClosed_X1.completeSpace_coe

instance instCompleteSpaceX0 (sys : RadialPDAE X Z U) : CompleteSpace sys.X0 :=
  sys.isClosed_X0.completeSpace_coe

instance instCompleteSpaceZ1 (sys : RadialPDAE X Z U) : CompleteSpace sys.Z1 :=
  sys.isClosed_Z1.completeSpace_coe

instance instCompleteSpaceZ0 (sys : RadialPDAE X Z U) : CompleteSpace sys.Z0 :=
  sys.isClosed_Z0.completeSpace_coe

/-- The projection `X →L[ℝ] X₁` induced by `P^{X₁}`. -/
def projX1 (sys : RadialPDAE X Z U) : X →L[ℝ] sys.X1 :=
  sys.PX1.codRestrict sys.X1 fun x ↦ ⟨x, rfl⟩

/-- The projection `X →L[ℝ] X₀` induced by `P^{X₀}`. -/
def projX0 (sys : RadialPDAE X Z U) : X →L[ℝ] sys.X0 :=
  sys.PX0.codRestrict sys.X0 fun x ↦ ⟨x, rfl⟩

/-- The projection `Z →L[ℝ] Z₁` induced by `P^{Z₁}`. -/
def projZ1 (sys : RadialPDAE X Z U) : Z →L[ℝ] sys.Z1 :=
  sys.PZ1.codRestrict sys.Z1 fun z ↦ ⟨z, rfl⟩

/-- The projection `Z →L[ℝ] Z₀` induced by `P^{Z₀}`. -/
def projZ0 (sys : RadialPDAE X Z U) : Z →L[ℝ] sys.Z0 :=
  sys.PZ0.codRestrict sys.Z0 fun z ↦ ⟨z, rfl⟩

@[simp, grind =]
theorem coe_projX1_apply (sys : RadialPDAE X Z U) (x : X) :
    (sys.projX1 x : X) = sys.PX1 x := by rfl

@[simp, grind =]
theorem coe_projX0_apply (sys : RadialPDAE X Z U) (x : X) :
    (sys.projX0 x : X) = sys.PX0 x := by rfl

@[simp, grind =]
theorem coe_projZ1_apply (sys : RadialPDAE X Z U) (z : Z) :
    (sys.projZ1 z : Z) = sys.PZ1 z := by rfl

@[simp, grind =]
theorem coe_projZ0_apply (sys : RadialPDAE X Z U) (z : Z) :
    (sys.projZ0 z : Z) = sys.PZ0 z := by rfl

@[simp]
theorem projX1_coe (sys : RadialPDAE X Z U) (x₁ : sys.X1) :
    sys.projX1 (x₁ : X) = x₁ :=
  Subtype.ext (sys.mem_X1_iff.mp x₁.2)

@[simp]
theorem projX0_coe (sys : RadialPDAE X Z U) (x₀ : sys.X0) :
    sys.projX0 (x₀ : X) = x₀ :=
  Subtype.ext (sys.mem_X0_iff.mp x₀.2)

@[simp]
theorem projZ1_coe (sys : RadialPDAE X Z U) (z₁ : sys.Z1) :
    sys.projZ1 (z₁ : Z) = z₁ :=
  Subtype.ext (sys.mem_Z1_iff.mp z₁.2)

@[simp]
theorem projZ0_coe (sys : RadialPDAE X Z U) (z₀ : sys.Z0) :
    sys.projZ0 (z₀ : Z) = z₀ :=
  Subtype.ext (sys.mem_Z0_iff.mp z₀.2)

/-- Canonical inclusion `X₁ →L[ℝ] X`. -/
def inclX1 (sys : RadialPDAE X Z U) : sys.X1 →L[ℝ] X := sys.X1.subtypeL

/-- Canonical inclusion `X₀ →L[ℝ] X`. -/
def inclX0 (sys : RadialPDAE X Z U) : sys.X0 →L[ℝ] X := sys.X0.subtypeL

/-- Canonical inclusion `Z₁ →L[ℝ] Z`. -/
def inclZ1 (sys : RadialPDAE X Z U) : sys.Z1 →L[ℝ] Z := sys.Z1.subtypeL

/-- Canonical inclusion `Z₀ →L[ℝ] Z`. -/
def inclZ0 (sys : RadialPDAE X Z U) : sys.Z0 →L[ℝ] Z := sys.Z0.subtypeL

@[simp, grind =]
theorem inclX1_apply (sys : RadialPDAE X Z U) (x₁ : sys.X1) : sys.inclX1 x₁ = (x₁ : X) := by rfl

@[simp, grind =]
theorem inclX0_apply (sys : RadialPDAE X Z U) (x₀ : sys.X0) : sys.inclX0 x₀ = (x₀ : X) := by rfl

@[simp, grind =]
theorem inclZ1_apply (sys : RadialPDAE X Z U) (z₁ : sys.Z1) : sys.inclZ1 z₁ = (z₁ : Z) := by rfl

@[simp, grind =]
theorem inclZ0_apply (sys : RadialPDAE X Z U) (z₀ : sys.Z0) : sys.inclZ0 z₀ = (z₀ : Z) := by rfl

/-- The splitting equivalence `P̃^X : X ≃L[ℝ] X₁ × X₀` from equation (2.5)–(2.6). -/
def splitX (sys : RadialPDAE X Z U) : X ≃L[ℝ] sys.X1 × sys.X0 :=
  ContinuousLinearEquiv.equivOfInverse
    (sys.projX1.prod sys.projX0)
    (sys.inclX1.comp (ContinuousLinearMap.fst ℝ sys.X1 sys.X0) +
      sys.inclX0.comp (ContinuousLinearMap.snd ℝ sys.X1 sys.X0))
    (fun x ↦ by simp)
    (fun ⟨x₁, x₀⟩ ↦ by
      ext
      · change sys.PX1 ((x₁ : X) + (x₀ : X)) = (x₁ : X)
        rw [map_add, sys.mem_X1_iff.mp x₁.2]
        have h0 : sys.PX1 (x₀ : X) = 0 := by
          rw [← sys.mem_X0_iff.mp x₀.2]
          exact DFunLike.congr_fun sys.PX1_comp_PX0 (x₀ : X)
        rw [h0, add_zero]
      · change sys.PX0 ((x₁ : X) + (x₀ : X)) = (x₀ : X)
        rw [map_add, sys.mem_X0_iff.mp x₀.2]
        have h1 : sys.PX0 (x₁ : X) = 0 := by
          rw [← sys.mem_X1_iff.mp x₁.2]
          exact DFunLike.congr_fun sys.PX0_comp_PX1 (x₁ : X)
        rw [h1, zero_add])

/-- The splitting equivalence `P̃^Z : Z ≃L[ℝ] Z₁ × Z₀` from equation (2.5)–(2.7). -/
def splitZ (sys : RadialPDAE X Z U) : Z ≃L[ℝ] sys.Z1 × sys.Z0 :=
  ContinuousLinearEquiv.equivOfInverse
    (sys.projZ1.prod sys.projZ0)
    (sys.inclZ1.comp (ContinuousLinearMap.fst ℝ sys.Z1 sys.Z0) +
      sys.inclZ0.comp (ContinuousLinearMap.snd ℝ sys.Z1 sys.Z0))
    (fun z ↦ by simp)
    (fun ⟨z₁, z₀⟩ ↦ by
      ext
      · change sys.PZ1 ((z₁ : Z) + (z₀ : Z)) = (z₁ : Z)
        rw [map_add, sys.mem_Z1_iff.mp z₁.2]
        have h0 : sys.PZ1 (z₀ : Z) = 0 := by
          rw [← sys.mem_Z0_iff.mp z₀.2]
          exact DFunLike.congr_fun sys.PZ1_comp_PZ0 (z₀ : Z)
        rw [h0, add_zero]
      · change sys.PZ0 ((z₁ : Z) + (z₀ : Z)) = (z₀ : Z)
        rw [map_add, sys.mem_Z0_iff.mp z₀.2]
        have h1 : sys.PZ0 (z₁ : Z) = 0 := by
          rw [← sys.mem_Z1_iff.mp z₁.2]
          exact DFunLike.congr_fun sys.PZ0_comp_PZ1 (z₁ : Z)
        rw [h1, zero_add])

@[simp, grind =]
theorem splitX_apply (sys : RadialPDAE X Z U) (x : X) :
    sys.splitX x = (sys.projX1 x, sys.projX0 x) := by rfl

@[simp, grind =]
theorem splitX_symm_apply (sys : RadialPDAE X Z U) (p : sys.X1 × sys.X0) :
    sys.splitX.symm p = (p.1 : X) + (p.2 : X) := by rfl

@[simp, grind =]
theorem splitZ_apply (sys : RadialPDAE X Z U) (z : Z) :
    sys.splitZ z = (sys.projZ1 z, sys.projZ0 z) := by rfl

@[simp, grind =]
theorem splitZ_symm_apply (sys : RadialPDAE X Z U) (p : sys.Z1 × sys.Z0) :
    sys.splitZ.symm p = (p.1 : Z) + (p.2 : Z) := by rfl

/-! ### 2. Derived Intertwining and Weierstrass Operator Identities -/

theorem PZ1_E_apply (sys : RadialPDAE X Z U) (x : X) :
    sys.PZ1 (sys.E x) = sys.E (sys.PX1 x) :=
  DFunLike.congr_fun sys.intertwine_E x

theorem E_PX0_apply (sys : RadialPDAE X Z U) (x : X) :
    sys.E (sys.PX0 x) = 0 :=
  DFunLike.congr_fun sys.E_comp_PX0 x

@[simp]
theorem E_comp_PX1 (sys : RadialPDAE X Z U) : sys.E.comp sys.PX1 = sys.E := by
  ext x
  have h : sys.E (sys.PX1 x) + sys.E (sys.PX0 x) = sys.E x := by
    rw [← map_add, sys.PX1_add_PX0_apply]
  rw [sys.E_PX0_apply, add_zero] at h
  exact h

@[simp]
theorem PZ1_comp_E (sys : RadialPDAE X Z U) : sys.PZ1.comp sys.E = sys.E := by
  rw [sys.intertwine_E, sys.E_comp_PX1]

@[simp]
theorem PZ0_comp_E (sys : RadialPDAE X Z U) : sys.PZ0.comp sys.E = 0 := by
  ext x
  have h := DFunLike.congr_fun sys.PZ1_comp_E x
  change sys.E x - sys.PZ1 (sys.E x) = 0
  change sys.PZ1 (sys.E x) = sys.E x at h
  rw [h, sub_self]

theorem PZ0_E_apply (sys : RadialPDAE X Z U) (x : X) : sys.PZ0 (sys.E x) = 0 :=
  DFunLike.congr_fun sys.PZ0_comp_E x

theorem E1Inv_E_apply (sys : RadialPDAE X Z U) (x : X) :
    sys.E1Inv (sys.E x) = sys.PX1 x :=
  DFunLike.congr_fun sys.E1Inv_comp_E x

theorem E_E1Inv_apply (sys : RadialPDAE X Z U) (z : Z) :
    sys.E (sys.E1Inv z) = sys.PZ1 z :=
  DFunLike.congr_fun sys.E_comp_E1Inv z

theorem PX1_E1Inv_apply (sys : RadialPDAE X Z U) (z : Z) :
    sys.PX1 (sys.E1Inv z) = sys.E1Inv z :=
  DFunLike.congr_fun sys.PX1_comp_E1Inv z

theorem E1Inv_PZ1_apply (sys : RadialPDAE X Z U) (z : Z) :
    sys.E1Inv (sys.PZ1 z) = sys.E1Inv z :=
  DFunLike.congr_fun sys.E1Inv_comp_PZ1 z

theorem PX0_A0Inv_apply (sys : RadialPDAE X Z U) (z : Z) :
    sys.PX0 (sys.A0Inv z) = sys.A0Inv z := by
  have h := DFunLike.congr_fun sys.PX1_comp_A0Inv z
  change sys.PX1 (sys.A0Inv z) = 0 at h
  simp [PX0_apply, h]

theorem A0Inv_PZ0_apply (sys : RadialPDAE X Z U) (z : Z) :
    sys.A0Inv (sys.PZ0 z) = sys.A0Inv z := by
  have h := DFunLike.congr_fun sys.A0Inv_comp_PZ1 z
  change sys.A0Inv (sys.PZ1 z) = 0 at h
  simp [PZ0_apply, h]

theorem PX0_mem_domain (sys : RadialPDAE X Z U) (x : sys.A.domain) :
    sys.PX0 (x : X) ∈ sys.A.domain := by
  simpa [PX0_apply] using sys.A.domain.sub_mem x.2 (sys.PX1_mem_domain x)

theorem intertwine_A_PX0 (sys : RadialPDAE X Z U) (x : sys.A.domain) :
    sys.PZ0 (sys.A x) = sys.A ⟨sys.PX0 (x : X), sys.PX0_mem_domain x⟩ := by
  have hsub : (⟨sys.PX0 (x : X), sys.PX0_mem_domain x⟩ : sys.A.domain) =
      x - ⟨sys.PX1 (x : X), sys.PX1_mem_domain x⟩ := Subtype.ext rfl
  rw [hsub, sys.A.map_sub, ← sys.intertwine_A x, PZ0_apply]

/-- The invertible restriction `E₁ : X₁ ≃L[ℝ] Z₁`. -/
def E1Equiv (sys : RadialPDAE X Z U) : sys.X1 ≃L[ℝ] sys.Z1 :=
  ContinuousLinearEquiv.equivOfInverse
    ((sys.E.comp sys.inclX1).codRestrict sys.Z1 fun x₁ ↦ by
      rw [sys.mem_Z1_iff]
      exact DFunLike.congr_fun sys.PZ1_comp_E (x₁ : X))
    ((sys.E1Inv.comp sys.inclZ1).codRestrict sys.X1 fun z₁ ↦ by
      rw [sys.mem_X1_iff]
      exact sys.PX1_E1Inv_apply (z₁ : Z))
    (fun x₁ ↦ Subtype.ext (by
      change sys.E1Inv (sys.E (x₁ : X)) = (x₁ : X)
      rw [sys.E1Inv_E_apply, sys.mem_X1_iff.mp x₁.2]))
    (fun z₁ ↦ Subtype.ext (by
      change sys.E (sys.E1Inv (z₁ : Z)) = (z₁ : Z)
      rw [sys.E_E1Inv_apply, sys.mem_Z1_iff.mp z₁.2]))

@[simp, grind =]
theorem coe_E1Equiv_apply (sys : RadialPDAE X Z U) (x₁ : sys.X1) :
    (sys.E1Equiv x₁ : Z) = sys.E (x₁ : X) := by rfl

@[simp, grind =]
theorem coe_E1Equiv_symm_apply (sys : RadialPDAE X Z U) (z₁ : sys.Z1) :
    (sys.E1Equiv.symm z₁ : X) = sys.E1Inv (z₁ : Z) := by rfl

/-- Projected input operator `B₁ = P^{Z₁} B : U →L[ℝ] Z`. -/
def B1 (sys : RadialPDAE X Z U) : U →L[ℝ] Z := sys.PZ1.comp sys.B

/-- Projected input operator `B₀ = P^{Z₀} B : U →L[ℝ] Z`. -/
def B0 (sys : RadialPDAE X Z U) : U →L[ℝ] Z := sys.PZ0.comp sys.B

/-- Weierstrass dynamical input operator `B̃₁ = E₁⁻¹ B₁ : U →L[ℝ] X₁`. -/
def B1Tilde (sys : RadialPDAE X Z U) : U →L[ℝ] sys.X1 :=
  (sys.E1Inv.comp sys.B).codRestrict sys.X1 fun u ↦ by
    rw [sys.mem_X1_iff]
    exact sys.PX1_E1Inv_apply (sys.B u)

/-- Weierstrass algebraic input operator `B̃₀ = A₀⁻¹ B₀ : U →L[ℝ] X₀`. -/
def B0Tilde (sys : RadialPDAE X Z U) : U →L[ℝ] sys.X0 :=
  (sys.A0Inv.comp sys.B).codRestrict sys.X0 fun u ↦ by
    rw [sys.mem_X0_iff]
    exact sys.PX0_A0Inv_apply (sys.B u)

/-- Ambient-valued form `B̃₀ : U →L[ℝ] X` of the algebraic input operator. -/
def B0TildeAmb (sys : RadialPDAE X Z U) : U →L[ℝ] X := sys.inclX0.comp sys.B0Tilde

/-- Ambient-valued form `B̃₁ : U →L[ℝ] X` of the dynamical input operator. -/
def B1TildeAmb (sys : RadialPDAE X Z U) : U →L[ℝ] X := sys.inclX1.comp sys.B1Tilde

@[simp, grind =]
theorem B1_apply (sys : RadialPDAE X Z U) (u : U) : sys.B1 u = sys.PZ1 (sys.B u) := by rfl

@[simp, grind =]
theorem B0_apply (sys : RadialPDAE X Z U) (u : U) : sys.B0 u = sys.PZ0 (sys.B u) := by rfl

@[simp, grind =]
theorem coe_B1Tilde_apply (sys : RadialPDAE X Z U) (u : U) :
    (sys.B1Tilde u : X) = sys.E1Inv (sys.B u) := by rfl

@[simp, grind =]
theorem coe_B0Tilde_apply (sys : RadialPDAE X Z U) (u : U) :
    (sys.B0Tilde u : X) = sys.A0Inv (sys.B u) := by rfl

@[simp, grind =]
theorem B1TildeAmb_apply (sys : RadialPDAE X Z U) (u : U) :
    sys.B1TildeAmb u = sys.E1Inv (sys.B u) := by rfl

@[simp, grind =]
theorem B0TildeAmb_apply (sys : RadialPDAE X Z U) (u : U) :
    sys.B0TildeAmb u = sys.A0Inv (sys.B u) := by rfl

theorem B1Tilde_eq_E1Inv_B1 (sys : RadialPDAE X Z U) (u : U) :
    (sys.B1Tilde u : X) = sys.E1Inv (sys.B1 u) := by
  rw [coe_B1Tilde_apply, B1_apply, sys.E1Inv_PZ1_apply]

theorem B0Tilde_eq_A0Inv_B0 (sys : RadialPDAE X Z U) (u : U) :
    (sys.B0Tilde u : X) = sys.A0Inv (sys.B0 u) := by
  rw [coe_B0Tilde_apply, B0_apply, sys.A0Inv_PZ0_apply]

/-- The Hilbert-space adjoint `C₀`-semigroup `T†(t)` on `X₁`. -/
def TAdj (sys : RadialPDAE X Z U) : StronglyContinuousSemigroup sys.X1 :=
  sys.T.hilbertAdjoint

@[simp, grind =]
theorem TAdj_apply (sys : RadialPDAE X Z U) (t : ℝ≥0) :
    sys.TAdj t = ContinuousLinearMap.adjoint (sys.T t) :=
  sys.T.hilbertAdjoint_apply t

@[simp, grind =]
theorem TAdj_realOperator (sys : RadialPDAE X Z U) (t : ℝ) :
    sys.TAdj.realOperator t = ContinuousLinearMap.adjoint (sys.T.realOperator t) :=
  sys.T.hilbertAdjoint_realOperator t

/-! ### 3. Mild Dynamical State, Algebraic State, Admissible Controls and Variations -/

/-- The mild dynamical sub-state `x₁(t; x₁₀, t₀)` on `[t₀, ∞)` given by Duhamel's formula
(equation (2.10)):
$$x_1(t) = T(t - t_0) x_{1,0} + \int_{t_0}^{t} T(t - s) \tilde{B}_1 u(s)\,ds.$$ -/
def state1 (sys : RadialPDAE X Z U) (x10 : sys.X1) (u : ℝ → U) (t0 t : ℝ) : sys.X1 :=
  sys.T.realOperator (t - t0) x10 +
    ∫ s in t0..t, sys.T.realOperator (t - s) (sys.B1Tilde (u s))

/-- The consistent algebraic sub-state `x₀(t) = -B̃₀ u(t)` (equation (2.12)). -/
def state0 (sys : RadialPDAE X Z U) (u : ℝ → U) (t : ℝ) : sys.X0 :=
  -(sys.B0Tilde (u t))

/-- The combined consistent PDAE state `x(t) = x₁(t) + x₀(t)` in `X` (equation (2.13)). -/
def state (sys : RadialPDAE X Z U) (xi : X) (u : ℝ → U) (t0 t : ℝ) : X :=
  (sys.state1 (sys.projX1 xi) u t0 t : X) + (sys.state0 u t : X)

/-- The homogeneous control-to-state variation map `φ(h)(t)` (equation (3.3)):
$$\phi(h)(t) = \int_{t_0}^{t} T(t - s) \tilde{B}_1 h(s)\,ds - \tilde{B}_0 h(t).$$ -/
def stateVar1 (sys : RadialPDAE X Z U) (h : ℝ → U) (t0 t : ℝ) : sys.X1 :=
  ∫ s in t0..t, sys.T.realOperator (t - s) (sys.B1Tilde (h s))

/-- Full variation map `φ(h)(t) = stateVar1 h t₀ t - B̃₀ h(t) ∈ X`. -/
def stateVar (sys : RadialPDAE X Z U) (h : ℝ → U) (t0 t : ℝ) : X :=
  (sys.stateVar1 h t0 t : X) - (sys.B0Tilde (h t) : X)

theorem state1_def (sys : RadialPDAE X Z U) (x10 : sys.X1) (u : ℝ → U) (t0 t : ℝ) :
    sys.state1 x10 u t0 t = sys.T.realOperator (t - t0) x10 +
      ∫ s in t0..t, sys.T.realOperator (t - s) (sys.B1Tilde (u s)) := by rfl

theorem state0_def (sys : RadialPDAE X Z U) (u : ℝ → U) (t : ℝ) :
    sys.state0 u t = -(sys.B0Tilde (u t)) := by rfl

theorem state_def (sys : RadialPDAE X Z U) (xi : X) (u : ℝ → U) (t0 t : ℝ) :
    sys.state xi u t0 t = (sys.state1 (sys.projX1 xi) u t0 t : X) + (sys.state0 u t : X) := by rfl

theorem stateVar1_def (sys : RadialPDAE X Z U) (h : ℝ → U) (t0 t : ℝ) :
    sys.stateVar1 h t0 t = ∫ s in t0..t, sys.T.realOperator (t - s) (sys.B1Tilde (h s)) := by rfl

theorem stateVar_def (sys : RadialPDAE X Z U) (h : ℝ → U) (t0 t : ℝ) :
    sys.stateVar h t0 t = (sys.stateVar1 h t0 t : X) - (sys.B0Tilde (h t) : X) := by rfl

@[simp]
theorem state1_self (sys : RadialPDAE X Z U) (x10 : sys.X1) (u : ℝ → U) (t0 : ℝ) :
    sys.state1 x10 u t0 t0 = x10 := by
  simp [state1_def]

@[simp]
theorem stateVar1_self (sys : RadialPDAE X Z U) (h : ℝ → U) (t0 : ℝ) :
    sys.stateVar1 h t0 t0 = 0 := by
  simp [stateVar1_def]

/-- Congruence of `state1` under controls agreeing on `[t₀, t]`. -/
theorem state1_congr (sys : RadialPDAE X Z U) (x10 : sys.X1) {u₁ u₂ : ℝ → U} {t0 t : ℝ}
    (ht : t0 ≤ t) (h : Set.EqOn u₁ u₂ (Icc t0 t)) :
    sys.state1 x10 u₁ t0 t = sys.state1 x10 u₂ t0 t := by
  rw [state1_def, state1_def]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht] at hs
  rw [h hs]

/-- Time-shift relation between `state1` and `StronglyContinuousSemigroup.duhamel`. -/
theorem state1_eq_duhamel (sys : RadialPDAE X Z U) (x10 : sys.X1) (u : ℝ → U)
    {t0 t : ℝ} (ht : t0 ≤ t) :
    sys.state1 x10 u t0 t =
      sys.T.duhamel (fun s ↦ sys.B1Tilde (u (t0 + s))) x10 (t - t0) := by
  have h0 : 0 ≤ t - t0 := sub_nonneg.mpr ht
  rw [state1_def, sys.T.duhamel_eq_add_intervalIntegral _ x10 h0]
  congr 1
  have hcomp := intervalIntegral.integral_comp_add_left
    (fun s ↦ sys.T.realOperator (t - s) (sys.B1Tilde (u s))) t0 (a := 0) (b := t - t0)
  rw [add_zero, add_sub_cancel] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hsub : t - (t0 + s) = t - t0 - s := by ring
  rw [hsub]

/-- Continuity of `state1` on `[t₀, t_f]` when `u` is continuous on `[t₀, t_f]`. -/
theorem continuousOn_state1 (sys : RadialPDAE X Z U) (x10 : sys.X1) {u : ℝ → U} {t0 tf : ℝ}
    (ht : t0 ≤ tf) (hu : ContinuousOn u (Icc t0 tf)) :
    ContinuousOn (fun t ↦ sys.state1 x10 u t0 t) (Icc t0 tf) := by
  let uExt : ℝ → U := fun s ↦ u (min (t0 + s) tf)
  have huExt : ContinuousOn (fun s ↦ sys.B1Tilde (uExt s)) (Ici 0) := by
    refine sys.B1Tilde.continuous.comp_continuousOn ?_
    refine hu.comp ((continuous_const.add continuous_id).min continuous_const).continuousOn ?_
    intro s hs
    exact ⟨le_min (by linarith [mem_Ici.mp hs]) ht, min_le_right _ _⟩
  have hdu : ContinuousOn (fun t ↦ sys.T.duhamel (fun s ↦ sys.B1Tilde (uExt s)) x10 (t - t0))
      (Icc t0 tf) :=
    (sys.T.continuousOn_duhamel huExt x10).comp
      (continuous_id.sub continuous_const).continuousOn
      (fun t (ht' : t ∈ Icc t0 tf) ↦ sub_nonneg.mpr ht'.1)
  refine hdu.congr fun t ht' ↦ ?_
  dsimp only
  rw [sys.state1_eq_duhamel x10 u ht'.1]
  have h0 : 0 ≤ t - t0 := sub_nonneg.mpr ht'.1
  rw [sys.T.duhamel_eq_add_intervalIntegral _ x10 h0,
    sys.T.duhamel_eq_add_intervalIntegral _ x10 h0]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le h0] at hs
  have hmin : min (t0 + s) tf = t0 + s := min_eq_left (by linarith [hs.2, ht'.2])
  simp [uExt, hmin]

/-- Continuity of `stateVar1` on `[t₀, t_f]` when `h` is continuous on `[t₀, t_f]`. -/
theorem continuousOn_stateVar1 (sys : RadialPDAE X Z U) {h : ℝ → U} {t0 tf : ℝ}
    (ht : t0 ≤ tf) (hh : ContinuousOn h (Icc t0 tf)) :
    ContinuousOn (fun t ↦ sys.stateVar1 h t0 t) (Icc t0 tf) := by
  have hc := sys.continuousOn_state1 0 ht hh
  refine hc.congr fun t _ ↦ ?_
  simp [state1_def, stateVar1_def]

/-- Continuity of `state` on `[t₀, t_f]` when `u` is continuous on `[t₀, t_f]`. -/
theorem continuousOn_state (sys : RadialPDAE X Z U) (xi : X) {u : ℝ → U} {t0 tf : ℝ}
    (ht : t0 ≤ tf) (hu : ContinuousOn u (Icc t0 tf)) :
    ContinuousOn (fun t ↦ sys.state xi u t0 t) (Icc t0 tf) := by
  refine (continuous_subtype_val.comp_continuousOn
    (sys.continuousOn_state1 (sys.projX1 xi) ht hu)).add ?_
  exact continuous_subtype_val.comp_continuousOn
    ((sys.B0Tilde.continuous.comp_continuousOn hu).neg)

/-- Continuity of `stateVar` on `[t₀, t_f]` when `h` is continuous on `[t₀, t_f]`. -/
theorem continuousOn_stateVar (sys : RadialPDAE X Z U) {h : ℝ → U} {t0 tf : ℝ}
    (ht : t0 ≤ tf) (hh : ContinuousOn h (Icc t0 tf)) :
    ContinuousOn (fun t ↦ sys.stateVar h t0 t) (Icc t0 tf) := by
  refine (continuous_subtype_val.comp_continuousOn (sys.continuousOn_stateVar1 ht hh)).sub ?_
  exact continuous_subtype_val.comp_continuousOn (sys.B0Tilde.continuous.comp_continuousOn hh)

/-- Integrability of the convolution integrand `s ↦ T(t - s) B̃₁ u(s)` on `[t₀, t]`. -/
theorem intervalIntegrable_semigroup_B1Tilde (sys : RadialPDAE X Z U) {u : ℝ → U}
    {t0 t : ℝ} (ht : t0 ≤ t) (hu : ContinuousOn u (Icc t0 t)) :
    IntervalIntegrable (fun s ↦ sys.T.realOperator (t - s) (sys.B1Tilde (u s))) volume t0 t := by
  have hcont : ContinuousOn (fun s ↦ sys.T.realOperator (t - s) (sys.B1Tilde (u s))) (Icc t0 t) :=
    sys.T.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      (sys.B1Tilde.continuous.comp_continuousOn hu)
  rw [← uIcc_of_le ht] at hcont
  exact hcont.intervalIntegrable

/-- Additivity of `state1` under a control perturbation `u + h`. -/
theorem state1_add (sys : RadialPDAE X Z U) (x10 : sys.X1) {u h : ℝ → U} {t0 t : ℝ}
    (ht : t0 ≤ t) (hu : ContinuousOn u (Icc t0 t)) (hh : ContinuousOn h (Icc t0 t)) :
    sys.state1 x10 (u + h) t0 t = sys.state1 x10 u t0 t + sys.stateVar1 h t0 t := by
  rw [state1_def, state1_def, stateVar1_def]
  have hint :
      (∫ s in t0..t, sys.T.realOperator (t - s) (sys.B1Tilde ((u + h) s))) =
      (∫ s in t0..t, sys.T.realOperator (t - s) (sys.B1Tilde (u s))) +
      ∫ s in t0..t, sys.T.realOperator (t - s) (sys.B1Tilde (h s)) := by
    simp only [Pi.add_apply, map_add]
    exact intervalIntegral.integral_add
      (sys.intervalIntegrable_semigroup_B1Tilde ht hu)
      (sys.intervalIntegrable_semigroup_B1Tilde ht hh)
  rw [hint, add_assoc]

/-- Additivity of `state` under a control perturbation `u + h`:
`x_{u + h}(t) = x_u(t) + φ(h)(t)`. -/
theorem state_add (sys : RadialPDAE X Z U) (xi : X) {u h : ℝ → U} {t0 t : ℝ}
    (ht : t0 ≤ t) (hu : ContinuousOn u (Icc t0 t)) (hh : ContinuousOn h (Icc t0 t)) :
    sys.state xi (u + h) t0 t = sys.state xi u t0 t + sys.stateVar h t0 t := by
  rw [state_def, state_def, stateVar_def, sys.state1_add (sys.projX1 xi) ht hu hh]
  simp only [Submodule.coe_add, state0_def, Pi.add_apply, map_add, Submodule.coe_neg]
  abel

/-- Cocycle property of `state1` across an intermediate time `t₀ ≤ t₁ ≤ t`. -/
theorem state1_cocycle (sys : RadialPDAE X Z U) (x10 : sys.X1) {u : ℝ → U}
    {t0 t1 t : ℝ} (h01 : t0 ≤ t1) (h1t : t1 ≤ t) (hu : ContinuousOn u (Icc t0 t)) :
    sys.state1 x10 u t0 t = sys.state1 (sys.state1 x10 u t0 t1) u t1 t := by
  have h0t : t0 ≤ t := h01.trans h1t
  have h_full := sys.intervalIntegrable_semigroup_B1Tilde h0t hu
  have h_left : IntervalIntegrable
      (fun s ↦ sys.T.realOperator (t - s) (sys.B1Tilde (u s))) volume t0 t1 :=
    h_full.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le h0t]; exact ⟨h01, h1t⟩))
  have h_right : IntervalIntegrable
      (fun s ↦ sys.T.realOperator (t - s) (sys.B1Tilde (u s))) volume t1 t :=
    h_full.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le h0t]; exact ⟨h01, h1t⟩))
  have h_t1 := sys.intervalIntegrable_semigroup_B1Tilde h01 (hu.mono (Icc_subset_Icc_right h1t))
  rw [state1_def, state1_def, state1_def, map_add,
    ← sys.T.realOperator_add_apply (t - t1) (t1 - t0) (sub_nonneg.mpr h1t) (sub_nonneg.mpr h01),
    show (t - t1) + (t1 - t0) = t - t0 by ring,
    ← intervalIntegral.integral_add_adjacent_intervals h_left h_right, add_assoc]
  congr 2
  rw [← (sys.T.realOperator (t - t1)).intervalIntegral_comp_comm h_t1]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le h01] at hs
  rw [← sys.T.realOperator_add_apply (t - t1) (t1 - s)
    (sub_nonneg.mpr h1t) (sub_nonneg.mpr hs.2)]
  congr 2; ring

/-- The set of admissible controls `𝒰_a` on `[t₀, t_f]` for initial state `x_i` (equation (2.15)):
controls continuous on `[t₀, t_f]` satisfying the consistency relation `(x_i)₀ = -B̃₀ u(t₀)`. -/
def IsAdmissibleControl (sys : RadialPDAE X Z U) (xi : X) (t0 tf : ℝ) (u : ℝ → U) : Prop :=
  ContinuousOn u (Icc t0 tf) ∧ sys.projX0 xi = -(sys.B0Tilde (u t0))

theorem isAdmissibleControl_def (sys : RadialPDAE X Z U) (xi : X) (t0 tf : ℝ) (u : ℝ → U) :
    sys.IsAdmissibleControl xi t0 tf u ↔
      ContinuousOn u (Icc t0 tf) ∧ sys.projX0 xi = -(sys.B0Tilde (u t0)) := Iff.rfl

/-- The set of admissible variations `𝒱_a` on `[t₀, t_f]` (equation (3.1)):
variations continuous on `[t₀, t_f]` satisfying `0 = -B̃₀ h(t₀)`. -/
def IsAdmissibleVariation (sys : RadialPDAE X Z U) (t0 tf : ℝ) (h : ℝ → U) : Prop :=
  ContinuousOn h (Icc t0 tf) ∧ (0 : sys.X0) = -(sys.B0Tilde (h t0))

theorem isAdmissibleVariation_def (sys : RadialPDAE X Z U) (t0 tf : ℝ) (h : ℝ → U) :
    sys.IsAdmissibleVariation t0 tf h ↔
      ContinuousOn h (Icc t0 tf) ∧ (0 : sys.X0) = -(sys.B0Tilde (h t0)) := Iff.rfl

theorem IsAdmissibleVariation.B0Tilde_apply_zero {sys : RadialPDAE X Z U} {t0 tf : ℝ} {h : ℝ → U}
    (hh : sys.IsAdmissibleVariation t0 tf h) : sys.B0Tilde (h t0) = 0 := by
  have h1 := hh.2
  simpa using congrArg Neg.neg h1.symm

/-- Adding an admissible variation `h ∈ 𝒱_a` to an admissible control `u ∈ 𝒰_a` preserves
admissibility. -/
theorem IsAdmissibleControl.add_variation {sys : RadialPDAE X Z U} {xi : X} {t0 tf : ℝ}
    {u h : ℝ → U} (hu : sys.IsAdmissibleControl xi t0 tf u)
    (hh : sys.IsAdmissibleVariation t0 tf h) :
    sys.IsAdmissibleControl xi t0 tf (u + h) := by
  refine ⟨hu.1.add hh.1, ?_⟩
  simp [Pi.add_apply, map_add, hh.B0Tilde_apply_zero, hu.2]

/-- The difference of two admissible controls is an admissible variation. -/
theorem IsAdmissibleControl.sub_mem_variation {sys : RadialPDAE X Z U} {xi : X} {t0 tf : ℝ}
    {u v : ℝ → U} (hu : sys.IsAdmissibleControl xi t0 tf u)
    (hv : sys.IsAdmissibleControl xi t0 tf v) :
    sys.IsAdmissibleVariation t0 tf (u - v) := by
  refine ⟨hu.1.sub hv.1, ?_⟩
  have h1 : -(sys.B0Tilde (u t0)) = -(sys.B0Tilde (v t0)) := hu.2.symm.trans hv.2
  have h2 : sys.B0Tilde (u t0) = sys.B0Tilde (v t0) := neg_injective h1
  simp [Pi.sub_apply, map_sub, h2]

/-! ### 4. Quadratic Cost Weights, Projection Decoupling, and Performance Criterion -/

/-- **Quadratic cost weights** `(G, Q, R)` for a radial degree-0 PDAE (Section 2, equations
(2.14), (2.18), (2.19)):
- `G, Q : X →L[ℝ] X` are self-adjoint and positive semidefinite;
- `R : U →L[ℝ] U` is self-adjoint and uniformly coercive (`⟪R u, u⟫ ≥ ε ‖u‖²` for some `ε > 0`);
- `G` vanishes on `X₀` (`P^{X₁}† G P^{X₀} = P^{X₀}† G P^{X₁} = P^{X₀}† G P^{X₀} = 0`);
- `Q` decouples across `X₁ ⊕ X₀` (`P^{X₀}† Q P^{X₁} = P^{X₁}† Q P^{X₀} = 0`). -/
structure QuadraticWeights (sys : RadialPDAE X Z U) where
  /-- Terminal state weight `G ∈ ℒ(X)`. -/
  G : X →L[ℝ] X
  /-- Running state weight `Q ∈ ℒ(X)`. -/
  Q : X →L[ℝ] X
  /-- Control weight `R ∈ ℒ(U)`. -/
  R : U →L[ℝ] U
  /-- `G` is self-adjoint. -/
  isSelfAdjoint_G : IsSelfAdjoint G
  /-- `G` is nonnegative: `0 ≤ ⟪x, G x⟫` for all `x ∈ X`. -/
  G_nonneg : ∀ x : X, 0 ≤ ⟪x, G x⟫
  /-- `Q` is self-adjoint. -/
  isSelfAdjoint_Q : IsSelfAdjoint Q
  /-- `Q` is nonnegative: `0 ≤ ⟪x, Q x⟫` for all `x ∈ X`. -/
  Q_nonneg : ∀ x : X, 0 ≤ ⟪x, Q x⟫
  /-- `R` is self-adjoint. -/
  isSelfAdjoint_R : IsSelfAdjoint R
  /-- Coercivity constant `ε > 0` for `R`. -/
  eps : ℝ
  /-- Positivity of `ε`. -/
  eps_pos : 0 < eps
  /-- Uniform coercivity of `R`: `ε ‖u‖² ≤ ⟪u, R u⟫` for all `u ∈ U`. -/
  R_coercive : ∀ u : U, eps * ‖u‖ ^ 2 ≤ ⟪u, R u⟫
  /-- Equation (2.18): `P^{X₁}† G P^{X₀} = 0`. -/
  PX1Adj_G_PX0 : sys.PX1.adjoint.comp (G.comp sys.PX0) = 0
  /-- Equation (2.18): `P^{X₀}† G P^{X₁} = 0`. -/
  PX0Adj_G_PX1 : sys.PX0.adjoint.comp (G.comp sys.PX1) = 0
  /-- Equation (2.18): `P^{X₀}† G P^{X₀} = 0`. -/
  PX0Adj_G_PX0 : sys.PX0.adjoint.comp (G.comp sys.PX0) = 0
  /-- Equation (2.19): `P^{X₀}† Q P^{X₁} = 0`. -/
  PX0Adj_Q_PX1 : sys.PX0.adjoint.comp (Q.comp sys.PX1) = 0
  /-- Equation (2.19): `P^{X₁}† Q P^{X₀} = 0`. -/
  PX1Adj_Q_PX0 : sys.PX1.adjoint.comp (Q.comp sys.PX0) = 0

namespace QuadraticWeights

variable {sys : RadialPDAE X Z U}

theorem adjoint_G (w : QuadraticWeights sys) : w.G.adjoint = w.G := by
  rw [← ContinuousLinearMap.star_eq_adjoint]; exact w.isSelfAdjoint_G.star_eq

theorem adjoint_Q (w : QuadraticWeights sys) : w.Q.adjoint = w.Q := by
  rw [← ContinuousLinearMap.star_eq_adjoint]; exact w.isSelfAdjoint_Q.star_eq

theorem adjoint_R (w : QuadraticWeights sys) : w.R.adjoint = w.R := by
  rw [← ContinuousLinearMap.star_eq_adjoint]; exact w.isSelfAdjoint_R.star_eq

theorem inner_G_comm (w : QuadraticWeights sys) (x y : X) : ⟪x, w.G y⟫ = ⟪w.G x, y⟫ := by
  rw [← w.adjoint_G, ContinuousLinearMap.adjoint_inner_left, w.adjoint_G]

theorem inner_Q_comm (w : QuadraticWeights sys) (x y : X) : ⟪x, w.Q y⟫ = ⟪w.Q x, y⟫ := by
  rw [← w.adjoint_Q, ContinuousLinearMap.adjoint_inner_left, w.adjoint_Q]

theorem inner_R_comm (w : QuadraticWeights sys) (u v : U) : ⟪u, w.R v⟫ = ⟪w.R u, v⟫ := by
  rw [← w.adjoint_R, ContinuousLinearMap.adjoint_inner_left, w.adjoint_R]

/-- Equation (2.18) implies `G P^{X₀} = 0`. -/
theorem G_comp_PX0 (w : QuadraticWeights sys) : w.G.comp sys.PX0 = 0 := by
  ext x
  have h1 := DFunLike.congr_fun w.PX1Adj_G_PX0 x
  have h2 := DFunLike.congr_fun w.PX0Adj_G_PX0 x
  have hsum : (sys.PX1.adjoint + sys.PX0.adjoint) (w.G (sys.PX0 x)) = 0 := by
    change sys.PX1.adjoint (w.G (sys.PX0 x)) + sys.PX0.adjoint (w.G (sys.PX0 x)) = 0
    simp only [ContinuousLinearMap.comp_apply, zero_apply] at h1 h2
    rw [h1, h2, add_zero]
  have hid : sys.PX1.adjoint + sys.PX0.adjoint = ContinuousLinearMap.id ℝ X := by
    rw [← map_add, sys.PX1_add_PX0, ContinuousLinearMap.adjoint_id]
  rw [hid] at hsum
  exact hsum

/-- Equation (2.18) implies `G = P^{X₁}† G P^{X₁}`. -/
theorem G_eq_PX1Adj_G_PX1 (w : QuadraticWeights sys) :
    w.G = sys.PX1.adjoint.comp (w.G.comp sys.PX1) := by
  ext x
  have hG0 : w.G (sys.PX0 x) = 0 := DFunLike.congr_fun w.G_comp_PX0 x
  have hGx : w.G x = w.G (sys.PX1 x) := by
    conv_lhs => rw [← sys.PX1_add_PX0_apply x]
    rw [map_add, hG0, add_zero]
  have hid : sys.PX1.adjoint + sys.PX0.adjoint = ContinuousLinearMap.id ℝ X := by
    rw [← map_add, sys.PX1_add_PX0, ContinuousLinearMap.adjoint_id]
  have h01 := DFunLike.congr_fun w.PX0Adj_G_PX1 x
  simp only [ContinuousLinearMap.comp_apply, zero_apply] at h01 ⊢
  calc w.G x = (sys.PX1.adjoint + sys.PX0.adjoint) (w.G (sys.PX1 x)) := by
        rw [hid, ContinuousLinearMap.id_apply, hGx]
    _ = sys.PX1.adjoint (w.G (sys.PX1 x)) + sys.PX0.adjoint (w.G (sys.PX1 x)) := rfl
    _ = sys.PX1.adjoint (w.G (sys.PX1 x)) := by rw [h01, add_zero]

/-- Equation (2.19) implies `Q` decouples:
`⟪x, Q y⟫ = ⟪P^{X₁} x, Q (P^{X₁} y)⟫ + ⟪P^{X₀} x, Q (P^{X₀} y)⟫`. -/
theorem inner_Q_split (w : QuadraticWeights sys) (x y : X) :
    ⟪x, w.Q y⟫ = ⟪sys.PX1 x, w.Q (sys.PX1 y)⟫ + ⟪sys.PX0 x, w.Q (sys.PX0 y)⟫ := by
  have h10 : ⟪sys.PX1 x, w.Q (sys.PX0 y)⟫ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    have h := DFunLike.congr_fun w.PX1Adj_Q_PX0 y
    simp only [ContinuousLinearMap.comp_apply, zero_apply] at h
    rw [h, inner_zero_right]
  have h01 : ⟪sys.PX0 x, w.Q (sys.PX1 y)⟫ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    have h := DFunLike.congr_fun w.PX0Adj_Q_PX1 y
    simp only [ContinuousLinearMap.comp_apply, zero_apply] at h
    rw [h, inner_zero_right]
  conv_lhs => rw [← sys.PX1_add_PX0_apply x, ← sys.PX1_add_PX0_apply y]
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, h10, h01, add_zero, zero_add]

/-- Equation (2.18) implies `⟪x, G y⟫ = ⟪P^{X₁} x, G (P^{X₁} y)⟫`. -/
theorem inner_G_split (w : QuadraticWeights sys) (x y : X) :
    ⟪x, w.G y⟫ = ⟪sys.PX1 x, w.G (sys.PX1 y)⟫ := by
  conv_lhs => rw [w.G_eq_PX1Adj_G_PX1]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

/-- The compressed self-adjoint terminal weight `G₁ = inclX1† ∘ G ∘ inclX1 : X₁ →L[ℝ] X₁`.
Using the orthogonal compression ensures `G₁ ∈ ℒ(X₁)` is genuinely self-adjoint and nonnegative on
`X₁` even when `P^{X₁}` is an oblique (non-orthogonal) projection, and satisfies
`⟪x₁, G₁ y₁⟫_{X₁} = ⟪(x₁ : X), G (y₁ : X)⟫_X`. -/
def G1 (w : QuadraticWeights sys) : sys.X1 →L[ℝ] sys.X1 :=
  sys.inclX1.adjoint.comp (w.G.comp sys.inclX1)

/-- The compressed self-adjoint running weight `Q₁ = inclX1† ∘ Q ∘ inclX1 : X₁ →L[ℝ] X₁`. -/
def Q1 (w : QuadraticWeights sys) : sys.X1 →L[ℝ] sys.X1 :=
  sys.inclX1.adjoint.comp (w.Q.comp sys.inclX1)

/-- The compressed self-adjoint algebraic running weight
`Q₀ = inclX0† ∘ Q ∘ inclX0 : X₀ →L[ℝ] X₀`. -/
def Q0 (w : QuadraticWeights sys) : sys.X0 →L[ℝ] sys.X0 :=
  sys.inclX0.adjoint.comp (w.Q.comp sys.inclX0)

theorem inner_G1 (w : QuadraticWeights sys) (x₁ y₁ : sys.X1) :
    ⟪x₁, w.G1 y₁⟫ = ⟪(x₁ : X), w.G (y₁ : X)⟫ := by
  simp [G1, ContinuousLinearMap.adjoint_inner_right]

theorem inner_Q1 (w : QuadraticWeights sys) (x₁ y₁ : sys.X1) :
    ⟪x₁, w.Q1 y₁⟫ = ⟪(x₁ : X), w.Q (y₁ : X)⟫ := by
  simp [Q1, ContinuousLinearMap.adjoint_inner_right]

theorem inner_Q0 (w : QuadraticWeights sys) (x₀ y₀ : sys.X0) :
    ⟪x₀, w.Q0 y₀⟫ = ⟪(x₀ : X), w.Q (y₀ : X)⟫ := by
  simp [Q0, ContinuousLinearMap.adjoint_inner_right]

theorem isSelfAdjoint_G1 (w : QuadraticWeights sys) : IsSelfAdjoint w.G1 := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x₁ y₁
  change ⟪w.G1 x₁, y₁⟫ = ⟪x₁, w.G1 y₁⟫
  rw [real_inner_comm y₁, inner_G1, inner_G1, w.inner_G_comm, real_inner_comm]

theorem isSelfAdjoint_Q1 (w : QuadraticWeights sys) : IsSelfAdjoint w.Q1 := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x₁ y₁
  change ⟪w.Q1 x₁, y₁⟫ = ⟪x₁, w.Q1 y₁⟫
  rw [real_inner_comm y₁, inner_Q1, inner_Q1, w.inner_Q_comm, real_inner_comm]

theorem isSelfAdjoint_Q0 (w : QuadraticWeights sys) : IsSelfAdjoint w.Q0 := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x₀ y₀
  change ⟪w.Q0 x₀, y₀⟫ = ⟪x₀, w.Q0 y₀⟫
  rw [real_inner_comm y₀, inner_Q0, inner_Q0, w.inner_Q_comm, real_inner_comm]

theorem adjoint_G1 (w : QuadraticWeights sys) : w.G1.adjoint = w.G1 := by
  rw [← ContinuousLinearMap.star_eq_adjoint]; exact w.isSelfAdjoint_G1.star_eq

theorem adjoint_Q1 (w : QuadraticWeights sys) : w.Q1.adjoint = w.Q1 := by
  rw [← ContinuousLinearMap.star_eq_adjoint]; exact w.isSelfAdjoint_Q1.star_eq

theorem adjoint_Q0 (w : QuadraticWeights sys) : w.Q0.adjoint = w.Q0 := by
  rw [← ContinuousLinearMap.star_eq_adjoint]; exact w.isSelfAdjoint_Q0.star_eq

theorem G1_nonneg (w : QuadraticWeights sys) (x₁ : sys.X1) : 0 ≤ ⟪x₁, w.G1 x₁⟫ := by
  rw [w.inner_G1]; exact w.G_nonneg (x₁ : X)

theorem Q1_nonneg (w : QuadraticWeights sys) (x₁ : sys.X1) : 0 ≤ ⟪x₁, w.Q1 x₁⟫ := by
  rw [w.inner_Q1]; exact w.Q_nonneg (x₁ : X)

theorem Q0_nonneg (w : QuadraticWeights sys) (x₀ : sys.X0) : 0 ≤ ⟪x₀, w.Q0 x₀⟫ := by
  rw [w.inner_Q0]; exact w.Q_nonneg (x₀ : X)

/-- The reduced control weight `R̃ = R + B̃₀† Q₀ B̃₀ : U →L[ℝ] U` (equation (3.20)). -/
def RTilde (w : QuadraticWeights sys) : U →L[ℝ] U :=
  w.R + sys.B0Tilde.adjoint.comp (w.Q0.comp sys.B0Tilde)

theorem RTilde_def (w : QuadraticWeights sys) :
    w.RTilde = w.R + sys.B0Tilde.adjoint.comp (w.Q0.comp sys.B0Tilde) := by rfl

@[simp, grind =]
theorem RTilde_apply (w : QuadraticWeights sys) (u : U) :
    w.RTilde u = w.R u + sys.B0Tilde.adjoint (w.Q0 (sys.B0Tilde u)) := by rfl

theorem isSelfAdjoint_RTilde (w : QuadraticWeights sys) : IsSelfAdjoint w.RTilde := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪w.RTilde u, v⟫ = ⟪u, w.RTilde v⟫
  simp only [RTilde_apply, inner_add_left, inner_add_right,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  rw [w.inner_R_comm, real_inner_comm (sys.B0Tilde v), w.inner_Q0, w.inner_Q0,
    w.inner_Q_comm, real_inner_comm (w.Q (sys.B0Tilde v : X))]

theorem adjoint_RTilde (w : QuadraticWeights sys) : w.RTilde.adjoint = w.RTilde := by
  rw [← ContinuousLinearMap.star_eq_adjoint]; exact w.isSelfAdjoint_RTilde.star_eq

/-- `R̃` inherits uniform coercivity with the same constant `ε > 0`. -/
theorem RTilde_coercive (w : QuadraticWeights sys) (u : U) :
    w.eps * ‖u‖ ^ 2 ≤ ⟪u, w.RTilde u⟫ := by
  rw [RTilde_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right]
  linarith [w.R_coercive u, w.Q0_nonneg (sys.B0Tilde u)]

/-- `R` is a unit in `U →L[ℝ] U`. -/
theorem isUnit_R (w : QuadraticWeights sys) : IsUnit w.R :=
  ContinuousLinearMap.isUnit_of_coercive w.R w.eps_pos fun u ↦ by
    rw [RCLike.re_to_real, real_inner_comm]; exact w.R_coercive u

/-- `R̃` is a unit in `U →L[ℝ] U`. -/
theorem isUnit_RTilde (w : QuadraticWeights sys) : IsUnit w.RTilde :=
  ContinuousLinearMap.isUnit_of_coercive w.RTilde w.eps_pos fun u ↦ by
    rw [RCLike.re_to_real, real_inner_comm]; exact w.RTilde_coercive u

/-- Continuous linear equivalence `R : U ≃L[ℝ] U` with bounded inverse `R⁻¹`. -/
def REquiv (w : QuadraticWeights sys) : U ≃L[ℝ] U :=
  ContinuousLinearEquiv.ofUnit w.isUnit_R.unit

/-- Continuous linear equivalence `R̃ : U ≃L[ℝ] U` with bounded inverse `R̃⁻¹`. -/
def RTildeEquiv (w : QuadraticWeights sys) : U ≃L[ℝ] U :=
  ContinuousLinearEquiv.ofUnit w.isUnit_RTilde.unit

@[simp, grind =]
theorem REquiv_apply (w : QuadraticWeights sys) (u : U) : w.REquiv u = w.R u := by
  change (w.isUnit_R.unit : U →L[ℝ] U) u = w.R u
  rw [IsUnit.unit_spec]

@[simp, grind =]
theorem RTildeEquiv_apply (w : QuadraticWeights sys) (u : U) : w.RTildeEquiv u = w.RTilde u := by
  change (w.isUnit_RTilde.unit : U →L[ℝ] U) u = w.RTilde u
  rw [IsUnit.unit_spec]

/-- Bounded inverse operator `R⁻¹ : U →L[ℝ] U`. -/
def RInv (w : QuadraticWeights sys) : U →L[ℝ] U := (w.REquiv.symm : U →L[ℝ] U)

/-- Bounded inverse operator `R̃⁻¹ : U →L[ℝ] U`. -/
def RTildeInv (w : QuadraticWeights sys) : U →L[ℝ] U := (w.RTildeEquiv.symm : U →L[ℝ] U)

@[simp]
theorem R_comp_RInv (w : QuadraticWeights sys) : w.R.comp w.RInv = ContinuousLinearMap.id ℝ U := by
  ext u
  change w.R (w.REquiv.symm u) = u
  rw [← w.REquiv_apply, w.REquiv.apply_symm_apply]

@[simp]
theorem RInv_comp_R (w : QuadraticWeights sys) : w.RInv.comp w.R = ContinuousLinearMap.id ℝ U := by
  ext u
  change w.REquiv.symm (w.R u) = u
  rw [← w.REquiv_apply, w.REquiv.symm_apply_apply]

@[simp]
theorem RTilde_comp_RTildeInv (w : QuadraticWeights sys) :
    w.RTilde.comp w.RTildeInv = ContinuousLinearMap.id ℝ U := by
  ext u
  change w.RTilde (w.RTildeEquiv.symm u) = u
  rw [← w.RTildeEquiv_apply, w.RTildeEquiv.apply_symm_apply]

@[simp]
theorem RTildeInv_comp_RTilde (w : QuadraticWeights sys) :
    w.RTildeInv.comp w.RTilde = ContinuousLinearMap.id ℝ U := by
  ext u
  change w.RTildeEquiv.symm (w.RTilde u) = u
  rw [← w.RTildeEquiv_apply, w.RTildeEquiv.symm_apply_apply]

@[simp]
theorem R_RInv_apply (w : QuadraticWeights sys) (u : U) : w.R (w.RInv u) = u :=
  DFunLike.congr_fun w.R_comp_RInv u

@[simp]
theorem RInv_R_apply (w : QuadraticWeights sys) (u : U) : w.RInv (w.R u) = u :=
  DFunLike.congr_fun w.RInv_comp_R u

theorem RTilde_RTildeInv_apply (w : QuadraticWeights sys) (u : U) :
    w.RTilde (w.RTildeInv u) = u :=
  DFunLike.congr_fun w.RTilde_comp_RTildeInv u

theorem RTildeInv_RTilde_apply (w : QuadraticWeights sys) (u : U) :
    w.RTildeInv (w.RTilde u) = u :=
  DFunLike.congr_fun w.RTildeInv_comp_RTilde u

theorem isSelfAdjoint_RInv (w : QuadraticWeights sys) : IsSelfAdjoint w.RInv := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  calc ⟪w.RInv u, v⟫ = ⟪w.RInv u, w.R (w.RInv v)⟫ := by rw [w.R_RInv_apply]
    _ = ⟪w.R (w.RInv u), w.RInv v⟫ := w.inner_R_comm _ _
    _ = ⟪u, w.RInv v⟫ := by rw [w.R_RInv_apply]

theorem isSelfAdjoint_RTildeInv (w : QuadraticWeights sys) : IsSelfAdjoint w.RTildeInv := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  calc ⟪w.RTildeInv u, v⟫ = ⟪w.RTildeInv u, w.RTilde (w.RTildeInv v)⟫ := by
        rw [w.RTilde_RTildeInv_apply]
    _ = ⟪w.RTilde (w.RTildeInv u), w.RTildeInv v⟫ := by
        rw [← w.adjoint_RTilde, ContinuousLinearMap.adjoint_inner_left, w.adjoint_RTilde]
    _ = ⟪u, w.RTildeInv v⟫ := by rw [w.RTilde_RTildeInv_apply]

/-- The quadratic performance criterion `J(x_i, u; t₀, t_f)` (equations (2.14) and (4.1)):
$$J(x_i, u; t_0, t_f) = \langle x(t_f), G x(t_f)\rangle_X +
\int_{t_0}^{t_f} \bigl(\langle x(s), Q x(s)\rangle_X + \langle u(s), R u(s)\rangle_U\bigr)\,ds.$$ -/
def cost (w : QuadraticWeights sys) (xi : X) (u : ℝ → U) (t0 tf : ℝ) : ℝ :=
  ⟪sys.state xi u t0 tf, w.G (sys.state xi u t0 tf)⟫ +
    ∫ s in t0..tf, (⟪sys.state xi u t0 s, w.Q (sys.state xi u t0 s)⟫ + ⟪u s, w.R (u s)⟫)

theorem cost_def (w : QuadraticWeights sys) (xi : X) (u : ℝ → U) (t0 tf : ℝ) :
    w.cost xi u t0 tf =
      ⟪sys.state xi u t0 tf, w.G (sys.state xi u t0 tf)⟫ +
        ∫ s in t0..tf, (⟪sys.state xi u t0 s, w.Q (sys.state xi u t0 s)⟫ + ⟪u s, w.R (u s)⟫) := by
  rfl

/-- The reduced dynamical cost functional `J_1(x_{1,0}, u; t₀, t_f)` on `X₁` (equation (4.10)):
$$J_1(x_{1,0}, u; t_0, t_f) = \langle x_1(t_f), G_1 x_1(t_f)\rangle_{X_1} +
\int_{t_0}^{t_f} \bigl(\langle x_1(s), Q_1 x_1(s)\rangle_{X_1} +
\langle u(s), \tilde{R} u(s)\rangle_U\bigr)\,ds.$$ -/
def reducedCost (w : QuadraticWeights sys) (x10 : sys.X1) (u : ℝ → U) (t0 tf : ℝ) : ℝ :=
  ⟪sys.state1 x10 u t0 tf, w.G1 (sys.state1 x10 u t0 tf)⟫ +
    ∫ s in t0..tf,
      (⟪sys.state1 x10 u t0 s, w.Q1 (sys.state1 x10 u t0 s)⟫ + ⟪u s, w.RTilde (u s)⟫)

theorem reducedCost_def (w : QuadraticWeights sys) (x10 : sys.X1) (u : ℝ → U) (t0 tf : ℝ) :
    w.reducedCost x10 u t0 tf =
      ⟪sys.state1 x10 u t0 tf, w.G1 (sys.state1 x10 u t0 tf)⟫ +
        ∫ s in t0..tf,
          (⟪sys.state1 x10 u t0 s, w.Q1 (sys.state1 x10 u t0 s)⟫ + ⟪u s, w.RTilde (u s)⟫) := by
  rfl

/-- Exact reduction of the PDAE cost `J(x_i, u; t₀, t_f)` to the dynamical cost
`J₁((x_i)₁, u; t₀, t_f)` with reduced control weight `R̃` (first part of Proposition 4.2,
equation (4.10)). -/
theorem cost_eq_reducedCost (w : QuadraticWeights sys) (xi : X) (u : ℝ → U) (t0 tf : ℝ) :
    w.cost xi u t0 tf = w.reducedCost (sys.projX1 xi) u t0 tf := by
  rw [cost_def, reducedCost_def]
  have hterm :
      ⟪sys.state xi u t0 tf, w.G (sys.state xi u t0 tf)⟫ =
      ⟪sys.state1 (sys.projX1 xi) u t0 tf, w.G1 (sys.state1 (sys.projX1 xi) u t0 tf)⟫ := by
    rw [w.inner_G_split, w.inner_G1]
    have hpx1 : sys.PX1 (sys.state xi u t0 tf) = (sys.state1 (sys.projX1 xi) u t0 tf : X) := by
      rw [state_def, map_add, sys.mem_X1_iff.mp (sys.state1 _ _ _ _).2]
      have h0 : sys.PX1 (sys.state0 u tf : X) = 0 := by
        rw [← sys.mem_X0_iff.mp (sys.state0 u tf).2]
        exact DFunLike.congr_fun sys.PX1_comp_PX0 _
      rw [h0, add_zero]
    rw [hpx1]
  rw [hterm]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hpx1 : sys.PX1 (sys.state xi u t0 s) = (sys.state1 (sys.projX1 xi) u t0 s : X) := by
    rw [state_def, map_add, sys.mem_X1_iff.mp (sys.state1 _ _ _ _).2]
    have h0 : sys.PX1 (sys.state0 u s : X) = 0 := by
      rw [← sys.mem_X0_iff.mp (sys.state0 u s).2]
      exact DFunLike.congr_fun sys.PX1_comp_PX0 _
    rw [h0, add_zero]
  have hpx0 : sys.PX0 (sys.state xi u t0 s) = (sys.state0 u s : X) := by
    rw [state_def, map_add, sys.mem_X0_iff.mp (sys.state0 u s).2]
    have h1 : sys.PX0 (sys.state1 (sys.projX1 xi) u t0 s : X) = 0 := by
      rw [← sys.mem_X1_iff.mp (sys.state1 _ _ _ _).2]
      exact DFunLike.congr_fun sys.PX0_comp_PX1 _
    rw [h1, zero_add]
  rw [w.inner_Q_split, hpx1, hpx0, w.inner_Q1, RTilde_apply, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right, w.inner_Q0]
  simp only [state0_def, Submodule.coe_neg, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  ring

/-- Congruence of `cost` under controls agreeing on `[t₀, t_f]`. -/
theorem cost_congr (w : QuadraticWeights sys) (xi : X) {u₁ u₂ : ℝ → U} {t0 tf : ℝ}
    (ht : t0 ≤ tf) (h : Set.EqOn u₁ u₂ (Icc t0 tf)) :
    w.cost xi u₁ t0 tf = w.cost xi u₂ t0 tf := by
  rw [w.cost_eq_reducedCost, w.cost_eq_reducedCost, reducedCost_def, reducedCost_def]
  rw [sys.state1_congr (sys.projX1 xi) ht h]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht] at hs
  rw [sys.state1_congr (sys.projX1 xi) hs.1 (h.mono (Icc_subset_Icc_right hs.2)), h hs]

end QuadraticWeights

end Basic

end RadialPDAE

end Papers.arxiv_2404_03766
