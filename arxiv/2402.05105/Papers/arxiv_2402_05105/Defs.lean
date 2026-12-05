module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian L. von Blanckenburg, Philip K.
   Schwartz, "On gauge transformations in twistless-torsional Newton--Cartan geometry",
   arXiv:2402.05105 (v1), https://arxiv.org/abs/2402.05105v1, DOI:
   https://doi.org/10.1088/1361-6382/ae1801. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Orthogonal
public import TauCeti.Geometry.Manifold.DifferentialForm.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
public import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Manifold.Distribution
public import TauCeti.Geometry.Manifold.VectorField.Regularity

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Twistless-Torsional Newton--Cartan Geometry: Core Structures and Gauge Transformations

This module defines the fundamental differential-geometric objects of twistless-torsional
Newton--Cartan (`TTNC`) geometry on a finite-dimensional real manifold `M` of dimension `n + 1`
(`n ≥ 1`) with finite-degree (`C^r`, `r ≥ 2`) or smooth (`r = ∞`) regularity:

1. **Galilei manifolds (`GalileiManifold`)**: a nowhere-vanishing clock one-form `τ` together with a
   symmetric, positive-semidefinite contravariant `2`-tensor field `h` (the space metric) whose
   degenerate direction is spanned by `τ` (`h(τ, ·) = 0` and `h(α, α) = 0 ↔ α ∈ ℝ · τ`).
2. **Spacelike and unit timelike vector fields, absolute time, and twistless torsion**:
   `IsSpacelike` (`τ(X) = 0`), `IsUnitTimelike` (`τ(v) = 1`), `HasAbsoluteTime` (`dτ = 0`), and
   `IsTwistlessTorsional` (`τ ∧ dτ = 0`).
3. **Homogeneous Galilei group and Bargmann representation**: `GalileiGroup n` (`O(n) ⋉ ℝ^n`),
   its linear action on `ℝ × EuclideanSpace ℝ (Fin n)`, and the Bargmann central-extension
   representation `GalileiGroup.bargmannRep`.
4. **Local Galilei frames, Bargmann forms, and locally Galilei-invariant quantities**:
   `LocalGalileiFrame` (`(v, e_a)` with `τ(v) = 1` and `h^{μν} = δ^{ab} e_a^μ e_b^ν`),
   `BargmannForm` obeying the Milne-boost transformation law, the locally Galilei-invariant unit
   timelike vector field `v̂^μ = v^μ + h^{μν} a_ν`, the locally Galilei-invariant potential
   `φ̂ = a(v) + (1/2) h(a, a)`, and Type I (`a ↦ a + dχ`) and Type II (`a ↦ a - L_ζ τ`) gauge
   transformations.

## Main declarations

- `Papers.arxiv_2402_05105.covectorAt`, `Papers.arxiv_2402_05105.ofCovectorAt`: canonical
  identification between fiberwise `1`-forms and continuous linear functionals on
  `TangentSpace I x`.
- `Papers.arxiv_2402_05105.ContravariantTwoTensor`,
  `Papers.arxiv_2402_05105.IsContMDiffContravariantTwoTensor`: contravariant `2`-tensor fields and
  `C^r` regularity.
- `Papers.arxiv_2402_05105.GalileiManifold`: Galilei manifold `(M, τ, h)` of dimension `n + 1`
  and regularity `r ≥ 2`.
- `Papers.arxiv_2402_05105.GalileiGroup`, `Papers.arxiv_2402_05105.GalileiGroup.bargmannRep`:
  the homogeneous Galilei group `O(n) ⋉ ℝ^n` and its Bargmann representation.
- `Papers.arxiv_2402_05105.LocalGalileiFrame`, `Papers.arxiv_2402_05105.BargmannForm`: local
  Galilei frames and Bargmann forms.
- `Papers.arxiv_2402_05105.GalileiManifold.sharp`,
  `Papers.arxiv_2402_05105.BargmannForm.invariantVectorFieldOn`,
  `Papers.arxiv_2402_05105.BargmannForm.invariantPotentialOn`,
  `Papers.arxiv_2402_05105.BargmannForm.typeIGauge`,
  `Papers.arxiv_2402_05105.BargmannForm.typeIIGauge`.

## Source correspondence

- `Gauge_trafo_Newton--Cartan.tex`:
  - `\label{sec:TTNC}` (Eqs. 2.1–2.10): `GalileiManifold`, `IsUnitTimelike`, `IsSpacelike`,
    `HasAbsoluteTime`, `IsTwistlessTorsional`, `LocalGalileiFrame`, `GalileiGroup`,
    `GalileiGroup.bargmannRep`, `BargmannForm`, `BargmannForm.invariantVectorFieldOn`,
    `BargmannForm.invariantPotentialOn`, `BargmannForm.typeIGauge`, `BargmannForm.typeIIGauge`.

## Formalization Notes

None in the definitions (see `README.md#formalization-notes` for Section 3.2 formula notes).
-/

@[expose] public section

noncomputable section

open Bundle Filter Module Set TauCeti
open scoped ContDiff Manifold Topology BigOperators

namespace Papers.arxiv_2402_05105

section Covectors

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- View a fiberwise real `1`-form at `x` as a continuous linear functional on
`TangentSpace I x`. -/
def covectorAt (α : RoughForm I M ℝ 1) (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm
    (α x)

/-- View a continuous linear functional on `TangentSpace I x` as a fiberwise real `1`-form. -/
def ofCovectorAt {x : M} (η : TangentSpace I x →L[ℝ] ℝ) :
    TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1) η

@[simp]
theorem covectorAt_apply (α : RoughForm I M ℝ 1) (x : M) (v : TangentSpace I x) :
    covectorAt α x v = α x ![v] := by
  dsimp [covectorAt, ContinuousAlternatingMap.ofSubsingletonLIE]
  exact congrArg (α x) (funext fun i ↦ by fin_cases i; rfl)

@[simp]
theorem ofCovectorAt_apply {x : M} (η : TangentSpace I x →L[ℝ] ℝ)
    (v : Fin 1 → TangentSpace I x) :
    ofCovectorAt η v = η (v 0) := by
  rfl

@[simp]
theorem covectorAt_ofCovectorAt {x : M} (η : TangentSpace I x →L[ℝ] ℝ) :
    covectorAt (fun _ ↦ ofCovectorAt η) x = η := by
  ext v
  simp

@[simp]
theorem ofCovectorAt_covectorAt (α : RoughForm I M ℝ 1) (x : M) :
    ofCovectorAt (covectorAt α x) = α x := by
  ext v
  have hv : ![v 0] = v := by
    ext i
    fin_cases i
    rfl
  simpa using congrArg (α x) hv

@[simp]
theorem covectorAt_zero (x : M) : covectorAt (0 : RoughForm I M ℝ 1) x = 0 := by
  ext v
  simp

@[simp]
theorem covectorAt_add (α β : RoughForm I M ℝ 1) (x : M) :
    covectorAt (α + β) x = covectorAt α x + covectorAt β x := by
  ext v
  simp

@[simp]
theorem covectorAt_sub (α β : RoughForm I M ℝ 1) (x : M) :
    covectorAt (α - β) x = covectorAt α x - covectorAt β x := by
  ext v
  simp

@[simp]
theorem covectorAt_smul (f : M → ℝ) (α : RoughForm I M ℝ 1) (x : M) :
    covectorAt (fun y ↦ f y • α y) x = f x • covectorAt α x := by
  ext v
  simp

theorem covectorAt_eq_zero_iff (α : RoughForm I M ℝ 1) (x : M) :
    covectorAt α x = 0 ↔ α x = 0 := by
  constructor
  · intro h
    rw [← ofCovectorAt_covectorAt α x, h]
    ext v
    simp
  · intro h
    ext v
    simp [h]

end Covectors

section ContravariantTensor

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

/-- A contravariant `2`-tensor field on `M`, assigning to each point `x` a continuous bilinear
form on `T*_x M`. -/
abbrev ContravariantTwoTensor (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] :=
  ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ

end ContravariantTensor

section ContravariantTensorProps

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- A contravariant `2`-tensor field `h` has regularity `C^r` on an open set `U` when its pairing
with any two `C^r` `1`-forms on `U` is a `C^r` real-valued function on `U`. -/
def IsContMDiffOnContravariantTwoTensor (I : ModelWithCorners ℝ E H) [IsManifold I 1 M] (r : ℕ∞)
    (h : ContravariantTwoTensor I M) (U : Set M) : Prop :=
  ∀ {α β : RoughForm I M ℝ 1},
    ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) x (α x)) U →
    ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) x (β x)) U →
    ContMDiffOn I 𝓘(ℝ) r (fun x ↦ h x (covectorAt α x) (covectorAt β x)) U

/-- Global `C^r` regularity of a contravariant `2`-tensor field `h` on `M`. -/
def IsContMDiffContravariantTwoTensor (I : ModelWithCorners ℝ E H) [IsManifold I 1 M] (r : ℕ∞)
    (h : ContravariantTwoTensor I M) : Prop :=
  IsContMDiffOnContravariantTwoTensor I r h univ

/-- A contravariant `2`-tensor field `h` is symmetric and positive definite (a Riemannian cometric)
on a subset `U` when `h x α β = h x β α` and `0 < h x α α` for all nonzero covectors `α` at
points `x ∈ U`. -/
def IsRiemannianCometricOn (h : ContravariantTwoTensor I M) (U : Set M) : Prop :=
  (∀ x ∈ U, ∀ α β, h x α β = h x β α) ∧
  (∀ x ∈ U, ∀ α, 0 ≤ h x α α) ∧
  (∀ x ∈ U, ∀ α, h x α α = 0 → α = 0)

end ContravariantTensorProps

section GalileiManifoldDef

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
  [ChartedSpace H M]

/-- A **Galilei manifold** `(M, τ, h)` of dimension `n + 1` (`n ≥ 1`) and regularity `C^r`
(`r ≥ 2`): a nowhere-vanishing clock `1`-form `τ` and a symmetric, positive-semidefinite
contravariant `2`-tensor field `h` (the space metric) whose degenerate direction is spanned by
`τ`. -/
structure GalileiManifold [IsManifold I 2 M] (r : ℕ∞) (n : ℕ) where
  /-- Spacetime dimension is `n + 1`. -/
  dim_eq : Module.finrank ℝ E = n + 1
  /-- Spatial dimension is at least `1`. -/
  one_le_dim : 1 ≤ n
  /-- Field regularity is at least `C^2`. -/
  two_le_reg : 2 ≤ r
  /-- The clock `1`-form `τ`. -/
  clockForm : RoughForm I M ℝ 1
  /-- `τ` is of class `C^r`. -/
  clockForm_smooth : IsSmoothForm I r clockForm
  /-- `τ` is nowhere vanishing. -/
  clockForm_ne_zero : ∀ x : M, clockForm x ≠ 0
  /-- The contravariant space metric `h`. -/
  spaceMetric : ContravariantTwoTensor I M
  /-- `h` is of class `C^r`. -/
  spaceMetric_smooth : IsContMDiffContravariantTwoTensor I r spaceMetric
  /-- Symmetry of `h`. -/
  spaceMetric_symm : ∀ (x : M) (α β : TangentSpace I x →L[ℝ] ℝ),
    spaceMetric x α β = spaceMetric x β α
  /-- Positive semidefiniteness of `h`. -/
  spaceMetric_nonneg : ∀ (x : M) (α : TangentSpace I x →L[ℝ] ℝ),
    0 ≤ spaceMetric x α α
  /-- Orthogonality `τ_μ h^{μν} = 0`. -/
  spaceMetric_clockForm : ∀ (x : M) (α : TangentSpace I x →L[ℝ] ℝ),
    spaceMetric x (covectorAt clockForm x) α = 0
  /-- The null cone of `h` at each point is spanned by `τ`. -/
  spaceMetric_ker_eq_span_clockForm : ∀ (x : M) (α : TangentSpace I x →L[ℝ] ℝ),
    spaceMetric x α α = 0 → α ∈ Submodule.span ℝ {covectorAt clockForm x}

namespace GalileiManifold

variable {I M} [IsManifold I 2 M] {r : ℕ∞} {n : ℕ} (G : GalileiManifold I M r n)

/-- A vector field `X` is **spacelike** on `U` if `τ(X) = 0` on `U`. -/
def IsSpacelikeOn (X : ∀ x : M, TangentSpace I x) (U : Set M) : Prop :=
  ∀ x ∈ U, G.clockForm x ![X x] = 0

/-- A global vector field `X` is **spacelike** if `τ(X) = 0` everywhere. -/
def IsSpacelike (X : ∀ x : M, TangentSpace I x) : Prop :=
  G.IsSpacelikeOn X univ

/-- A vector field `v` is **unit timelike** on `U` if `τ(v) = 1` on `U`. -/
def IsUnitTimelikeOn (v : ∀ x : M, TangentSpace I x) (U : Set M) : Prop :=
  ∀ x ∈ U, G.clockForm x ![v x] = 1

/-- A global vector field `v` is **unit timelike** if `τ(v) = 1` everywhere. -/
def IsUnitTimelike (v : ∀ x : M, TangentSpace I x) : Prop :=
  G.IsUnitTimelikeOn v univ

/-- **Absolute time**: `dτ = 0`. -/
def HasAbsoluteTime : Prop :=
  mextDeriv G.clockForm = 0

omit [FiniteDimensional ℝ E] in
theorem hasAbsoluteTime_iff : G.HasAbsoluteTime ↔ mextDeriv G.clockForm = 0 := Iff.rfl

/-- **Twistless torsion** (`TTNC` condition): `τ ∧ dτ = 0`. -/
def IsTwistlessTorsional : Prop :=
  RoughForm.wedge G.clockForm (mextDeriv G.clockForm) = 0

omit [FiniteDimensional ℝ E] in
theorem isTwistlessTorsional_iff :
    G.IsTwistlessTorsional ↔ RoughForm.wedge G.clockForm (mextDeriv G.clockForm) = 0 := Iff.rfl

omit [FiniteDimensional ℝ E] in
/-- Every Galilei manifold with absolute time satisfies the twistless torsion condition. -/
theorem IsTwistlessTorsional.of_hasAbsoluteTime (h : G.HasAbsoluteTime) :
    G.IsTwistlessTorsional := by
  unfold IsTwistlessTorsional HasAbsoluteTime at *
  rw [h]
  ext x v
  simp

/-- Raising an index with the space metric `h`: `h^♯_x(α)` is the tangent vector at `x`
representing the linear functional `β ↦ h_x(α, β)` on the finite-dimensional cotangent space. -/
def sharp (x : M) (α : TangentSpace I x →L[ℝ] ℝ) : TangentSpace I x :=
  (Module.evalEquiv ℝ (TangentSpace I x)).symm
    { toFun := fun β : Module.Dual ℝ (TangentSpace I x) ↦
        G.spaceMetric x α β.toContinuousLinearMap
      map_add' := fun β₁ β₂ ↦ by
        have h : (β₁ + β₂).toContinuousLinearMap =
            β₁.toContinuousLinearMap + β₂.toContinuousLinearMap := by
          ext w; rfl
        rw [h, map_add]
      map_smul' := fun c β ↦ by
        have h : (c • β).toContinuousLinearMap = c • β.toContinuousLinearMap := by
          ext w; rfl
        rw [h, map_smul, RingHom.id_apply] }

@[simp]
theorem apply_sharp (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) :
    β (G.sharp x α) = G.spaceMetric x α β := by
  exact LinearMap.congr_fun
    ((Module.evalEquiv ℝ (TangentSpace I x)).apply_symm_apply
      { toFun := fun γ : Module.Dual ℝ (TangentSpace I x) ↦
          G.spaceMetric x α γ.toContinuousLinearMap
        map_add' := fun γ₁ γ₂ ↦ by
          have h' : (γ₁ + γ₂).toContinuousLinearMap =
              γ₁.toContinuousLinearMap + γ₂.toContinuousLinearMap := by ext w; rfl
          rw [h', map_add]
        map_smul' := fun c γ ↦ by
          have h' : (c • γ).toContinuousLinearMap = c • γ.toContinuousLinearMap := by ext w; rfl
          rw [h', map_smul, RingHom.id_apply] }) β.toLinearMap

@[simp]
theorem clockForm_sharp (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    G.clockForm x ![G.sharp x α] = 0 := by
  rw [← covectorAt_apply, apply_sharp, G.spaceMetric_symm, G.spaceMetric_clockForm]

@[simp]
theorem sharp_zero (x : M) : G.sharp x 0 = 0 := by
  apply (Module.evalEquiv ℝ (TangentSpace I x)).injective
  ext β
  simp only [Module.evalEquiv_apply, Dual.eval_apply, map_zero]
  exact (G.apply_sharp x 0 β.toContinuousLinearMap).trans (by simp)

@[simp]
theorem sharp_add (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) :
    G.sharp x (α + β) = G.sharp x α + G.sharp x β := by
  apply (Module.evalEquiv ℝ (TangentSpace I x)).injective
  ext γ
  simp only [Module.evalEquiv_apply, Dual.eval_apply, map_add]
  refine (G.apply_sharp x (α + β) γ.toContinuousLinearMap).trans ?_
  rw [map_add, add_apply, ← G.apply_sharp, ← G.apply_sharp]
  rfl

@[simp]
theorem sharp_sub (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) :
    G.sharp x (α - β) = G.sharp x α - G.sharp x β := by
  apply (Module.evalEquiv ℝ (TangentSpace I x)).injective
  ext γ
  simp only [Module.evalEquiv_apply, Dual.eval_apply, map_sub]
  refine (G.apply_sharp x (α - β) γ.toContinuousLinearMap).trans ?_
  rw [map_sub, sub_apply, ← G.apply_sharp, ← G.apply_sharp]
  rfl

@[simp]
theorem sharp_smul (x : M) (c : ℝ) (α : TangentSpace I x →L[ℝ] ℝ) :
    G.sharp x (c • α) = c • G.sharp x α := by
  apply (Module.evalEquiv ℝ (TangentSpace I x)).injective
  ext γ
  simp only [Module.evalEquiv_apply, Dual.eval_apply, map_smul]
  refine (G.apply_sharp x (c • α) γ.toContinuousLinearMap).trans ?_
  rw [map_smul, smul_apply, smul_eq_mul, ← G.apply_sharp]
  rfl

@[simp]
theorem sharp_covectorAt_clockForm (x : M) :
    G.sharp x (covectorAt G.clockForm x) = 0 := by
  apply (Module.evalEquiv ℝ (TangentSpace I x)).injective
  ext γ
  simp only [Module.evalEquiv_apply, Dual.eval_apply, map_zero]
  exact (G.apply_sharp x (covectorAt G.clockForm x) γ.toContinuousLinearMap).trans
    (G.spaceMetric_clockForm x _)

end GalileiManifold

end GalileiManifoldDef

section GalileiGroupDef

/-- The orthochronous homogeneous **Galilei group** `Gal = O(n) ⋉ ℝ^n` consisting of spatial
rotations `R ∈ O(n)` and boost velocities `k ∈ EuclideanSpace ℝ (Fin n)`. -/
@[ext]
structure GalileiGroup (n : ℕ) where
  /-- Spatial orthogonal rotation `R ∈ O(n)`. -/
  rot : Matrix.orthogonalGroup (Fin n) ℝ
  /-- Galilei boost velocity `k ∈ ℝ^n`. -/
  boost : EuclideanSpace ℝ (Fin n)

namespace GalileiGroup

variable {n : ℕ}

instance : One (GalileiGroup n) where
  one := ⟨1, 0⟩

instance : Mul (GalileiGroup n) where
  mul g₁ g₂ := ⟨g₁.rot * g₂.rot,
    g₁.boost + WithLp.toLp 2 (g₁.rot.1.mulVec (WithLp.ofLp g₂.boost))⟩

@[simp]
theorem one_rot : (1 : GalileiGroup n).rot = 1 := rfl

@[simp]
theorem one_boost : (1 : GalileiGroup n).boost = 0 := rfl

@[simp]
theorem mul_rot (g₁ g₂ : GalileiGroup n) : (g₁ * g₂).rot = g₁.rot * g₂.rot := rfl

@[simp]
theorem mul_boost (g₁ g₂ : GalileiGroup n) :
    (g₁ * g₂).boost = g₁.boost + WithLp.toLp 2 (g₁.rot.1.mulVec (WithLp.ofLp g₂.boost)) := rfl

/-- The Bargmann representation `ρ̇ : Gal → End(ℝ^{n+1} ⊕ u(1))` (Eq. 2.6):
`ρ̇_{(R, k)}(y^t, y^a, φ) = (y^t, R y^a + y^t k, φ + (1/2) |k|^2 y^t + ⟨k, R y^a⟩)`. -/
def bargmannRep (g : GalileiGroup n) :
    (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) →ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) where
  toFun y :=
    let Ry : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (g.rot.1.mulVec (WithLp.ofLp y.2.1))
    (y.1,
     Ry + y.1 • g.boost,
     y.2.2 + (1 / 2 : ℝ) * ‖g.boost‖ ^ 2 * y.1 + inner ℝ g.boost Ry)
  map_add' y z := by
    have hR : WithLp.toLp 2 (g.rot.1.mulVec (WithLp.ofLp (y.2.1 + z.2.1))) =
        WithLp.toLp 2 (g.rot.1.mulVec (WithLp.ofLp y.2.1)) +
        WithLp.toLp 2 (g.rot.1.mulVec (WithLp.ofLp z.2.1)) := by
      rw [WithLp.ofLp_add, Matrix.mulVec_add, WithLp.toLp_add]
    simp only [Prod.fst_add, Prod.snd_add, hR, add_smul, inner_add_right]
    ext i <;> simp <;> ring
  map_smul' c y := by
    have hR : WithLp.toLp 2 (g.rot.1.mulVec (WithLp.ofLp (c • y.2.1))) =
        c • WithLp.toLp 2 (g.rot.1.mulVec (WithLp.ofLp y.2.1)) := by
      rw [WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul]
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, hR, inner_smul_right, smul_eq_mul]
    ext i
    · simp
    · simp [smul_smul, mul_comm]
    · simp; ring

@[simp]
theorem bargmannRep_apply (g : GalileiGroup n) (y : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    g.bargmannRep y =
      let Ry : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (g.rot.1.mulVec (WithLp.ofLp y.2.1))
      (y.1, Ry + y.1 • g.boost, y.2.2 + (1 / 2 : ℝ) * ‖g.boost‖ ^ 2 * y.1 + inner ℝ g.boost Ry) :=
  rfl

end GalileiGroup

end GalileiGroupDef

section FramesAndBargmann

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 2 M] {r : ℕ∞} {n : ℕ}

/-- A **local Galilei frame** `(v, e_a)` (`a = 1, ..., n`) on an open set `U ⊆ M` (Eq. 2.2):
`C^r` vector fields satisfying `τ(v) = 1` and `h^{μν} = δ^{ab} e_a^μ e_b^ν`. -/
structure LocalGalileiFrame (G : GalileiManifold I M r n) (U : Set M) where
  /-- Domain `U` is open. -/
  isOpen : IsOpen U
  /-- Unit timelike vector field `v`. -/
  timelike : ∀ x : M, TangentSpace I x
  /-- `v` is of class `C^r` on `U`. -/
  timelike_smooth : ContMDiffOn I I.tangent r (fun x ↦ (timelike x : TangentBundle I M)) U
  /-- Spatial orthonormal frame fields `e_a`. -/
  spacelike : Fin n → ∀ x : M, TangentSpace I x
  /-- Each `e_a` is of class `C^r` on `U`. -/
  spacelike_smooth : ∀ a, ContMDiffOn I I.tangent r (fun x ↦ (spacelike a x : TangentBundle I M)) U
  /-- Normalization `τ(v) = 1` on `U`. -/
  timelike_unit : ∀ x ∈ U, G.clockForm x ![timelike x] = 1
  /-- Space metric decomposition `h(α, β) = ∑_a α(e_a) β(e_a)` on `U`. -/
  spaceMetric_eq : ∀ x ∈ U, ∀ α β : TangentSpace I x →L[ℝ] ℝ,
    G.spaceMetric x α β = ∑ a : Fin n, α (spacelike a x) * β (spacelike a x)

/-- A **Bargmann form** `𝐚` of regularity `C^r` (`1 ≤ r`) on a `C^{r+1}` Galilei manifold
`(M, τ, h)` (Section 2, Eq. 2.5): assigns to each open set `U` and `C^r` unit timelike vector
field `v` on `U` a local `C^r` `1`-form `rep U v` (agreeing on overlaps) that transforms under
Milne boosts `v ↦ v'` by `a_{v'} = a_v + β + (1/2) h(β, β) τ` on `U`, where `β` is the unique
`1`-form on `U` with `β(v) = 0` and `h^♯(β) = v - v'`. -/
structure BargmannForm (G : GalileiManifold I M (r + 1) n) where
  /-- Regularity of the Bargmann form is at least `C^1`. -/
  one_le_reg : 1 ≤ r
  /-- Local representative `1`-form `a_v` with respect to a local unit timelike vector field `v` on
  an open set `U`. -/
  rep : ∀ (_U : Set M) (_v : ∀ x : M, TangentSpace I x), RoughForm I M ℝ 1
  /-- Regularity of `rep U v` whenever `U` is open and `v` is `C^r` unit timelike on `U`. -/
  rep_smooth : ∀ {U : Set M} {v : ∀ x : M, TangentSpace I x},
    IsOpen U → G.IsUnitTimelikeOn v U →
    ContMDiffOn I I.tangent r (fun x ↦ (v x : TangentBundle I M)) U →
    ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) x (rep U v x)) U
  /-- Restriction / overlap compatibility: if `v` and `v'` are `C^r` unit timelike on `U` and `U'`
  and agree at `x ∈ U ∩ U'`, their representatives agree at `x`. -/
  rep_congr_at : ∀ {U U' : Set M} {v v' : ∀ x : M, TangentSpace I x} {x : M},
    IsOpen U → IsOpen U' → x ∈ U → x ∈ U' →
    G.IsUnitTimelikeOn v U → G.IsUnitTimelikeOn v' U' →
    ContMDiffOn I I.tangent r (fun y ↦ (v y : TangentBundle I M)) U →
    ContMDiffOn I I.tangent r (fun y ↦ (v' y : TangentBundle I M)) U' →
    v x = v' x → rep U v x = rep U' v' x
  /-- Milne-boost transformation law (Eq. 2.5): if `v, v'` are `C^r` unit timelike on open `U` and
  `β` is a `1`-form satisfying `β(v) = 0` and `h^♯(β) = v - v'` at `x ∈ U`, then
  `a_{v'}(x) = a_v(x) + β(x) + (1/2) h_x(β_x, β_x) τ_x`. -/
  milne_boost_law : ∀ {U : Set M} {v v' : ∀ y : M, TangentSpace I y}
    {β : RoughForm I M ℝ 1} {x : M},
    IsOpen U → x ∈ U →
    G.IsUnitTimelikeOn v U → G.IsUnitTimelikeOn v' U →
    ContMDiffOn I I.tangent r (fun y ↦ (v y : TangentBundle I M)) U →
    ContMDiffOn I I.tangent r (fun y ↦ (v' y : TangentBundle I M)) U →
    β x ![v x] = 0 →
    G.sharp x (covectorAt β x) = v x - v' x →
    rep U v' x = rep U v x + β x +
      ((1 / 2 : ℝ) * G.spaceMetric x (covectorAt β x) (covectorAt β x)) • G.clockForm x

namespace BargmannForm

variable {G : GalileiManifold I M (r + 1) n} (B : BargmannForm G)

/-- The **locally Galilei-invariant unit timelike vector field** `v̂` (Eq. 2.7):
`v̂^μ = v^μ + h^{μν} a_ν`, defined locally with respect to any `C^r` unit timelike `v` on `U`. -/
def invariantVectorFieldOn (U : Set M) (v : ∀ x : M, TangentSpace I x) (x : M) :
    TangentSpace I x :=
  v x + G.sharp x (covectorAt (B.rep U v) x)

theorem invariantVectorFieldOn_def (U : Set M) (v : ∀ x : M, TangentSpace I x) (x : M) :
    B.invariantVectorFieldOn U v x = v x + G.sharp x (covectorAt (B.rep U v) x) := rfl

/-- The **locally Galilei-invariant potential** `φ̂` (Eq. 2.8b):
`φ̂ = a(v) + (1/2) h(a, a)`, defined locally with respect to any `C^r` unit timelike `v` on `U`. -/
def invariantPotentialOn (U : Set M) (v : ∀ x : M, TangentSpace I x) (x : M) : ℝ :=
  B.rep U v x ![v x] +
    (1 / 2 : ℝ) * G.spaceMetric x (covectorAt (B.rep U v) x) (covectorAt (B.rep U v) x)

theorem invariantPotentialOn_def (U : Set M) (v : ∀ x : M, TangentSpace I x) (x : M) :
    B.invariantPotentialOn U v x =
      B.rep U v x ![v x] +
        (1 / 2 : ℝ) * G.spaceMetric x (covectorAt (B.rep U v) x) (covectorAt (B.rep U v) x) :=
  rfl

/-- **Type I gauge transformation** of a Bargmann form (Eq. 2.9): `a ↦ a + dχ`. -/
def typeIGauge (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) (r + 1) χ) : BargmannForm G where
  one_le_reg := B.one_le_reg
  rep U v := B.rep U v + mextDeriv (RoughForm.ofFunction I χ)
  rep_smooth hU hv hvs := by
    have hreg : (r : WithTop ℕ∞) + 1 ≤ ((r + 1 : ℕ∞) : WithTop ℕ∞) := by
      exact_mod_cast le_refl (r + 1)
    have hdχ : IsSmoothForm I r (mextDeriv (RoughForm.ofFunction I χ)) :=
      isSmoothForm_mextDeriv
        ((isSmoothForm_ofFunction_iff (n := r + 1) (f := χ)).mpr hχ) hreg
    exact ContMDiffOn.add_section (B.rep_smooth hU hv hvs)
      ((isSmoothForm_def r _).mp hdχ).contMDiffOn
  rep_congr_at hU hU' hx hx' hv hv' hvs hvs' hvv' := by
    simp only [Pi.add_apply]
    rw [B.rep_congr_at hU hU' hx hx' hv hv' hvs hvs' hvv']
  milne_boost_law hU hx hv hv' hvs hvs' hβv hβsharp := by
    simp only [Pi.add_apply]
    rw [B.milne_boost_law hU hx hv hv' hvs hvs' hβv hβsharp]
    abel

@[simp]
theorem typeIGauge_rep (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) (r + 1) χ)
    (U : Set M) (v : ∀ x : M, TangentSpace I x) :
    (B.typeIGauge χ hχ).rep U v = B.rep U v + mextDeriv (RoughForm.ofFunction I χ) := rfl

/-- **Type II gauge transformation** of a Bargmann form (Eq. 2.10): `a ↦ a - L_ζ τ`, where
`L_ζ τ = ι_ζ dτ + d(τ(ζ))`. -/
def typeIIGauge (ζ : ∀ x : M, TangentSpace I x)
    (hζ : ContMDiff I I.tangent (r + 1) (fun x ↦ (ζ x : TangentBundle I M))) :
    BargmannForm G where
  one_le_reg := B.one_le_reg
  rep U v := B.rep U v - mlieDerivForm ζ G.clockForm
  rep_smooth hU hv hvs := by
    have hτ1 : IsSmoothForm I 1 G.clockForm :=
      G.clockForm_smooth.of_le
        (by exact_mod_cast le_trans (by norm_num : (1 : ℕ∞) ≤ 2) G.two_le_reg)
    have hζ1 : MDifferentiable I I.tangent (fun x ↦ (ζ x : TangentBundle I M)) :=
      hζ.mdifferentiable (by simp)
    have heq : mlieDerivForm ζ G.clockForm =
        (mextDeriv G.clockForm).interior ζ + mextDeriv (G.clockForm.interior ζ) :=
      mlieDerivForm_eq_interior_mextDeriv_add
        (((isSmoothForm_def 1 _).mp hτ1).mdifferentiable one_ne_zero) hζ1
    have hreg : (r : WithTop ℕ∞) + 1 ≤ ((r + 1 : ℕ∞) : WithTop ℕ∞) := by
      exact_mod_cast le_refl (r + 1)
    have hdτ : IsSmoothForm I r (mextDeriv G.clockForm) :=
      isSmoothForm_mextDeriv G.clockForm_smooth hreg
    have hι : IsSmoothForm I r ((mextDeriv G.clockForm).interior ζ) :=
      hdτ.interior (hζ.of_le (by exact_mod_cast le_self_add))
    have hdι : IsSmoothForm I r (mextDeriv (G.clockForm.interior ζ)) :=
      isSmoothForm_mextDeriv (G.clockForm_smooth.interior hζ) hreg
    have hL : IsSmoothForm I r (mlieDerivForm ζ G.clockForm) := by
      rw [heq]
      exact hι.add hdι
    exact ContMDiffOn.sub_section (B.rep_smooth hU hv hvs)
      ((isSmoothForm_def r _).mp hL).contMDiffOn
  rep_congr_at hU hU' hx hx' hv hv' hvs hvs' hvv' := by
    simp only [Pi.sub_apply]
    rw [B.rep_congr_at hU hU' hx hx' hv hv' hvs hvs' hvv']
  milne_boost_law hU hx hv hv' hvs hvs' hβv hβsharp := by
    simp only [Pi.sub_apply]
    rw [B.milne_boost_law hU hx hv hv' hvs hvs' hβv hβsharp]
    abel

@[simp]
theorem typeIIGauge_rep (ζ : ∀ x : M, TangentSpace I x)
    (hζ : ContMDiff I I.tangent (r + 1) (fun x ↦ (ζ x : TangentBundle I M)))
    (U : Set M) (v : ∀ x : M, TangentSpace I x) :
    (B.typeIIGauge ζ hζ).rep U v = B.rep U v - mlieDerivForm ζ G.clockForm := rfl

end BargmannForm

end FramesAndBargmann

end Papers.arxiv_2402_05105
