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

public import Papers.arxiv_2402_05105.GalileiBargmann
public import Papers.arxiv_2402_05105.InvariantFields
public import Papers.arxiv_2402_05105.Parametrization
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity

import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Galilei Connections, Newton--Coriolis Forms, and Extended Torsion

This module formalizes the foundational connection definitions of Subsection 4.2
(`\label{sec:comp_conn}`, Eq. 4.5) of von Blanckenburg and Schwartz (2025) under standard Lean
axioms:

1. **Galilei connections (`IsGalileiConnection`, Eq. 4.5)**: covariant derivatives `∇` on `TM`
   compatible with the clock one-form `τ` (`∇τ = 0`) and contravariant space metric `h`
   (`∇h = 0`), together with the tensorial covariant-derivative characterization
   `isGalileiConnection_iff_covDeriv_clockForm_spaceMetric_eq_zero`.
2. **Torsion constraint (`IsGalileiConnection.clockForm_torsion_eq_mextDeriv`)**: every Galilei
   connection satisfies `τ(T(X, Y)) = dτ(X, Y)`, so torsion-free Galilei connections exist only
   when `dτ = 0` (`HasAbsoluteTime`).
3. **Associated Riemannian metric and covariant space metric (`timelikeRiemannianMetric`,
   `covariantSpaceMetric`)**: given a smooth unit timelike vector field `v`, the inverse `γ_♭` of
   the Riemannian cometric `γ = h + v ⊗ v` and the unique symmetric tensor `h_♭ = γ_♭ - τ ⊗ τ`
   satisfying `h_♭(v, ·) = 0` and `h_♭(u, h^♯ β) = β(u) - β(v) τ(u)`, together with its covariant
   derivative formula `IsGalileiConnection.mvfderiv_covariantSpaceMetric`.

The Newton--Coriolis two-form (Eqs. 4.6–4.7), `(T, v, Ω)` parametrisation, and extended/mass
torsion (Eq. 4.8) are developed in `NewtonCoriolis.lean`.
-/

public section

noncomputable section

open Bundle Filter Function Module Set TauCeti VectorField
open scoped ContDiff Manifold Topology BigOperators

namespace Papers.arxiv_2402_05105

section GalileiConnectionDef

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Directional covariant derivative `(∇_u α)(Y(x)) = u(α(Y)) - α_x(∇_u Y)` of a `1`-form `α`
evaluated on a vector field `Y` along a tangent vector `u ∈ T_x M`. -/
def covDerivOneForm (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (α : RoughForm I M ℝ 1) (Y : ∀ x : M, TangentSpace I x) (x : M) (u : TangentSpace I x) : ℝ :=
  mvfderiv I (fun y ↦ α y ![Y y]) x u - α x ![cov Y x u]

omit [FiniteDimensional ℝ E] in
theorem covDerivOneForm_def (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (α : RoughForm I M ℝ 1) (Y : ∀ x : M, TangentSpace I x) :
    covDerivOneForm cov α Y =
      fun x u ↦ mvfderiv I (fun y ↦ α y ![Y y]) x u - α x ![cov Y x u] := by rfl

omit [FiniteDimensional ℝ E] in
@[simp]
theorem covDerivOneForm_apply (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (α : RoughForm I M ℝ 1) (Y : ∀ x : M, TangentSpace I x) (x : M) (u : TangentSpace I x) :
    covDerivOneForm cov α Y x u = mvfderiv I (fun y ↦ α y ![Y y]) x u - α x ![cov Y x u] := by rfl

/-- Directional covariant derivative `(∇_u h)(α_x, β_x)` of a contravariant `2`-tensor `h`
evaluated on `1`-forms `α, β` along `u ∈ T_x M`:
`u(h(α, β)) - (∇_u α)(h^♯ β) - (∇_u β)(h^♯ α)`. -/
def covDerivContravariantTwoTensor
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (h : ContravariantTwoTensor I M) (α β : RoughForm I M ℝ 1)
    (x : M) (u : TangentSpace I x) : ℝ :=
  mvfderiv I (fun y ↦ h y (covectorAt α y) (covectorAt β y)) x u -
    covDerivOneForm cov α (fun y ↦ sharpOfTensor h y (covectorAt β y)) x u -
    covDerivOneForm cov β (fun y ↦ sharpOfTensor h y (covectorAt α y)) x u

theorem covDerivContravariantTwoTensor_def
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (h : ContravariantTwoTensor I M) (α β : RoughForm I M ℝ 1) :
    covDerivContravariantTwoTensor cov h α β = fun x u ↦
      mvfderiv I (fun y ↦ h y (covectorAt α y) (covectorAt β y)) x u -
        covDerivOneForm cov α (fun y ↦ sharpOfTensor h y (covectorAt β y)) x u -
        covDerivOneForm cov β (fun y ↦ sharpOfTensor h y (covectorAt α y)) x u := by rfl

@[simp]
theorem covDerivContravariantTwoTensor_apply
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (h : ContravariantTwoTensor I M) (α β : RoughForm I M ℝ 1)
    (x : M) (u : TangentSpace I x) :
    covDerivContravariantTwoTensor cov h α β x u =
      mvfderiv I (fun y ↦ h y (covectorAt α y) (covectorAt β y)) x u -
        covDerivOneForm cov α (fun y ↦ sharpOfTensor h y (covectorAt β y)) x u -
        covDerivOneForm cov β (fun y ↦ sharpOfTensor h y (covectorAt α y)) x u := by rfl

/-- A **Galilei connection** on a Galilei manifold `(M, τ, h)` (Eq. 4.5): a covariant derivative
`∇` on `TM` compatible with the clock `1`-form `τ` (`∇τ = 0`) and contravariant space metric `h`
(`∇h = 0`). -/
structure IsGalileiConnection {r : ℕ∞} {n : ℕ}
    (G : GalileiManifold I M r n)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) : Prop where
  /-- Clock-form compatibility `∇τ = 0`: `u(τ(Y)) = τ(∇_u Y)` for differentiable `Y`. -/
  clockForm_compat : ∀ ⦃x : M⦄ ⦃Y : ∀ y : M, TangentSpace I y⦄,
    MDiffAt (T% Y) x → ∀ u : TangentSpace I x,
      mvfderiv I (fun y ↦ G.clockForm y ![Y y]) x u = G.clockForm x ![cov Y x u]
  /-- Space-metric compatibility `∇h = 0`: `u(h(α, β)) = α(∇_u(h^♯ β)) + β(∇_u(h^♯ α))` for
  differentiable `1`-forms `α, β`. -/
  spaceMetric_compat : ∀ ⦃x : M⦄ ⦃α β : RoughForm I M ℝ 1⦄,
    MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) x →
    MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (β y)) x →
    ∀ u : TangentSpace I x,
      mvfderiv I (fun y ↦ G.spaceMetric y (covectorAt α y) (covectorAt β y)) x u =
        covectorAt α x (cov (fun y ↦ G.sharp y (covectorAt β y)) x u) +
          covectorAt β x (cov (fun y ↦ G.sharp y (covectorAt α y)) x u)

private lemma sharpOfTensor_spaceMetric_eq {r : ℕ∞} {n : ℕ}
    (G : GalileiManifold I M r n) (x : M) (η : TangentSpace I x →L[ℝ] ℝ) :
    sharpOfTensor G.spaceMetric x η = G.sharp x η :=
  sharpOfTensor_ext fun ζ ↦ by rw [apply_sharpOfTensor, G.apply_sharp]

/-- Equivalence between `IsGalileiConnection G cov` and vanishing of the tensorial covariant
derivatives `∇τ = 0` and `∇h = 0` (Eq. 4.5). -/
theorem isGalileiConnection_iff_covDeriv_clockForm_spaceMetric_eq_zero
    {r : ℕ∞} {n : ℕ} (G : GalileiManifold I M r n)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    IsGalileiConnection G cov ↔
      (∀ ⦃x : M⦄ ⦃Y : ∀ y : M, TangentSpace I y⦄,
        MDiffAt (T% Y) x → ∀ u : TangentSpace I x,
          covDerivOneForm cov G.clockForm Y x u = 0) ∧
      (∀ ⦃x : M⦄ ⦃α β : RoughForm I M ℝ 1⦄,
        MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
          (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) x →
        MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
          (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (β y)) x →
        ∀ u : TangentSpace I x,
          covDerivContravariantTwoTensor cov G.spaceMetric α β x u = 0) := by
  have hpair₁ (α β : RoughForm I M ℝ 1) :
      (fun y ↦ α y ![sharpOfTensor G.spaceMetric y (covectorAt β y)]) =
        fun y ↦ G.spaceMetric y (covectorAt α y) (covectorAt β y) := by
    ext y
    rw [← covectorAt_apply, apply_sharpOfTensor, G.spaceMetric_symm]
  have hpair₂ (α β : RoughForm I M ℝ 1) :
      (fun y ↦ β y ![sharpOfTensor G.spaceMetric y (covectorAt α y)]) =
        fun y ↦ G.spaceMetric y (covectorAt α y) (covectorAt β y) := by
    ext y
    rw [← covectorAt_apply, apply_sharpOfTensor]
  have hsharp' (γ : RoughForm I M ℝ 1) :
      (fun y ↦ sharpOfTensor G.spaceMetric y (covectorAt γ y)) =
        fun y ↦ G.sharp y (covectorAt γ y) :=
    funext fun y ↦ sharpOfTensor_spaceMetric_eq G y (covectorAt γ y)
  constructor
  · intro hconn
    refine ⟨fun x Y hY u ↦ ?_, fun x α β hα hβ u ↦ ?_⟩
    · rw [covDerivOneForm_apply, hconn.clockForm_compat hY u, sub_self]
    · rw [covDerivContravariantTwoTensor_apply, covDerivOneForm_apply, covDerivOneForm_apply,
        hpair₁, hpair₂, hsharp' α, hsharp' β, ← covectorAt_apply, ← covectorAt_apply,
        hconn.spaceMetric_compat hα hβ u]
      ring
  · rintro ⟨hτ, hh⟩
    refine ⟨fun x Y hY u ↦ sub_eq_zero.mp (hτ hY u), fun x α β hα hβ u ↦ ?_⟩
    have h0 := hh hα hβ u
    rw [covDerivContravariantTwoTensor_apply, covDerivOneForm_apply, covDerivOneForm_apply,
      hpair₁, hpair₂, hsharp' α, hsharp' β, ← covectorAt_apply, ← covectorAt_apply] at h0
    linarith

namespace IsGalileiConnection

section BasicConsequences

variable {r : ℕ∞} {n : ℕ} {G : GalileiManifold I M r n}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}

/-- If `τ(v) = 1` near `x` and `v` is differentiable at `x`, then `τ(∇_u v) = 0`. -/
theorem clockForm_cov_eq_zero_of_eventually_one (hconn : IsGalileiConnection G cov)
    {v : ∀ y : M, TangentSpace I y} {x : M} (h1 : ∀ᶠ y in 𝓝 x, G.clockForm y ![v y] = 1)
    (hv : MDiffAt (T% v) x) (u : TangentSpace I x) :
    G.clockForm x ![cov v x u] = 0 := by
  rw [← hconn.clockForm_compat hv u]
  have h1' : (fun y ↦ G.clockForm y ![v y]) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := h1
  rw [h1'.mvfderiv_eq, mvfderiv_const (1 : ℝ), zero_apply]

/-- For a unit timelike vector field `v` differentiable at `x`, `τ(∇_u v) = 0`. -/
theorem clockForm_cov_of_isUnitTimelike (hconn : IsGalileiConnection G cov)
    {v : ∀ y : M, TangentSpace I y} (hv_unit : G.IsUnitTimelike v) {x : M}
    (hv : MDiffAt (T% v) x) (u : TangentSpace I x) :
    G.clockForm x ![cov v x u] = 0 :=
  hconn.clockForm_cov_eq_zero_of_eventually_one
    (Filter.Eventually.of_forall fun y ↦ hv_unit y trivial) hv u

/-- For a unit timelike vector field `v` differentiable at `x`, `∇_u v ∈ ker(τ_x)`. -/
theorem cov_mem_ker_of_isUnitTimelike (hconn : IsGalileiConnection G cov)
    {v : ∀ y : M, TangentSpace I y} (hv_unit : G.IsUnitTimelike v) {x : M}
    (hv : MDiffAt (T% v) x) (u : TangentSpace I x) :
    cov v x u ∈ G.clockForm.ker x :=
  RoughForm.mem_ker.mpr (hconn.clockForm_cov_of_isUnitTimelike hv_unit hv u)

/-- If `Z ∈ ker τ` near `x` and `Z` is differentiable at `x`, then `τ(∇_u Z) = 0`. -/
theorem clockForm_cov_eq_zero_of_eventually_mem_ker (hconn : IsGalileiConnection G cov)
    {Z : ∀ y : M, TangentSpace I y} {x : M}
    (hZ0 : ∀ᶠ y in 𝓝 x, Z y ∈ G.clockForm.ker y)
    (hZ : MDiffAt (T% Z) x) (u : TangentSpace I x) :
    G.clockForm x ![cov Z x u] = 0 := by
  rw [← hconn.clockForm_compat hZ u]
  have h0 : (fun y ↦ G.clockForm y ![Z y]) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    hZ0.mono fun y hy ↦ RoughForm.mem_ker.mp hy
  rw [h0.mvfderiv_eq, mvfderiv_const (0 : ℝ), zero_apply]

/-- If `Z ∈ ker τ` everywhere and `Z` is differentiable at `x`, then `∇_u Z ∈ ker(τ_x)`. -/
theorem cov_mem_ker_of_mem_ker (hconn : IsGalileiConnection G cov)
    {Z : ∀ y : M, TangentSpace I y} (hZ0 : ∀ y, Z y ∈ G.clockForm.ker y) {x : M}
    (hZ : MDiffAt (T% Z) x) (u : TangentSpace I x) :
    cov Z x u ∈ G.clockForm.ker x :=
  RoughForm.mem_ker.mpr
    (hconn.clockForm_cov_eq_zero_of_eventually_mem_ker (Filter.Eventually.of_forall hZ0) hZ u)

/-- **Torsion constraint (`clockForm_torsion_apply`)**: for differentiable vector fields `X, Y` at
`x`, any Galilei connection satisfies `τ(T(X, Y)) = dτ(X, Y)`. -/
theorem clockForm_torsion_apply (hconn : IsGalileiConnection G cov)
    {X Y : ∀ y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    G.clockForm x ![cov.torsion x (X x) (Y x)] = mextDeriv G.clockForm x ![X x, Y x] := by
  have hr1 : (1 : WithTop ℕ∞) ≤ r := by
    exact_mod_cast le_trans (by norm_num : (1 : ℕ∞) ≤ 2) G.two_le_reg
  have hτ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (G.clockForm y)) x :=
    (((isSmoothForm_def r _).mp G.clockForm_smooth).of_le hr1).mdifferentiableAt one_ne_zero
  rw [cov.torsion_apply hX hY, ← covectorAt_apply, map_sub, map_sub, covectorAt_apply,
    covectorAt_apply, covectorAt_apply, ← hconn.clockForm_compat hY (X x),
    ← hconn.clockForm_compat hX (Y x), mextDeriv_apply_one hτ hX hY]

/-- **Pointwise torsion constraint (`clockForm_torsion_eq_mextDeriv`)**: at every point `x` and for
all tangent vectors `u, w ∈ T_x M`, `τ_x(T_x(u, w)) = (dτ)_x(u, w)`. -/
theorem clockForm_torsion_eq_mextDeriv (hconn : IsGalileiConnection G cov)
    (x : M) (u w : TangentSpace I x) :
    G.clockForm x ![cov.torsion x u w] = mextDeriv G.clockForm x ![u, w] := by
  have hu := FiberBundle.mdifferentiableAt_extend I E u
  have hw := FiberBundle.mdifferentiableAt_extend I E w
  simpa only [FiberBundle.extend_apply_self] using hconn.clockForm_torsion_apply hu hw

/-- Every Galilei manifold admitting a torsion-free Galilei connection has absolute time
(`dτ = 0`). -/
theorem hasAbsoluteTime_of_torsion_eq_zero (hconn : IsGalileiConnection G cov)
    (hT : cov.torsion = 0) : G.HasAbsoluteTime := by
  rw [GalileiManifold.hasAbsoluteTime_iff]
  ext x v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, ← hconn.clockForm_torsion_eq_mextDeriv x (v 0) (v 1), hT]
  change G.clockForm x ![0] = 0
  rw [← covectorAt_apply, map_zero]

/-- On a Galilei manifold without absolute time (`dτ ≠ 0`), every Galilei connection has
nonvanishing torsion. -/
theorem torsion_ne_zero_of_not_hasAbsoluteTime (hconn : IsGalileiConnection G cov)
    (hnot : ¬ G.HasAbsoluteTime) : cov.torsion ≠ 0 :=
  fun hT ↦ hnot (hconn.hasAbsoluteTime_of_torsion_eq_zero hT)

end BasicConsequences

end IsGalileiConnection

end GalileiConnectionDef

section CovariantSpaceMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

section PointwiseCovariantMetric

variable {r : ℕ∞} {n : ℕ} (G : GalileiManifold I M r n)

/-- Pointwise bilinear form `γ_♭(x) = (h_x + v_x ⊗ v_x)⁻¹` on `T_x M` associated with a unit
timelike tangent vector `v_x` (`τ_x(v_x) = 1`). -/
def timelikeMetricAt {x : M} {vx : TangentSpace I x} (hvx : G.clockForm x ![vx] = 1) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  ((G.timelikeSharpEquiv hvx).symm : TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ))

@[simp]
theorem timelikeMetricAt_apply {x : M} {vx : TangentSpace I x} (hvx : G.clockForm x ![vx] = 1)
    (u w : TangentSpace I x) :
    timelikeMetricAt G hvx u w = (G.timelikeSharpEquiv hvx).symm u w := by rfl

theorem timelikeMetricAt_symm {x : M} {vx : TangentSpace I x} (hvx : G.clockForm x ![vx] = 1)
    (u w : TangentSpace I x) :
    timelikeMetricAt G hvx u w = timelikeMetricAt G hvx w u := by
  set α := (G.timelikeSharpEquiv hvx).symm u
  set β := (G.timelikeSharpEquiv hvx).symm w
  have hu : G.sharp x α + α vx • vx = u := (G.timelikeSharpEquiv hvx).apply_symm_apply u
  have hw : G.sharp x β + β vx • vx = w := (G.timelikeSharpEquiv hvx).apply_symm_apply w
  rw [timelikeMetricAt_apply, timelikeMetricAt_apply]
  change α w = β u
  rw [← hu, ← hw, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, G.apply_sharp,
    G.apply_sharp, G.spaceMetric_symm x β α, mul_comm (β vx) (α vx)]

theorem timelikeMetricAt_timelike_left {x : M} {vx : TangentSpace I x}
    (hvx : G.clockForm x ![vx] = 1) (w : TangentSpace I x) :
    timelikeMetricAt G hvx vx w = G.clockForm x ![w] := by
  have heq : G.timelikeSharpEquiv hvx (covectorAt G.clockForm x) = vx := by
    rw [GalileiManifold.timelikeSharpEquiv_apply, G.sharp_covectorAt_clockForm, covectorAt_apply,
      hvx, zero_add, one_smul]
  have hsymm : (G.timelikeSharpEquiv hvx).symm vx = covectorAt G.clockForm x :=
    (G.timelikeSharpEquiv hvx).symm_apply_eq.mpr heq.symm
  rw [timelikeMetricAt_apply, hsymm, covectorAt_apply]

theorem timelikeMetricAt_timelike_right {x : M} {vx : TangentSpace I x}
    (hvx : G.clockForm x ![vx] = 1) (u : TangentSpace I x) :
    timelikeMetricAt G hvx u vx = G.clockForm x ![u] := by
  rw [timelikeMetricAt_symm, timelikeMetricAt_timelike_left]

theorem timelikeMetricAt_sharp_right {x : M} {vx : TangentSpace I x}
    (hvx : G.clockForm x ![vx] = 1) (u : TangentSpace I x) (β : TangentSpace I x →L[ℝ] ℝ) :
    timelikeMetricAt G hvx u (G.sharp x β) = β u - β vx * G.clockForm x ![u] := by
  rw [timelikeMetricAt_symm]
  have heq : G.timelikeSharpEquiv hvx (β - β vx • covectorAt G.clockForm x) = G.sharp x β := by
    rw [GalileiManifold.timelikeSharpEquiv_apply, G.sharp_sub, G.sharp_smul,
      G.sharp_covectorAt_clockForm, smul_zero, sub_zero, sub_apply, smul_apply, smul_eq_mul,
      covectorAt_apply, hvx, mul_one, sub_self, zero_smul, add_zero]
  have hsymm : (G.timelikeSharpEquiv hvx).symm (G.sharp x β) =
      β - β vx • covectorAt G.clockForm x :=
    (G.timelikeSharpEquiv hvx).symm_apply_eq.mpr heq.symm
  rw [timelikeMetricAt_apply, hsymm, sub_apply, smul_apply, smul_eq_mul, covectorAt_apply]

/-- Pointwise covariant space metric `h_♭(x) = γ_♭(x) - τ_x ⊗ τ_x` associated with a unit timelike
tangent vector `v_x` (`τ_x(v_x) = 1`). -/
def covariantSpaceMetricAt {x : M} {vx : TangentSpace I x} (hvx : G.clockForm x ![vx] = 1) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  timelikeMetricAt G hvx - (covectorAt G.clockForm x).smulRight (covectorAt G.clockForm x)

@[simp]
theorem covariantSpaceMetricAt_apply {x : M} {vx : TangentSpace I x}
    (hvx : G.clockForm x ![vx] = 1) (u w : TangentSpace I x) :
    covariantSpaceMetricAt G hvx u w =
      timelikeMetricAt G hvx u w - G.clockForm x ![u] * G.clockForm x ![w] := by
  simp [covariantSpaceMetricAt]

theorem covariantSpaceMetricAt_symm {x : M} {vx : TangentSpace I x}
    (hvx : G.clockForm x ![vx] = 1) (u w : TangentSpace I x) :
    covariantSpaceMetricAt G hvx u w = covariantSpaceMetricAt G hvx w u := by
  rw [covariantSpaceMetricAt_apply, covariantSpaceMetricAt_apply, timelikeMetricAt_symm, mul_comm]

theorem covariantSpaceMetricAt_timelike_right {x : M} {vx : TangentSpace I x}
    (hvx : G.clockForm x ![vx] = 1) (u : TangentSpace I x) :
    covariantSpaceMetricAt G hvx u vx = 0 := by
  rw [covariantSpaceMetricAt_apply, timelikeMetricAt_timelike_right, hvx, mul_one, sub_self]

theorem covariantSpaceMetricAt_timelike_left {x : M} {vx : TangentSpace I x}
    (hvx : G.clockForm x ![vx] = 1) (w : TangentSpace I x) :
    covariantSpaceMetricAt G hvx vx w = 0 := by
  rw [covariantSpaceMetricAt_symm, covariantSpaceMetricAt_timelike_right]

theorem covariantSpaceMetricAt_sharp {x : M} {vx : TangentSpace I x}
    (hvx : G.clockForm x ![vx] = 1) (u : TangentSpace I x) (β : TangentSpace I x →L[ℝ] ℝ) :
    covariantSpaceMetricAt G hvx u (G.sharp x β) = β u - β vx * G.clockForm x ![u] := by
  rw [covariantSpaceMetricAt_apply, timelikeMetricAt_sharp_right, G.clockForm_sharp, mul_zero,
    sub_zero]

end PointwiseCovariantMetric

section SmoothTimelikeMetric

variable [T2Space M] {n : ℕ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
private lemma contMDiff_trivial_section {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun x : M ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) x (f x)) := by
  intro x₀
  rw [contMDiffAt_section_iff]
  simpa [Bundle.Trivial.eq_trivialization M ℝ (trivializationAt ℝ (Trivial M ℝ) x₀)] using hf x₀

private lemma contMDiff_covectorAt_of_isSmoothForm {φ : RoughForm I M ℝ 1}
    (hφ : IsSmoothForm I (⊤ : ℕ∞) φ) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
        (covectorAt φ x)) := by
  rw [Manifold.contMDiff_hom_iff]
  intro u hu
  exact contMDiff_trivial_section
    (contMDiffOn_univ.mp (contMDiffOn_eval_oneForm (r := ⊤) isOpen_univ
      (((isSmoothForm_def (⊤ : ℕ∞) φ).mp hφ).contMDiffOn) hu.contMDiffOn))

/-- The smooth Riemannian metric `γ_♭` on `TM` inverse to `γ = h + v ⊗ v` for a smooth unit
timelike vector field `v`. -/
def timelikeRiemannianMetric (G : GalileiManifold I M ⊤ n) {v : ∀ x : M, TangentSpace I x}
    (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v)) :
    Manifold.ContMDiffNondegenerateMetric (I := I) (M := M) where
  toContMDiffSection :=
    { toFun := fun x ↦ timelikeMetricAt G (hv x trivial)
      contMDiff_toFun := by
        rw [Manifold.contMDiff_hom_iff]
        intro u hu
        have hγs : IsContMDiffContravariantTwoTensor I ⊤ (cometricOfSpaceMetric G v) :=
          isContMDiffOn_cometricAdd G.spaceMetric_smooth
            (isContMDiffOn_rankOneTensor isOpen_univ hvs.contMDiffOn)
        have hγr : IsRiemannianCometricOn (cometricOfSpaceMetric G v) univ :=
          isRiemannianCometric_cometricOfSpaceMetric G hv
        have hflat_sm : IsSmoothForm I (⊤ : ℕ∞) (cometricFlat (cometricOfSpaceMetric G v) u) :=
          (isSmoothForm_def (⊤ : ℕ∞) _).mpr
            (contMDiffOn_univ.mp (isContMDiffOn_cometricFlat isOpen_univ hγs hγr hu.contMDiffOn))
        refine (contMDiff_covectorAt_of_isSmoothForm hflat_sm).congr fun x ↦ ?_
        change TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
            (timelikeMetricAt G (hv x trivial) (u x)) =
          TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
            (covectorAt (cometricFlat (cometricOfSpaceMetric G v) u) x)
        congr 1
        apply cometricFlat_unique hγr u trivial
        intro β
        set α := (G.timelikeSharpEquiv (hv x trivial)).symm (u x)
        have hu_eq : G.sharp x α + α (v x) • v x = u x :=
          (G.timelikeSharpEquiv (hv x trivial)).apply_symm_apply (u x)
        change G.spaceMetric x α β + α (v x) * β (v x) = β (u x)
        rw [← G.apply_sharp, ← hu_eq, map_add, map_smul, smul_eq_mul] }
  symm x := ⟨fun u w ↦ timelikeMetricAt_symm G (hv x trivial) u w⟩
  nondegenerate x :=
    ⟨fun u hu ↦ by
      have h0 : (G.timelikeSharpEquiv (hv x trivial)).symm u = 0 :=
        ContinuousLinearMap.ext fun w ↦ hu w
      exact (G.timelikeSharpEquiv (hv x trivial)).symm.injective
        (h0.trans (map_zero _).symm),
     fun w hw ↦ by
      have h0 : (G.timelikeSharpEquiv (hv x trivial)).symm w = 0 :=
        ContinuousLinearMap.ext fun u ↦ by
          rw [← timelikeMetricAt_apply, timelikeMetricAt_symm]; exact hw u
      exact (G.timelikeSharpEquiv (hv x trivial)).symm.injective
        (h0.trans (map_zero _).symm)⟩

@[simp]
theorem timelikeRiemannianMetric_apply (G : GalileiManifold I M ⊤ n)
    {v : ∀ x : M, TangentSpace I x} (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    (x : M) (u w : TangentSpace I x) :
    timelikeRiemannianMetric G hv hvs x u w =
      timelikeMetricAt G (hv x trivial) u w := by rfl

theorem timelikeRiemannianMetric_sharp_apply (G : GalileiManifold I M ⊤ n)
    {v : ∀ x : M, TangentSpace I x} (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v)) (x : M)
    (α : TangentSpace I x →L[ℝ] ℝ) :
    (timelikeRiemannianMetric G hv hvs).sharp x α.toLinearMap =
      G.sharp x α + α (v x) • v x := by
  rw [eq_comm, Manifold.ContMDiffNondegenerateMetric.eq_sharp_iff]
  intro w
  rw [timelikeRiemannianMetric_apply, timelikeMetricAt_apply]
  change (G.timelikeSharpEquiv (hv x trivial)).symm
      (G.timelikeSharpEquiv (hv x trivial) α) w = α w
  rw [(G.timelikeSharpEquiv (hv x trivial)).symm_apply_apply]

theorem timelikeRiemannianMetric_timelike_left (G : GalileiManifold I M ⊤ n)
    {v : ∀ x : M, TangentSpace I x} (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    (x : M) (w : TangentSpace I x) :
    timelikeRiemannianMetric G hv hvs x (v x) w = G.clockForm x ![w] :=
  timelikeMetricAt_timelike_left G (hv x trivial) w

theorem timelikeRiemannianMetric_timelike_right (G : GalileiManifold I M ⊤ n)
    {v : ∀ x : M, TangentSpace I x} (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    (x : M) (u : TangentSpace I x) :
    timelikeRiemannianMetric G hv hvs x u (v x) = G.clockForm x ![u] :=
  timelikeMetricAt_timelike_right G (hv x trivial) u

theorem timelikeRiemannianMetric_sharp_spaceMetric (G : GalileiManifold I M ⊤ n)
    {v : ∀ x : M, TangentSpace I x} (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v)) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) :
    timelikeRiemannianMetric G hv hvs x (G.sharp x α) (G.sharp x β) =
      G.spaceMetric x α β := by
  rw [timelikeRiemannianMetric_apply, timelikeMetricAt_sharp_right, G.clockForm_sharp, mul_zero,
    sub_zero, G.apply_sharp, G.spaceMetric_symm]

/-- **Covariant space metric (`covariantSpaceMetric`)**: the smooth symmetric covariant `2`-tensor
field `h_♭` associated with a smooth unit timelike vector field `v`, uniquely characterized by
`h_♭(u, w) = h_♭(w, u)`, `h_♭(u, v) = 0`, and `h_♭(u, h^♯ β) = β(u) - β(v) τ(u)`. -/
def covariantSpaceMetric (G : GalileiManifold I M ⊤ n) {v : ∀ x : M, TangentSpace I x}
    (hv : G.IsUnitTimelike v) (_hvs : CMDiff ∞ (T% v)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  covariantSpaceMetricAt G (hv x trivial)

omit [T2Space M] in
theorem covariantSpaceMetric_def (G : GalileiManifold I M ⊤ n) {v : ∀ x : M, TangentSpace I x}
    (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v)) (x : M) :
    covariantSpaceMetric G hv hvs x = covariantSpaceMetricAt G (hv x trivial) := by rfl

@[simp]
theorem covariantSpaceMetric_apply (G : GalileiManifold I M ⊤ n) {v : ∀ x : M, TangentSpace I x}
    (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v)) (x : M) (u w : TangentSpace I x) :
    covariantSpaceMetric G hv hvs x u w =
      timelikeRiemannianMetric G hv hvs x u w -
        G.clockForm x ![u] * G.clockForm x ![w] :=
  covariantSpaceMetricAt_apply G (hv x trivial) u w

omit [T2Space M] in
theorem covariantSpaceMetric_symm (G : GalileiManifold I M ⊤ n) {v : ∀ x : M, TangentSpace I x}
    (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v)) (x : M) (u w : TangentSpace I x) :
    covariantSpaceMetric G hv hvs x u w = covariantSpaceMetric G hv hvs x w u :=
  covariantSpaceMetricAt_symm G (hv x trivial) u w

omit [T2Space M] in
@[simp]
theorem covariantSpaceMetric_timelike_right (G : GalileiManifold I M ⊤ n)
    {v : ∀ x : M, TangentSpace I x} (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    (x : M) (u : TangentSpace I x) :
    covariantSpaceMetric G hv hvs x u (v x) = 0 :=
  covariantSpaceMetricAt_timelike_right G (hv x trivial) u

omit [T2Space M] in
@[simp]
theorem covariantSpaceMetric_timelike_left (G : GalileiManifold I M ⊤ n)
    {v : ∀ x : M, TangentSpace I x} (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    (x : M) (w : TangentSpace I x) :
    covariantSpaceMetric G hv hvs x (v x) w = 0 :=
  covariantSpaceMetricAt_timelike_left G (hv x trivial) w

omit [T2Space M] in
theorem covariantSpaceMetric_sharp (G : GalileiManifold I M ⊤ n) {v : ∀ x : M, TangentSpace I x}
    (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v)) (x : M)
    (u : TangentSpace I x) (β : TangentSpace I x →L[ℝ] ℝ) :
    covariantSpaceMetric G hv hvs x u (G.sharp x β) =
      β u - β (v x) * G.clockForm x ![u] :=
  covariantSpaceMetricAt_sharp G (hv x trivial) u β

omit [T2Space M] in
/-- **Uniqueness of the covariant space metric (`covariantSpaceMetric_unique`, lines 932–934)**:
any bilinear form `B` on `T_x M` satisfying `B(u, v_x) = 0` and
`B(u, h_x^♯ β) = β(u) - β(v_x) τ_x(u)` coincides with `covariantSpaceMetric G hv hvs x`. -/
theorem covariantSpaceMetric_unique (G : GalileiManifold I M ⊤ n) {v : ∀ x : M, TangentSpace I x}
    (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v)) (x : M)
    (B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hBv : ∀ u, B u (v x) = 0)
    (hBsharp : ∀ u (β : TangentSpace I x →L[ℝ] ℝ),
      B u (G.sharp x β) = β u - β (v x) * G.clockForm x ![u]) :
    B = covariantSpaceMetric G hv hvs x := by
  ext u w
  have hw_ker : w - G.clockForm x ![w] • v x ∈ G.clockForm.ker x := by
    rw [RoughForm.mem_ker, ← covectorAt_apply, map_sub, map_smul, smul_eq_mul, covectorAt_apply,
      covectorAt_apply, hv x trivial, mul_one, sub_self]
  rw [← G.range_sharp_eq_ker x] at hw_ker
  obtain ⟨β, hβ⟩ := hw_ker
  have hw_eq : w = G.clockForm x ![w] • v x + G.sharp x β := by
    change G.sharp x β = w - G.clockForm x ![w] • v x at hβ
    rw [hβ]; abel
  rw [hw_eq, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hBv u,
    covariantSpaceMetric_timelike_right, hBsharp u β, covariantSpaceMetric_sharp]

/-- Smoothness of `covariantSpaceMetric G hv hvs` as a section of the bilinear-form bundle. -/
theorem contMDiff_covariantSpaceMetric (G : GalileiManifold I M ⊤ n)
    {v : ∀ x : M, TangentSpace I x} (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        x (covariantSpaceMetric G hv hvs x)) := by
  rw [Manifold.contMDiff_hom_iff]
  intro u hu
  rw [Manifold.contMDiff_hom_iff]
  intro w hw
  have hg := ((Manifold.contMDiff_hom_iff _).mp
    ((Manifold.contMDiff_hom_iff _).mp (timelikeRiemannianMetric G hv hvs).contMDiff u hu)) w hw
  have hτu : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ G.clockForm x ![u x]) := by
    simpa only [covectorAt_apply] using contMDiffOn_univ.mp
      (contMDiffOn_eval_oneForm (r := ⊤) isOpen_univ
        (((isSmoothForm_def (⊤ : ℕ∞) _).mp G.clockForm_smooth).contMDiffOn) hu.contMDiffOn)
  have hτw : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ G.clockForm x ![w x]) := by
    simpa only [covectorAt_apply] using contMDiffOn_univ.mp
      (contMDiffOn_eval_oneForm (r := ⊤) isOpen_univ
        (((isSmoothForm_def (⊤ : ℕ∞) _).mp G.clockForm_smooth).contMDiffOn) hw.contMDiffOn)
  have hprod : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun x : M ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) x
        (G.clockForm x ![u x] * G.clockForm x ![w x])) :=
    contMDiff_trivial_section (hτu.smul hτw)
  refine (hg.sub_section hprod).congr fun x ↦ ?_
  refine TotalSpace.ext rfl ?_
  dsimp only [TotalSpace.mk']
  exact (covariantSpaceMetric_apply G hv hvs x (u x) (w x)).symm ▸ (by simp)

/-- **Directional derivative of the covariant space metric (`mvfderiv_covariantSpaceMetric`)**:
for any Galilei connection `cov` on `G` and differentiable vector fields `Y, Z` at `x`,
`u(h_♭(Y, Z)) = h_♭(∇_u Y, Z) + h_♭(Y, ∇_u Z) - τ(Y) h_♭(∇_u v, Z) - τ(Z) h_♭(∇_u v, Y)`. -/
theorem IsGalileiConnection.mvfderiv_covariantSpaceMetric
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {G : GalileiManifold I M ⊤ n} (hconn : IsGalileiConnection G cov)
    {v : ∀ y : M, TangentSpace I y} (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    {Y Z : ∀ y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ covariantSpaceMetric G hv hvs y (Y y) (Z y)) x u =
      covariantSpaceMetric G hv hvs x (cov Y x u) (Z x) +
        covariantSpaceMetric G hv hvs x (Y x) (cov Z x u) -
        G.clockForm x ![Y x] * covariantSpaceMetric G hv hvs x (cov v x u) (Z x) -
        G.clockForm x ![Z x] * covariantSpaceMetric G hv hvs x (cov v x u) (Y x) := by
  let g := timelikeRiemannianMetric G hv hvs
  let α : RoughForm I M ℝ 1 := fun y ↦ ofCovectorAt (g y (Y y))
  let β : RoughForm I M ℝ 1 := fun y ↦ ofCovectorAt (g y (Z y))
  have hform_md {W : ∀ y : M, TangentSpace I y} (hW : MDiffAt (T% W) x) :
      MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (ofCovectorAt (g y (W y)))) x := by
    let L : (E →L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) :=
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
        (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
    have hgW : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y
          (g y (W y))) x :=
      (g.contMDiff.mdifferentiable (by simp) x).clm_bundle_apply hW
    have hcoord := ((mdifferentiableAt_hom_bundle _).mp hgW).2
    rw [mdifferentiableAt_section]
    let eT := trivializationAt E (TangentSpace I) x
    refine (L.differentiableAt.mdifferentiableAt.comp x hcoord).congr_of_eventuallyEq ?_
    filter_upwards [eT.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I) x)]
      with y _
    simp only [L, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      FiberBundle.trivializationAt_continuousAlternatingMap_apply,
      ContinuousAlternatingMap.inCoordinates,
      Bundle.Trivial.eq_trivialization M ℝ (trivializationAt ℝ (Trivial M ℝ) x),
      Bundle.Trivial.continuousLinearMapAt_trivialization,
      ContinuousLinearMap.id_compContinuousAlternatingMap,
      ContinuousLinearMap.inCoordinates]
    ext w
    have hw : w = ![w 0] := by ext i; fin_cases i; rfl
    rw [hw]
    rfl
  have hsharp_g (W : ∀ y : M, TangentSpace I y) (y : M) :
      G.sharp y (g y (W y)) = W y - G.clockForm y ![W y] • v y := by
    have heq : (G.timelikeSharpEquiv (hv y trivial)) (g y (W y)) = W y :=
      (G.timelikeSharpEquiv (hv y trivial)).apply_symm_apply (W y)
    rw [GalileiManifold.timelikeSharpEquiv_apply] at heq
    have hgv : g y (W y) (v y) = G.clockForm y ![W y] :=
      timelikeRiemannianMetric_timelike_right G hv hvs y (W y)
    rw [hgv] at heq
    exact eq_sub_of_add_eq heq
  have hcov_α (y : M) : covectorAt α y = g y (Y y) := by
    ext w; rw [covectorAt_apply]; rfl
  have hcov_β (y : M) : covectorAt β y = g y (Z y) := by
    ext w; rw [covectorAt_apply]; rfl
  have hpair : (fun y ↦ G.spaceMetric y (covectorAt α y) (covectorAt β y)) =
      fun y ↦ covariantSpaceMetric G hv hvs y (Y y) (Z y) := by
    ext y
    rw [hcov_α, hcov_β,
      ← timelikeRiemannianMetric_sharp_spaceMetric G hv hvs, hsharp_g Y y, hsharp_g Z y]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
      timelikeRiemannianMetric_timelike_left, timelikeRiemannianMetric_timelike_right,
      hv y trivial, mul_one, covariantSpaceMetric_apply]
    ring
  have hcompat := hconn.spaceMetric_compat (hform_md hY) (hform_md hZ) u
  have hsharp_α' : (fun y ↦ G.sharp y (covectorAt α y)) =
      fun y ↦ Y y - G.clockForm y ![Y y] • v y :=
    funext fun y ↦ by rw [hcov_α, hsharp_g Y y]
  have hsharp_β' : (fun y ↦ G.sharp y (covectorAt β y)) =
      fun y ↦ Z y - G.clockForm y ![Z y] • v y :=
    funext fun y ↦ by rw [hcov_β, hsharp_g Z y]
  have hfunc_md {W : ∀ y : M, TangentSpace I y} (hW : MDiffAt (T% W) x) :
      MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y : M ↦ (G.clockForm y ![W y] : ℝ)) x := by
    have hcov_md : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y
          (covectorAt G.clockForm y)) x :=
      (contMDiff_covectorAt_of_isSmoothForm G.clockForm_smooth).mdifferentiable (by simp) x
    have happ := hcov_md.clm_bundle_apply hW
    rw [mdifferentiableAt_section] at happ
    simpa [Bundle.Trivial.eq_trivialization M ℝ (trivializationAt ℝ (Trivial M ℝ) x),
      covectorAt_apply] using happ
  have hv_md : MDiffAt (T% v) x := hvs.mdifferentiable (by simp) x
  have hcov_sub {W : ∀ y : M, TangentSpace I y} (hW : MDiffAt (T% W) x) :
      cov (fun y ↦ W y - G.clockForm y ![W y] • v y) x u =
        cov W x u - G.clockForm x ![W x] • cov v x u -
          G.clockForm x ![cov W x u] • v x := by
    have hsmul_md : MDiffAt (T% ((fun y : M ↦ (G.clockForm y ![W y] : ℝ)) • v)) x :=
      (hfunc_md hW).smul_section hv_md
    have hsub := cov.isCovariantDerivativeOnUniv.sub hW hsmul_md
    have h1 := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L u) hsub
    rw [sub_apply,
      cov.covariantDerivative_smul_section_apply (hfunc_md hW) hv_md u,
      hconn.clockForm_compat hW u] at h1
    exact h1.trans (by abel)
  rw [hpair] at hcompat
  rw [hcompat, hsharp_α', hsharp_β', hcov_α, hcov_β, hcov_sub hZ, hcov_sub hY]
  have hv0 : G.clockForm x ![cov v x u] = 0 :=
    hconn.clockForm_cov_of_isUnitTimelike hv hv_md u
  have heval :
      g x (Y x) (cov Z x u - G.clockForm x ![Z x] • cov v x u -
          G.clockForm x ![cov Z x u] • v x) =
        covariantSpaceMetric G hv hvs x (Y x) (cov Z x u) -
          G.clockForm x ![Z x] * covariantSpaceMetric G hv hvs x (Y x) (cov v x u) := by
    dsimp only [g]
    simp only [map_sub, map_smul, smul_eq_mul, timelikeRiemannianMetric_timelike_right,
      covariantSpaceMetric_apply, hv0, mul_zero, sub_zero]
    ring
  have heval' :
      g x (Z x) (cov Y x u - G.clockForm x ![Y x] • cov v x u -
          G.clockForm x ![cov Y x u] • v x) =
        covariantSpaceMetric G hv hvs x (Z x) (cov Y x u) -
          G.clockForm x ![Y x] * covariantSpaceMetric G hv hvs x (Z x) (cov v x u) := by
    dsimp only [g]
    simp only [map_sub, map_smul, smul_eq_mul, timelikeRiemannianMetric_timelike_right,
      covariantSpaceMetric_apply, hv0, mul_zero, sub_zero]
    ring
  rw [heval, heval',
    covariantSpaceMetric_symm G hv hvs x (Z x) (cov Y x u),
    covariantSpaceMetric_symm G hv hvs x (Y x) (cov v x u),
    covariantSpaceMetric_symm G hv hvs x (Z x) (cov v x u)]
  ring

/-- When `Y` and `Z` are spacelike (`Y, Z ∈ ker τ`), `h_♭` differentiates by the standard metric
compatibility rule `u(h_♭(Y, Z)) = h_♭(∇_u Y, Z) + h_♭(Y, ∇_u Z)`. -/
theorem IsGalileiConnection.mvfderiv_covariantSpaceMetric_of_mem_ker
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {G : GalileiManifold I M ⊤ n} (hconn : IsGalileiConnection G cov)
    {v : ∀ y : M, TangentSpace I y} (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    {Y Z : ∀ y : M, TangentSpace I y} {x : M}
    (hY0 : Y x ∈ G.clockForm.ker x) (hZ0 : Z x ∈ G.clockForm.ker x)
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ covariantSpaceMetric G hv hvs y (Y y) (Z y)) x u =
      covariantSpaceMetric G hv hvs x (cov Y x u) (Z x) +
        covariantSpaceMetric G hv hvs x (Y x) (cov Z x u) := by
  rw [hconn.mvfderiv_covariantSpaceMetric hv hvs hY hZ u, RoughForm.mem_ker.mp hY0,
    RoughForm.mem_ker.mp hZ0, zero_mul, zero_mul, sub_zero, sub_zero]

end SmoothTimelikeMetric

end CovariantSpaceMetric

end Papers.arxiv_2402_05105
