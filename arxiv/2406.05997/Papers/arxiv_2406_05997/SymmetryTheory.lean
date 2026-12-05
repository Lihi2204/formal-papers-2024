module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiki Jikumaru, "Symmetries in the linear
   theory of the deformation of thin shells", arXiv:2406.05997 (v2),
   https://arxiv.org/abs/2406.05997. Original paper copyright (c) 2024 Yoshiki Jikumaru, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import PaperLib.Geometry.MinimalSurface.MinimalGraph

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Symmetries of Integrable Evolution Equations and Solitonic Surface PDEs

Formalizes under standard Lean axioms the directional Fréchet (Gâteaux) derivative and symmetry
framework for nonlinear evolution equations and stationary two-dimensional geometric PDEs, together
with the three classical solitonic Gauss-equation PDEs (Liouville, elliptic sinh-Gordon, and
hyperbolic sine-Gordon), their Fréchet linearizations, and explicit infinite-dimensional symmetry
families on their canonical geometric base solutions.

## Main declarations

- `frechetDirDeriv`, `SolvesEvolutionOn`, `SolvesLinearizedEvolutionOn`,
  `hasDerivAt_perturbedEvolutionResidual_zero_iff`, `IsExactlySolvableEvolutionOn`: directional
  Fréchet derivative `K'(u)[S] = ∂/∂ε K(u + ε S)|_{ε=0}` via `lineDeriv`, nonlinear and linearized
  evolution equations, first-order perturbation invariance characterization, exact solvability on a
  space-time domain, and an explicit linear-transport witness (`linearTransportOp`,
  `linearTransportWave`, `isExactlySolvableEvolutionOn_linearTransportOp`).
- `IsPDESolutionOn`, `IsPDESymmetryOn`, `HasInfinitelyManyPDESymmetriesOn`: stationary planar PDE
  solutions, first-order directional PDE symmetries, vector-space closure (`0`, `-`, `•`, and
  additive linearizations), linear perturbation formulas and `HasLineDerivAt` rules for
  `MinimalSurface.partialX`, `partialY`, `partialXX`, `partialYY`, `partialXY`.
- `liouvilleOp`, `liouvilleLinearizedOp`, `catenoidConformalFactor`, `catenoidSymmetryMode`:
  Liouville equation `u_{xx} + u_{yy} = e^{-2u}`, its Schrödinger-type linearization
  `S_{xx} + S_{yy} + 2 e^{-2u} S = 0`, and the infinite Pöschl–Teller Darboux symmetry family of
  the catenoid conformal factor `u(x, y) = log(cosh x)`.
- `ellipticSinhGordonOp`, `ellipticSinhGordonLinearizedOp`, `cmcCylinderSymmetryMode`:
  elliptic sinh-Gordon equation `u_{xx} + u_{yy} + 4 H^2 sinh u cosh u = 0`, its linearization
  `S_{xx} + S_{yy} + 4 H^2 cosh(2u) S = 0`, and the infinite symmetry family of the CMC cylinder
  conformal factor `u = 0`.
- `sineGordonOp`, `sineGordonLinearizedOp`, `pseudosphereDomain`, `pseudosphereAngle`,
  `pseudosphereSymmetryMode`: hyperbolic sine-Gordon equation
  `u_{xx} - u_{yy} = ρ^{-2} sin u cos u`, its linearization `S_{xx} - S_{yy} = ρ^{-2} cos(2u) S`,
  and the infinite Bäcklund-linearized symmetry family of Beltrami's pseudosphere profile
  `u(x, y) = arccos(tanh(x / ρ))` on `{x ∈ ℝ² | 0 < x₀}`.

## Source correspondence

Corresponds to `arXiv:2406.05997v2` (`main_2nd.tex`):
- Section 3 (`\label{sec:symmetries}`, lines 193–217, eqs. `\eqref{eq:non-linear}`,
  `\eqref{eq:linearized}`, and eq. (11)): `frechetDirDeriv`, `SolvesEvolutionOn`,
  `SolvesLinearizedEvolutionOn`, `hasDerivAt_perturbedEvolutionResidual_zero_iff`,
  `IsExactlySolvableEvolutionOn`.
- Section 7, Example 7.2 (lines 645–662, eqs. (57)–(58)): `liouvilleOp`, `liouvilleLinearizedOp`,
  `hasLineDerivAt_liouvilleOp`, `isPDESymmetryOn_liouvilleOp_iff`, `catenoidConformalFactor`,
  `catenoidSymmetryMode`, `hasInfinitelyManyPDESymmetriesOn_catenoidConformalFactor`.
- Section 7, Example 7.3 (lines 677–693, eqs. (62)–(63)): `ellipticSinhGordonOp`,
  `ellipticSinhGordonLinearizedOp`, `hasLineDerivAt_ellipticSinhGordonOp`,
  `isPDESymmetryOn_ellipticSinhGordonOp_iff`, `cmcCylinderSymmetryMode`,
  `hasInfinitelyManyPDESymmetriesOn_ellipticSinhGordonOp_zero`.
- Section 7, Example 7.4 (lines 702–719, eqs. (66)–(67)): `sineGordonOp`,
  `sineGordonLinearizedOp`, `hasLineDerivAt_sineGordonOp`, `isPDESymmetryOn_sineGordonOp_iff`,
  `pseudosphereDomain`, `pseudosphereAngle`, `pseudosphereSymmetryMode`,
  `hasInfinitelyManyPDESymmetriesOn_pseudosphereAngle`.

## Formalization Notes

None.
-/

public section

open scoped ContDiff Topology

namespace Papers.arxiv_2406_05997

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Directional Fréchet derivatives, evolution equations, and exact solvability -/

/-- Pointwise directional Fréchet (Gâteaux) derivative `K'(u)[S](x) = d/dε K(u + ε S)(x)|_{ε = 0}`
of an operator `K : (X → ℝ) → (X → ℝ)` at `u` along `S`, defined via `lineDeriv`. -/
noncomputable def frechetDirDeriv {X : Type*} (K : (X → ℝ) → (X → ℝ)) (u S : X → ℝ)
    (x : X) : ℝ :=
  lineDeriv ℝ (fun v ↦ K v x) u S
/-- Unfolding identity for `frechetDirDeriv`. -/
theorem frechetDirDeriv_def {X : Type*} (K : (X → ℝ) → (X → ℝ)) (u S : X → ℝ) (x : X) :
    frechetDirDeriv K u S x = lineDeriv ℝ (fun v ↦ K v x) u S := by rfl
/-- Characterization of `frechetDirDeriv` as the one-dimensional `ε`-derivative at `ε = 0`. -/
theorem frechetDirDeriv_eq_deriv {X : Type*} (K : (X → ℝ) → (X → ℝ)) (u S : X → ℝ) (x : X) :
    frechetDirDeriv K u S x = deriv (fun ε : ℝ ↦ K (u + ε • S) x) 0 := by rfl
/-- Evaluating `frechetDirDeriv` from a `HasLineDerivAt` witness. -/
theorem frechetDirDeriv_eq_of_hasLineDerivAt {X : Type*} {K : (X → ℝ) → (X → ℝ)} {u S : X → ℝ}
    {x : X} {val : ℝ} (h : HasLineDerivAt ℝ (fun v ↦ K v x) val u S) :
    frechetDirDeriv K u S x = val :=
  h.lineDeriv
/-- `frechetDirDeriv` vanishes along the zero perturbation `S = 0`. -/
@[simp, grind =] theorem frechetDirDeriv_zero_right {X : Type*} (K : (X → ℝ) → (X → ℝ))
    (u : X → ℝ) (x : X) : frechetDirDeriv K u 0 x = 0 :=
  lineDeriv_zero
/-- `frechetDirDeriv` is homogeneous of degree `1` in the perturbation direction `S`. -/
@[simp, grind =] theorem frechetDirDeriv_smul_right {X : Type*} (K : (X → ℝ) → (X → ℝ))
    (u S : X → ℝ) (c : ℝ) (x : X) :
    frechetDirDeriv K u (c • S) x = c * frechetDirDeriv K u S x := by
  simpa only [frechetDirDeriv_def, smul_eq_mul] using
    (lineDeriv_smul (𝕜 := ℝ) (f := fun v ↦ K v x) (x := u) (v := S) (c := c))
/-- `frechetDirDeriv` commutes with negation of the perturbation direction `S`. -/
@[simp, grind =] theorem frechetDirDeriv_neg_right {X : Type*} (K : (X → ℝ) → (X → ℝ))
    (u S : X → ℝ) (x : X) : frechetDirDeriv K u (-S) x = -frechetDirDeriv K u S x :=
  lineDeriv_neg

/-- Pointwise solution predicate for the nonlinear evolution equation `u_t = K(u)` on a time set
`I ⊆ ℝ` and spatial domain `U ⊆ X`, requiring genuine time differentiability via `HasDerivAt`. -/
def SolvesEvolutionOn {X : Type*} (K : (X → ℝ) → (X → ℝ)) (u : ℝ → X → ℝ) (I : Set ℝ)
    (U : Set X) : Prop :=
  ∀ t ∈ I, ∀ x ∈ U, HasDerivAt (fun τ ↦ u τ x) (K (u t) x) t
/-- Unfolding identity for `SolvesEvolutionOn`. -/
theorem solvesEvolutionOn_def {X : Type*} (K : (X → ℝ) → (X → ℝ)) (u : ℝ → X → ℝ) (I : Set ℝ)
    (U : Set X) :
    SolvesEvolutionOn K u I U ↔ ∀ t ∈ I, ∀ x ∈ U, HasDerivAt (fun τ ↦ u τ x) (K (u t) x) t := by
  rfl

/-- Pointwise solution predicate for the linearized evolution equation `S_t = K'(u)[S]` on `I × U`,
requiring both directional differentiability of `K` at `u t` along `S t` and genuine time
differentiability of `τ ↦ S τ x`. -/
def SolvesLinearizedEvolutionOn {X : Type*} (K : (X → ℝ) → (X → ℝ)) (u S : ℝ → X → ℝ)
    (I : Set ℝ) (U : Set X) : Prop :=
  ∀ t ∈ I, ∀ x ∈ U,
    LineDifferentiableAt ℝ (fun v ↦ K v x) (u t) (S t) ∧
      HasDerivAt (fun τ ↦ S τ x) (frechetDirDeriv K (u t) (S t) x) t
/-- Unfolding identity for `SolvesLinearizedEvolutionOn`. -/
theorem solvesLinearizedEvolutionOn_def {X : Type*} (K : (X → ℝ) → (X → ℝ)) (u S : ℝ → X → ℝ)
    (I : Set ℝ) (U : Set X) :
    SolvesLinearizedEvolutionOn K u S I U ↔
      ∀ t ∈ I, ∀ x ∈ U,
        LineDifferentiableAt ℝ (fun v ↦ K v x) (u t) (S t) ∧
          HasDerivAt (fun τ ↦ S τ x) (frechetDirDeriv K (u t) (S t) x) t := by rfl

/-- The identically zero perturbation solves the linearized evolution equation for any `K` and
`u`. -/
theorem solvesLinearizedEvolutionOn_zero {X : Type*} (K : (X → ℝ) → (X → ℝ)) (u : ℝ → X → ℝ)
    (I : Set ℝ) (U : Set X) : SolvesLinearizedEvolutionOn K u (fun _ _ ↦ 0) I U := by
  intro t _ x _
  refine ⟨lineDifferentiableAt_zero (f := fun v : X → ℝ ↦ K v x) (x := u t), ?_⟩
  simpa only [show (fun _ : X ↦ (0 : ℝ)) = (0 : X → ℝ) from rfl, frechetDirDeriv_zero_right] using
    hasDerivAt_const t (0 : ℝ)

/-- Scalar multiples of a symmetry of `u_t = K(u)` remain symmetries. -/
theorem SolvesLinearizedEvolutionOn.smul {X : Type*} {K : (X → ℝ) → (X → ℝ)}
    {u S : ℝ → X → ℝ} {I : Set ℝ} {U : Set X} (hS : SolvesLinearizedEvolutionOn K u S I U)
    (c : ℝ) : SolvesLinearizedEvolutionOn K u (fun t ↦ c • S t) I U := by
  intro t ht x hx
  obtain ⟨hK, hSt⟩ := hS t ht x hx
  exact ⟨hK.smul c, frechetDirDeriv_smul_right K (u t) (S t) c x ▸ hSt.const_mul c⟩

private theorem hasDerivAt_affine_zero (a b : ℝ) : HasDerivAt (fun ε : ℝ ↦ a + ε * b) b 0 := by
  simpa only [zero_add, one_mul] using
    (hasDerivAt_const (0 : ℝ) a).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const b)

/-- Derivative at `ε = 0` of the perturbed evolution residual
`ε ↦ ∂_t(u + ε S)(t, x) - K(u(t) + ε S(t))(x)`: equals `∂_t S(t, x) - K'(u(t))[S(t)](x)`. -/
theorem hasDerivAt_perturbedEvolutionResidual {X : Type*} {K : (X → ℝ) → (X → ℝ)}
    {u S : ℝ → X → ℝ} {t : ℝ} {x : X} (hu : DifferentiableAt ℝ (fun τ ↦ u τ x) t)
    (hS : DifferentiableAt ℝ (fun τ ↦ S τ x) t)
    (hK : LineDifferentiableAt ℝ (fun v ↦ K v x) (u t) (S t)) :
    HasDerivAt
      (fun ε : ℝ ↦ deriv (fun τ ↦ u τ x + ε * S τ x) t - K (u t + ε • S t) x)
      (deriv (fun τ ↦ S τ x) t - frechetDirDeriv K (u t) (S t) x) 0 := by
  have hlin : ∀ ε : ℝ, deriv (fun τ ↦ u τ x + ε * S τ x) t =
      deriv (fun τ ↦ u τ x) t + ε * deriv (fun τ ↦ S τ x) t := fun ε ↦
    (hu.hasDerivAt.fun_add (hS.hasDerivAt.const_mul ε)).deriv
  simp only [hlin]
  exact (hasDerivAt_affine_zero _ _).fun_sub hK.hasLineDerivAt

/-- **First-order perturbation invariance theorem**: for time-differentiable profiles `u` and `S`
with `K` line-differentiable at `u t` along `S t`, the perturbed evolution residual
`ε ↦ ∂_t(u + ε S)(t, x) - K(u(t) + ε S(t))(x)` is stationary at `ε = 0` (`HasDerivAt ... 0 0`)
if and only if `S` satisfies the linearized equation `∂_t S(t, x) = K'(u(t))[S(t)](x)`. -/
theorem hasDerivAt_perturbedEvolutionResidual_zero_iff {X : Type*} {K : (X → ℝ) → (X → ℝ)}
    {u S : ℝ → X → ℝ} {t : ℝ} {x : X} (hu : DifferentiableAt ℝ (fun τ ↦ u τ x) t)
    (hS : DifferentiableAt ℝ (fun τ ↦ S τ x) t)
    (hK : LineDifferentiableAt ℝ (fun v ↦ K v x) (u t) (S t)) :
    HasDerivAt (fun ε : ℝ ↦ deriv (fun τ ↦ u τ x + ε * S τ x) t - K (u t + ε • S t) x) 0 0 ↔
      deriv (fun τ ↦ S τ x) t = frechetDirDeriv K (u t) (S t) x := by
  have hres := hasDerivAt_perturbedEvolutionResidual hu hS hK
  exact ⟨fun h0 ↦ sub_eq_zero.mp (hres.unique h0), fun heq ↦ by simpa [heq] using hres⟩

/-- Exact solvability of `u_t = K(u)` around a profile `u` on `I × U`: infinitely many distinct
restrictions to `I × U` of symmetries solving `SolvesLinearizedEvolutionOn K u S_ext I U`. -/
def IsExactlySolvableEvolutionOn {X : Type*} (K : (X → ℝ) → (X → ℝ)) (u : ℝ → X → ℝ)
    (I : Set ℝ) (U : Set X) : Prop :=
  Set.Infinite {S : I × U → ℝ |
    ∃ S_ext : ℝ → X → ℝ, SolvesLinearizedEvolutionOn K u S_ext I U ∧
      ∀ p : I × U, S p = S_ext p.1 p.2}
/-- Unfolding identity for `IsExactlySolvableEvolutionOn`. -/
theorem isExactlySolvableEvolutionOn_def {X : Type*} (K : (X → ℝ) → (X → ℝ)) (u : ℝ → X → ℝ)
    (I : Set ℝ) (U : Set X) :
    IsExactlySolvableEvolutionOn K u I U ↔
      Set.Infinite {S : I × U → ℝ |
        ∃ S_ext : ℝ → X → ℝ, SolvesLinearizedEvolutionOn K u S_ext I U ∧
          ∀ p : I × U, S p = S_ext p.1 p.2} := by rfl

/-- One-dimensional linear transport spatial operator `K(v)(x) = v_x(x)`. -/
noncomputable def linearTransportOp (v : ℝ → ℝ) (x : ℝ) : ℝ := deriv v x
/-- Unfolding identity for `linearTransportOp`. -/
@[simp, grind =] theorem linearTransportOp_apply (v : ℝ → ℝ) (x : ℝ) :
    linearTransportOp v x = deriv v x := by rfl

/-- Exponential traveling-wave mode `S_k(t, x) = exp(k (x + t))` for `u_t = u_x`. -/
noncomputable def linearTransportWave (k : ℝ) (t x : ℝ) : ℝ := Real.exp (k * (x + t))
/-- Unfolding identity for `linearTransportWave`. -/
@[simp, grind =] theorem linearTransportWave_apply (k t x : ℝ) :
    linearTransportWave k t x = Real.exp (k * (x + t)) := by rfl

private theorem hasDerivAt_linearTransportWave_time (k t x : ℝ) :
    HasDerivAt (fun τ ↦ linearTransportWave k τ x) (k * linearTransportWave k t x) t := by
  unfold linearTransportWave
  have hinner : HasDerivAt (fun τ : ℝ ↦ k * (x + τ)) k t :=
    (((hasDerivAt_id' t).const_add x).const_mul k).congr_deriv (mul_one k)
  exact ((Real.hasDerivAt_exp (k * (x + t))).comp t hinner).congr_deriv (mul_comm _ _)

private theorem hasDerivAt_linearTransportWave_space (k t x : ℝ) :
    HasDerivAt (linearTransportWave k t) (k * linearTransportWave k t x) x := by
  unfold linearTransportWave
  have hinner : HasDerivAt (fun y : ℝ ↦ k * (y + t)) k x :=
    (((hasDerivAt_id' x).add_const t).const_mul k).congr_deriv (mul_one k)
  exact ((Real.hasDerivAt_exp (k * (x + t))).comp x hinner).congr_deriv (mul_comm _ _)

/-- Every mode `linearTransportWave k` solves the transport equation `u_t = u_x` on `ℝ × ℝ`. -/
theorem solvesEvolutionOn_linearTransportWave (k : ℝ) :
    SolvesEvolutionOn linearTransportOp (linearTransportWave k) Set.univ Set.univ := by
  intro t _ x _
  rw [linearTransportOp_apply, (hasDerivAt_linearTransportWave_space k t x).deriv]
  exact hasDerivAt_linearTransportWave_time k t x

/-- Directional derivative of `linearTransportOp` along any differentiable perturbation `S`. -/
theorem hasLineDerivAt_linearTransportOp {v S : ℝ → ℝ} {x : ℝ} (hv : DifferentiableAt ℝ v x)
    (hS : DifferentiableAt ℝ S x) :
    HasLineDerivAt ℝ (fun w ↦ linearTransportOp w x) (deriv S x) v S := by
  change HasDerivAt (fun ε : ℝ ↦ deriv (v + ε • S) x) (deriv S x) 0
  have hlin : ∀ ε : ℝ, deriv (v + ε • S) x = deriv v x + ε * deriv S x := fun ε ↦
    (hv.hasDerivAt.fun_add (hS.hasDerivAt.const_mul ε)).deriv
  simp only [hlin]
  exact hasDerivAt_affine_zero _ _

/-- Every mode `linearTransportWave k` solves the linearized transport equation around any
spatially differentiable profile `u`. -/
theorem solvesLinearizedEvolutionOn_linearTransportWave {u : ℝ → ℝ → ℝ}
    (hu : ∀ t x, DifferentiableAt ℝ (u t) x) (k : ℝ) :
    SolvesLinearizedEvolutionOn linearTransportOp u (linearTransportWave k) Set.univ Set.univ := by
  intro t _ x _
  have hL := hasLineDerivAt_linearTransportOp (hu t x)
    (hasDerivAt_linearTransportWave_space k t x).differentiableAt
  refine ⟨hL.lineDifferentiableAt, ?_⟩
  rw [frechetDirDeriv_eq_of_hasLineDerivAt hL, (hasDerivAt_linearTransportWave_space k t x).deriv]
  exact hasDerivAt_linearTransportWave_time k t x

/-- **Benchmark non-vacuity for `IsExactlySolvableEvolutionOn`**: the linear transport equation
`u_t = u_x` is exactly solvable on `ℝ × ℝ` around every spatially differentiable profile `u`
(in particular around any solution `linearTransportWave k₀`). -/
theorem isExactlySolvableEvolutionOn_linearTransportOp {u : ℝ → ℝ → ℝ}
    (hu : ∀ t x, DifferentiableAt ℝ (u t) x) :
    IsExactlySolvableEvolutionOn linearTransportOp u Set.univ Set.univ := by
  let f : ℝ → (↥(Set.univ : Set ℝ) × ↥(Set.univ : Set ℝ)) → ℝ :=
    fun k p ↦ linearTransportWave k p.1.1 p.2.1
  have hinj : Function.Injective f := fun k₁ k₂ hk ↦ by
    simpa [f, linearTransportWave] using congr_fun hk (⟨0, trivial⟩, ⟨1, trivial⟩)
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨linearTransportWave k, solvesLinearizedEvolutionOn_linearTransportWave hu k, fun _ ↦ rfl⟩

/-- Concrete inhabitedness witness pairing `SolvesEvolutionOn` and `IsExactlySolvableEvolutionOn`
for `linearTransportWave 1`. -/
theorem isExactlySolvableEvolutionOn_linearTransportWave_one :
    SolvesEvolutionOn linearTransportOp (linearTransportWave 1) Set.univ Set.univ ∧
      IsExactlySolvableEvolutionOn linearTransportOp (linearTransportWave 1) Set.univ Set.univ :=
  ⟨solvesEvolutionOn_linearTransportWave 1,
    isExactlySolvableEvolutionOn_linearTransportOp fun t x ↦
      (hasDerivAt_linearTransportWave_space 1 t x).differentiableAt⟩

/-! ### Stationary planar PDE operators, Fréchet symmetries, and partial-derivative variations -/

/-- Pointwise solution predicate `F(u)(x) = 0` for a stationary planar PDE operator `F` on
`U ⊆ ℝ²`. -/
def IsPDESolutionOn (F : (ℝ² → ℝ) → (ℝ² → ℝ)) (u : ℝ² → ℝ) (U : Set ℝ²) : Prop :=
  ∀ x ∈ U, F u x = 0
/-- Unfolding identity for `IsPDESolutionOn`. -/
@[simp, grind =] theorem isPDESolutionOn_iff (F : (ℝ² → ℝ) → (ℝ² → ℝ)) (u : ℝ² → ℝ) (U : Set ℝ²) :
    IsPDESolutionOn F u U ↔ ∀ x ∈ U, F u x = 0 := by rfl
/-- Restriction of a stationary PDE solution to a subset `V ⊆ U`. -/
theorem IsPDESolutionOn.mono {F : (ℝ² → ℝ) → (ℝ² → ℝ)} {u : ℝ² → ℝ} {U V : Set ℝ²}
    (hu : IsPDESolutionOn F u U) (hVU : V ⊆ U) : IsPDESolutionOn F u V :=
  fun x hx ↦ hu x (hVU hx)

/-- First-order PDE symmetry predicate on `U ⊆ ℝ²`: `F` is line-differentiable at `u` along `S`
with directional derivative `d/dε F(u + ε S)(x)|_{ε = 0} = 0` at every `x ∈ U`. -/
def IsPDESymmetryOn (F : (ℝ² → ℝ) → (ℝ² → ℝ)) (u S : ℝ² → ℝ) (U : Set ℝ²) : Prop :=
  ∀ x ∈ U, HasLineDerivAt ℝ (fun v ↦ F v x) 0 u S
/-- Unfolding identity for `IsPDESymmetryOn`. -/
@[simp, grind =] theorem isPDESymmetryOn_iff (F : (ℝ² → ℝ) → (ℝ² → ℝ)) (u S : ℝ² → ℝ)
    (U : Set ℝ²) :
    IsPDESymmetryOn F u S U ↔ ∀ x ∈ U, HasLineDerivAt ℝ (fun v ↦ F v x) 0 u S := by rfl
/-- Restriction of a stationary PDE symmetry to a subset `V ⊆ U`. -/
theorem IsPDESymmetryOn.mono {F : (ℝ² → ℝ) → (ℝ² → ℝ)} {u S : ℝ² → ℝ} {U V : Set ℝ²}
    (hS : IsPDESymmetryOn F u S U) (hVU : V ⊆ U) : IsPDESymmetryOn F u S V :=
  fun x hx ↦ hS x (hVU hx)
/-- Every PDE symmetry has vanishing `frechetDirDeriv` on `U`. -/
theorem IsPDESymmetryOn.frechetDirDeriv_eq_zero {F : (ℝ² → ℝ) → (ℝ² → ℝ)} {u S : ℝ² → ℝ}
    {U : Set ℝ²} (hS : IsPDESymmetryOn F u S U) {x : ℝ²} (hx : x ∈ U) :
    frechetDirDeriv F u S x = 0 :=
  (hS x hx).lineDeriv
/-- General characterization of `IsPDESymmetryOn` whenever `F` has directional derivative `L x`
along `S` on `U`. -/
theorem isPDESymmetryOn_iff_of_hasLineDerivAt {F : (ℝ² → ℝ) → (ℝ² → ℝ)} {L : ℝ² → ℝ}
    {u S : ℝ² → ℝ} {U : Set ℝ²} (hL : ∀ x ∈ U, HasLineDerivAt ℝ (fun v ↦ F v x) (L x) u S) :
    IsPDESymmetryOn F u S U ↔ ∀ x ∈ U, L x = 0 :=
  ⟨fun hS x hx ↦ (hL x hx).unique (hS x hx), fun h0 x hx ↦ h0 x hx ▸ hL x hx⟩

/-- The zero perturbation `0` is unconditionally a PDE symmetry of any operator `F` around any
profile `u`. -/
theorem isPDESymmetryOn_zero (F : (ℝ² → ℝ) → (ℝ² → ℝ)) (u : ℝ² → ℝ) (U : Set ℝ²) :
    IsPDESymmetryOn F u 0 U :=
  fun _ _ ↦ hasLineDerivAt_zero
/-- `IsPDESymmetryOn` is unconditionally closed under scalar multiplication `c • S`. -/
theorem IsPDESymmetryOn.smul {F : (ℝ² → ℝ) → (ℝ² → ℝ)} {u S : ℝ² → ℝ} {U : Set ℝ²}
    (hS : IsPDESymmetryOn F u S U) (c : ℝ) : IsPDESymmetryOn F u (c • S) U :=
  fun x hx ↦ by simpa using (hS x hx).smul c
/-- `IsPDESymmetryOn` is unconditionally closed under negation `-S`. -/
theorem IsPDESymmetryOn.neg {F : (ℝ² → ℝ) → (ℝ² → ℝ)} {u S : ℝ² → ℝ} {U : Set ℝ²}
    (hS : IsPDESymmetryOn F u S U) : IsPDESymmetryOn F u (-S) U := by
  simpa [neg_one_smul] using hS.smul (-1 : ℝ)
/-- `IsPDESymmetryOn` is closed under addition `S₁ + S₂` whenever the directional derivative of
`F` at `u` is additive on `(S₁, S₂)` over `U`. -/
theorem IsPDESymmetryOn.add_of_hasLineDerivAt {F : (ℝ² → ℝ) → (ℝ² → ℝ)} {u S₁ S₂ : ℝ² → ℝ}
    {U : Set ℝ²} (h₁ : IsPDESymmetryOn F u S₁ U) (h₂ : IsPDESymmetryOn F u S₂ U)
    (hadd : ∀ x ∈ U, HasLineDerivAt ℝ (fun v ↦ F v x)
      (frechetDirDeriv F u S₁ x + frechetDirDeriv F u S₂ x) u (S₁ + S₂)) :
    IsPDESymmetryOn F u (S₁ + S₂) U :=
  fun x hx ↦ by simpa [h₁.frechetDirDeriv_eq_zero hx, h₂.frechetDirDeriv_eq_zero hx] using hadd x hx

/-- Existence of infinitely many distinct `C²` symmetries restricted to `U ⊆ ℝ²` for a stationary
planar PDE operator `F` around `u`. -/
def HasInfinitelyManyPDESymmetriesOn (F : (ℝ² → ℝ) → (ℝ² → ℝ)) (u : ℝ² → ℝ) (U : Set ℝ²) :
    Prop :=
  Set.Infinite {f : U → ℝ |
    ∃ S : ℝ² → ℝ, ContDiffOn ℝ 2 S U ∧ IsPDESymmetryOn F u S U ∧ ∀ x : U, f x = S x.1}
/-- Unfolding identity for `HasInfinitelyManyPDESymmetriesOn`. -/
theorem hasInfinitelyManyPDESymmetriesOn_def (F : (ℝ² → ℝ) → (ℝ² → ℝ)) (u : ℝ² → ℝ)
    (U : Set ℝ²) :
    HasInfinitelyManyPDESymmetriesOn F u U ↔
      Set.Infinite {f : U → ℝ |
        ∃ S : ℝ² → ℝ, ContDiffOn ℝ 2 S U ∧ IsPDESymmetryOn F u S U ∧ ∀ x : U, f x = S x.1} := by
  rfl

/-- Criterion for `HasInfinitelyManyPDESymmetriesOn` from an infinite family of `C²` symmetries
that takes distinct values at a point `x₀ ∈ U`. -/
theorem hasInfinitelyManyPDESymmetriesOn_of_family {ι : Type*} [Infinite ι]
    {F : (ℝ² → ℝ) → (ℝ² → ℝ)} {u : ℝ² → ℝ} {U : Set ℝ²} (S : ι → ℝ² → ℝ)
    (hC2 : ∀ i, ContDiffOn ℝ 2 (S i) U) (hsym : ∀ i, IsPDESymmetryOn F u (S i) U) {x₀ : ℝ²}
    (hx₀ : x₀ ∈ U) (hinj : Function.Injective (fun i ↦ S i x₀)) :
    HasInfinitelyManyPDESymmetriesOn F u U := by
  let restrict : ι → U → ℝ := fun i x ↦ S i x.1
  have hrinj : Function.Injective restrict := fun i j hij ↦ hinj (congr_fun hij ⟨x₀, hx₀⟩)
  refine (Set.infinite_range_of_injective hrinj).mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨S i, hC2 i, hsym i, fun _ ↦ rfl⟩

section PartialPerturbations

/-- Linear perturbation expansion for `MinimalSurface.partialX`. -/
theorem partialX_add_smul {u S : ℝ² → ℝ} {x : ℝ²} (hu : DifferentiableAt ℝ u x)
    (hS : DifferentiableAt ℝ S x) (ε : ℝ) :
    MinimalSurface.partialX (u + ε • S) x =
      MinimalSurface.partialX u x + ε * MinimalSurface.partialX S x := by
  change MinimalSurface.partialX (fun y ↦ u y + ε * S y) x = _
  rw [MinimalSurface.partialX_add hu (hS.const_mul ε), MinimalSurface.partialX_const_mul]

/-- Directional derivative of `v ↦ MinimalSurface.partialX v x` at differentiable `u` along
differentiable `S`. -/
theorem hasLineDerivAt_partialX {u S : ℝ² → ℝ} {x : ℝ²} (hu : DifferentiableAt ℝ u x)
    (hS : DifferentiableAt ℝ S x) :
    HasLineDerivAt ℝ (fun v ↦ MinimalSurface.partialX v x) (MinimalSurface.partialX S x) u S := by
  change HasDerivAt (fun ε : ℝ ↦ MinimalSurface.partialX (u + ε • S) x)
    (MinimalSurface.partialX S x) 0
  simp only [partialX_add_smul hu hS]
  exact hasDerivAt_affine_zero _ _

/-- Linear perturbation expansion for `MinimalSurface.partialY`. -/
theorem partialY_add_smul {u S : ℝ² → ℝ} {x : ℝ²} (hu : DifferentiableAt ℝ u x)
    (hS : DifferentiableAt ℝ S x) (ε : ℝ) :
    MinimalSurface.partialY (u + ε • S) x =
      MinimalSurface.partialY u x + ε * MinimalSurface.partialY S x := by
  change MinimalSurface.partialY (fun y ↦ u y + ε * S y) x = _
  rw [MinimalSurface.partialY_add hu (hS.const_mul ε), MinimalSurface.partialY_const_mul]

/-- Directional derivative of `v ↦ MinimalSurface.partialY v x` at differentiable `u` along
differentiable `S`. -/
theorem hasLineDerivAt_partialY {u S : ℝ² → ℝ} {x : ℝ²} (hu : DifferentiableAt ℝ u x)
    (hS : DifferentiableAt ℝ S x) :
    HasLineDerivAt ℝ (fun v ↦ MinimalSurface.partialY v x) (MinimalSurface.partialY S x) u S := by
  change HasDerivAt (fun ε : ℝ ↦ MinimalSurface.partialY (u + ε • S) x)
    (MinimalSurface.partialY S x) 0
  simp only [partialY_add_smul hu hS]
  exact hasDerivAt_affine_zero _ _

/-- Linear perturbation expansion for `MinimalSurface.partialXX` at `C²` points. -/
theorem partialXX_add_smul {u S : ℝ² → ℝ} {x : ℝ²} (hu : ContDiffAt ℝ 2 u x)
    (hS : ContDiffAt ℝ 2 S x) (ε : ℝ) :
    MinimalSurface.partialXX (u + ε • S) x =
      MinimalSurface.partialXX u x + ε * MinimalSurface.partialXX S x := by
  have hev : MinimalSurface.partialX (u + ε • S) =ᶠ[𝓝 x]
      MinimalSurface.partialX u + ε • MinimalSurface.partialX S := by
    filter_upwards [hu.eventually (by simp), hS.eventually (by simp)] with y hyu hyS
    exact partialX_add_smul (hyu.differentiableAt (by norm_num))
      (hyS.differentiableAt (by norm_num)) ε
  rw [MinimalSurface.partialXX_def, MinimalSurface.partialXX_def, MinimalSurface.partialXX_def,
    MinimalSurface.partialX_congr_nhds hev]
  exact partialX_add_smul (MinimalSurface.differentiableAt_partials_of_contDiffAt hu).1
    (MinimalSurface.differentiableAt_partials_of_contDiffAt hS).1 ε

/-- Directional derivative of `v ↦ MinimalSurface.partialXX v x` at `C²` `u` and `S`. -/
theorem hasLineDerivAt_partialXX {u S : ℝ² → ℝ} {x : ℝ²} (hu : ContDiffAt ℝ 2 u x)
    (hS : ContDiffAt ℝ 2 S x) :
    HasLineDerivAt ℝ (fun v ↦ MinimalSurface.partialXX v x)
      (MinimalSurface.partialXX S x) u S := by
  change HasDerivAt (fun ε : ℝ ↦ MinimalSurface.partialXX (u + ε • S) x)
    (MinimalSurface.partialXX S x) 0
  simp only [partialXX_add_smul hu hS]
  exact hasDerivAt_affine_zero _ _

/-- Linear perturbation expansion for `MinimalSurface.partialYY` at `C²` points. -/
theorem partialYY_add_smul {u S : ℝ² → ℝ} {x : ℝ²} (hu : ContDiffAt ℝ 2 u x)
    (hS : ContDiffAt ℝ 2 S x) (ε : ℝ) :
    MinimalSurface.partialYY (u + ε • S) x =
      MinimalSurface.partialYY u x + ε * MinimalSurface.partialYY S x := by
  have hev : MinimalSurface.partialY (u + ε • S) =ᶠ[𝓝 x]
      MinimalSurface.partialY u + ε • MinimalSurface.partialY S := by
    filter_upwards [hu.eventually (by simp), hS.eventually (by simp)] with y hyu hyS
    exact partialY_add_smul (hyu.differentiableAt (by norm_num))
      (hyS.differentiableAt (by norm_num)) ε
  rw [MinimalSurface.partialYY_def, MinimalSurface.partialYY_def, MinimalSurface.partialYY_def,
    MinimalSurface.partialY_congr_nhds hev]
  exact partialY_add_smul (MinimalSurface.differentiableAt_partials_of_contDiffAt hu).2
    (MinimalSurface.differentiableAt_partials_of_contDiffAt hS).2 ε

/-- Directional derivative of `v ↦ MinimalSurface.partialYY v x` at `C²` `u` and `S`. -/
theorem hasLineDerivAt_partialYY {u S : ℝ² → ℝ} {x : ℝ²} (hu : ContDiffAt ℝ 2 u x)
    (hS : ContDiffAt ℝ 2 S x) :
    HasLineDerivAt ℝ (fun v ↦ MinimalSurface.partialYY v x)
      (MinimalSurface.partialYY S x) u S := by
  change HasDerivAt (fun ε : ℝ ↦ MinimalSurface.partialYY (u + ε • S) x)
    (MinimalSurface.partialYY S x) 0
  simp only [partialYY_add_smul hu hS]
  exact hasDerivAt_affine_zero _ _

/-- Linear perturbation expansion for `MinimalSurface.partialXY` at `C²` points. -/
theorem partialXY_add_smul {u S : ℝ² → ℝ} {x : ℝ²} (hu : ContDiffAt ℝ 2 u x)
    (hS : ContDiffAt ℝ 2 S x) (ε : ℝ) :
    MinimalSurface.partialXY (u + ε • S) x =
      MinimalSurface.partialXY u x + ε * MinimalSurface.partialXY S x := by
  have hev : MinimalSurface.partialX (u + ε • S) =ᶠ[𝓝 x]
      MinimalSurface.partialX u + ε • MinimalSurface.partialX S := by
    filter_upwards [hu.eventually (by simp), hS.eventually (by simp)] with y hyu hyS
    exact partialX_add_smul (hyu.differentiableAt (by norm_num))
      (hyS.differentiableAt (by norm_num)) ε
  rw [MinimalSurface.partialXY_def, MinimalSurface.partialXY_def, MinimalSurface.partialXY_def,
    MinimalSurface.partialY_congr_nhds hev]
  exact partialY_add_smul (MinimalSurface.differentiableAt_partials_of_contDiffAt hu).1
    (MinimalSurface.differentiableAt_partials_of_contDiffAt hS).1 ε

/-- Directional derivative of `v ↦ MinimalSurface.partialXY v x` at `C²` `u` and `S`. -/
theorem hasLineDerivAt_partialXY {u S : ℝ² → ℝ} {x : ℝ²} (hu : ContDiffAt ℝ 2 u x)
    (hS : ContDiffAt ℝ 2 S x) :
    HasLineDerivAt ℝ (fun v ↦ MinimalSurface.partialXY v x)
      (MinimalSurface.partialXY S x) u S := by
  change HasDerivAt (fun ε : ℝ ↦ MinimalSurface.partialXY (u + ε • S) x)
    (MinimalSurface.partialXY S x) 0
  simp only [partialXY_add_smul hu hS]
  exact hasDerivAt_affine_zero _ _

end PartialPerturbations

/-! ### Private 1D hyperbolic, Pöschl–Teller, and separable-product calculus helpers -/

private theorem contDiff_coord0 {n : WithTop ℕ∞} : ContDiff ℝ n (fun x : ℝ² ↦ x 0) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
private theorem contDiff_coord1 {n : WithTop ℕ∞} : ContDiff ℝ n (fun x : ℝ² ↦ x 1) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff

private theorem contDiff_real_tanh {n : WithTop ℕ∞} : ContDiff ℝ n Real.tanh := by
  rw [show Real.tanh = fun t : ℝ ↦ Real.sinh t / Real.cosh t from
    funext Real.tanh_eq_sinh_div_cosh]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun t ↦ (Real.cosh_pos t).ne'

private theorem one_sub_tanh_sq (t : ℝ) : 1 - Real.tanh t ^ 2 = 1 / Real.cosh t ^ 2 := by
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, one_sub_div (pow_ne_zero 2 hc),
    Real.cosh_sq_sub_sinh_sq]

private theorem tanh_lt_one (t : ℝ) : Real.tanh t < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos t)]
  have hdiff : Real.cosh t - Real.sinh t = Real.exp (-t) := by rw [Real.cosh_eq, Real.sinh_eq]; ring
  linarith [Real.exp_pos (-t)]

private theorem neg_one_lt_tanh (t : ℝ) : -1 < Real.tanh t := by
  rw [Real.tanh_eq_sinh_div_cosh, lt_div_iff₀ (Real.cosh_pos t)]
  have hsum : Real.cosh t + Real.sinh t = Real.exp t := by rw [Real.cosh_eq, Real.sinh_eq]; ring
  linarith [Real.exp_pos t]

private theorem hasDerivAt_real_tanh (t : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh t ^ 2) t := by
  rw [one_sub_tanh_sq, show Real.tanh = fun s : ℝ ↦ Real.sinh s / Real.cosh s from
    funext Real.tanh_eq_sinh_div_cosh]
  refine ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t)
    (Real.cosh_pos t).ne').congr_deriv ?_
  rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq]

private theorem hasDerivAt_real_tanh_sech_sq (t : ℝ) :
    HasDerivAt Real.tanh (1 / Real.cosh t ^ 2) t :=
  one_sub_tanh_sq t ▸ hasDerivAt_real_tanh t

private theorem hasLineDerivAt_comp_eval {g : ℝ → ℝ} {g' : ℝ} {u S : ℝ² → ℝ} {x : ℝ²}
    (hg : HasDerivAt g g' (u x)) :
    HasLineDerivAt ℝ (fun v ↦ g (v x)) (g' * S x) u S := by
  change HasDerivAt (fun ε : ℝ ↦ g (u x + ε * S x)) (g' * S x) 0
  have h0 : HasDerivAt g g' (u x + (0 : ℝ) * S x) := by simpa using hg
  exact h0.comp (0 : ℝ) (hasDerivAt_affine_zero (u x) (S x))

private noncomputable def darbouXMode (c t : ℝ) : ℝ :=
  (c - Real.tanh t) * Real.exp (c * t)
private noncomputable def darbouXModeDeriv1 (c t : ℝ) : ℝ :=
  (Real.tanh t ^ 2 - 1 + c ^ 2 - c * Real.tanh t) * Real.exp (c * t)
private noncomputable def darbouXModeDeriv2 (c t : ℝ) : ℝ :=
  (c ^ 2 - 2 * (1 - Real.tanh t ^ 2)) * darbouXMode c t

private theorem hasDerivAt_exp_mul (μ t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (μ * s)) (μ * Real.exp (μ * t)) t :=
  ((Real.hasDerivAt_exp (μ * t)).comp t
    (((hasDerivAt_id' t).const_mul μ).congr_deriv (mul_one μ))).congr_deriv (mul_comm _ _)

private theorem hasDerivAt_mul_exp_mul (μ t : ℝ) :
    HasDerivAt (fun s ↦ μ * Real.exp (μ * s)) (μ ^ 2 * Real.exp (μ * t)) t :=
  ((hasDerivAt_exp_mul μ t).const_mul μ).congr_deriv (by ring)

private theorem hasDerivAt_darbouXMode (c t : ℝ) :
    HasDerivAt (darbouXMode c) (darbouXModeDeriv1 c t) t := by
  unfold darbouXMode darbouXModeDeriv1
  exact (((hasDerivAt_real_tanh t).const_sub c).mul
    (hasDerivAt_exp_mul c t)).congr_deriv (by ring)

private theorem hasDerivAt_darbouXModeDeriv1 (c t : ℝ) :
    HasDerivAt (darbouXModeDeriv1 c) (darbouXModeDeriv2 c t) t := by
  unfold darbouXModeDeriv1 darbouXModeDeriv2 darbouXMode
  have htanh := hasDerivAt_real_tanh t
  have hsq : HasDerivAt (fun s ↦ Real.tanh s ^ 2)
      (2 * Real.tanh t * (1 - Real.tanh t ^ 2)) t :=
    (htanh.mul htanh).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ sq (Real.tanh s))
      |>.congr_deriv (by ring)
  have hpoly : HasDerivAt (fun s ↦ Real.tanh s ^ 2 - 1 + c ^ 2 - c * Real.tanh s)
      ((2 * Real.tanh t - c) * (1 - Real.tanh t ^ 2)) t :=
    (((hsq.sub_const 1).add_const (c ^ 2)).fun_sub (htanh.const_mul c)).congr_deriv (by ring)
  exact (hpoly.mul (hasDerivAt_exp_mul c t)).congr_deriv (by ring)

private theorem hasFDerivAt_prod_coords {f g : ℝ → ℝ} {f' g' : ℝ} (x : ℝ²)
    (hf : HasDerivAt f f' (x 0)) (hg : HasDerivAt g g' (x 1)) :
    HasFDerivAt (fun y : ℝ² ↦ f (y 0) * g (y 1))
      ((f' * g (x 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (f (x 0) * g') • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  have hf2 := hf.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hg2 := hg.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  exact (hf2.mul hg2).congr_fderiv (by ext v; simp; ring)

private theorem partialX_prod_coords {f g : ℝ → ℝ} {f' g' : ℝ} (x : ℝ²)
    (hf : HasDerivAt f f' (x 0)) (hg : HasDerivAt g g' (x 1)) :
    MinimalSurface.partialX (fun y : ℝ² ↦ f (y 0) * g (y 1)) x = f' * g (x 1) := by
  rw [MinimalSurface.partialX_def, (hasFDerivAt_prod_coords x hf hg).fderiv]; simp

private theorem partialY_prod_coords {f g : ℝ → ℝ} {f' g' : ℝ} (x : ℝ²)
    (hf : HasDerivAt f f' (x 0)) (hg : HasDerivAt g g' (x 1)) :
    MinimalSurface.partialY (fun y : ℝ² ↦ f (y 0) * g (y 1)) x = f (x 0) * g' := by
  rw [MinimalSurface.partialY_def, (hasFDerivAt_prod_coords x hf hg).fderiv]; simp

private theorem partialXX_prod_coords {f f' f'' g g' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : ∀ t, HasDerivAt f' (f'' t) t)
    (hg : ∀ t, HasDerivAt g (g' t) t) (x : ℝ²) :
    MinimalSurface.partialXX (fun y : ℝ² ↦ f (y 0) * g (y 1)) x = f'' (x 0) * g (x 1) := by
  have h1 : MinimalSurface.partialX (fun y : ℝ² ↦ f (y 0) * g (y 1)) =
      fun y : ℝ² ↦ f' (y 0) * g (y 1) :=
    funext fun y ↦ partialX_prod_coords y (hf (y 0)) (hg (y 1))
  rw [MinimalSurface.partialXX_def, h1]
  exact partialX_prod_coords x (hf' (x 0)) (hg (x 1))

private theorem partialYY_prod_coords {f f' g g' g'' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : ∀ t, HasDerivAt g' (g'' t) t) (x : ℝ²) :
    MinimalSurface.partialYY (fun y : ℝ² ↦ f (y 0) * g (y 1)) x = f (x 0) * g'' (x 1) := by
  have h1 : MinimalSurface.partialY (fun y : ℝ² ↦ f (y 0) * g (y 1)) =
      fun y : ℝ² ↦ f (y 0) * g' (y 1) :=
    funext fun y ↦ partialY_prod_coords y (hf (y 0)) (hg (y 1))
  rw [MinimalSurface.partialYY_def, h1]
  exact partialY_prod_coords x (hf (x 0)) (hg' (x 1))

private theorem partialX_coord0_only {f : ℝ → ℝ} {f' : ℝ} (x : ℝ²) (hf : HasDerivAt f f' (x 0)) :
    MinimalSurface.partialX (fun y : ℝ² ↦ f (y 0)) x = f' := by
  simpa using partialX_prod_coords x hf (hasDerivAt_const (x 1) (1 : ℝ))

private theorem partialXX_coord0_only {f f' f'' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : ∀ t, HasDerivAt f' (f'' t) t) (x : ℝ²) :
    MinimalSurface.partialXX (fun y : ℝ² ↦ f (y 0)) x = f'' (x 0) := by
  simpa using partialXX_prod_coords hf hf' (fun t ↦ hasDerivAt_const t (1 : ℝ)) x

private theorem partialYY_coord0_only {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (x : ℝ²) :
    MinimalSurface.partialYY (fun y : ℝ² ↦ f (y 0)) x = 0 := by
  simpa using partialYY_prod_coords hf (fun t ↦ hasDerivAt_const t (1 : ℝ))
    (fun t ↦ hasDerivAt_const t (0 : ℝ)) x

private theorem strictMonoOn_cosh_Ici_zero : StrictMonoOn Real.cosh (Set.Ici 0) := by
  intro a ha b hb hab
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg]
  have hea : 1 ≤ Real.exp a := Real.one_le_exp ha
  have heb : Real.exp a < Real.exp b := Real.exp_lt_exp.mpr hab
  have hpos_a : 0 < Real.exp a := Real.exp_pos a
  have hpos_b : 0 < Real.exp b := Real.exp_pos b
  have hprod : 1 < Real.exp a * Real.exp b := by nlinarith
  have hdiff : (Real.exp b + (Real.exp b)⁻¹) - (Real.exp a + (Real.exp a)⁻¹) =
      (Real.exp b - Real.exp a) * (Real.exp a * Real.exp b - 1) /
        (Real.exp a * Real.exp b) := by field_simp; ring
  have hpos : 0 < (Real.exp b + (Real.exp b)⁻¹) - (Real.exp a + (Real.exp a)⁻¹) := by
    rw [hdiff]; positivity
  linarith

/-! ### Liouville PDE, Fréchet linearization, and catenoid Darboux symmetries -/

/-- Planar Liouville PDE operator `F(u) = u_{xx} + u_{yy} - e^{-2u}` governing the conformal
metric factor of minimal surfaces in curvature-line coordinates. -/
noncomputable def liouvilleOp (u : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  MinimalSurface.partialXX u x + MinimalSurface.partialYY u x - Real.exp (-2 * u x)
/-- Unfolding identity for `liouvilleOp`. -/
@[simp, grind =] theorem liouvilleOp_apply (u : ℝ² → ℝ) (x : ℝ²) :
    liouvilleOp u x =
      MinimalSurface.partialXX u x + MinimalSurface.partialYY u x - Real.exp (-2 * u x) := by rfl

/-- Linearized Liouville (stationary Schrödinger) operator
`L_u(S) = S_{xx} + S_{yy} + 2 e^{-2u} S`. -/
noncomputable def liouvilleLinearizedOp (u S : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  MinimalSurface.partialXX S x + MinimalSurface.partialYY S x + 2 * Real.exp (-2 * u x) * S x
/-- Unfolding identity for `liouvilleLinearizedOp`. -/
@[simp, grind =] theorem liouvilleLinearizedOp_apply (u S : ℝ² → ℝ) (x : ℝ²) :
    liouvilleLinearizedOp u S x =
      MinimalSurface.partialXX S x + MinimalSurface.partialYY S x +
        2 * Real.exp (-2 * u x) * S x := by rfl

/-- Pointwise directional Fréchet derivative of `liouvilleOp` at `C²` functions `u` and `S`. -/
theorem hasLineDerivAt_liouvilleOp_of_contDiffAt {u S : ℝ² → ℝ} {x : ℝ²}
    (hu : ContDiffAt ℝ 2 u x) (hS : ContDiffAt ℝ 2 S x) :
    HasLineDerivAt ℝ (fun v ↦ liouvilleOp v x) (liouvilleLinearizedOp u S x) u S := by
  have hnonlin := hasLineDerivAt_comp_eval (u := u) (S := S) (x := x)
    (hasDerivAt_exp_mul (-2) (u x))
  exact (HasDerivAt.fun_sub
    (HasDerivAt.fun_add (hasLineDerivAt_partialXX hu hS) (hasLineDerivAt_partialYY hu hS))
    hnonlin).congr_deriv (by unfold liouvilleLinearizedOp; ring)

/-- Directional Fréchet derivative of `liouvilleOp` on an open domain `U ⊆ ℝ²` for `C²` functions
`u` and `S`. -/
theorem hasLineDerivAt_liouvilleOp {U : Set ℝ²} {u S : ℝ² → ℝ} {x : ℝ²} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hS : ContDiffOn ℝ 2 S U) (hx : x ∈ U) :
    HasLineDerivAt ℝ (fun v ↦ liouvilleOp v x) (liouvilleLinearizedOp u S x) u S :=
  hasLineDerivAt_liouvilleOp_of_contDiffAt (hu.contDiffAt (hU.mem_nhds hx))
    (hS.contDiffAt (hU.mem_nhds hx))

/-- Evaluating `frechetDirDeriv liouvilleOp` on `C²` functions over an open set `U`. -/
theorem frechetDirDeriv_liouvilleOp {U : Set ℝ²} {u S : ℝ² → ℝ} {x : ℝ²} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hS : ContDiffOn ℝ 2 S U) (hx : x ∈ U) :
    frechetDirDeriv liouvilleOp u S x = liouvilleLinearizedOp u S x :=
  (hasLineDerivAt_liouvilleOp hU hu hS hx).lineDeriv

/-- Characterization of `C²` symmetries of the Liouville equation on an open domain `U`:
`IsPDESymmetryOn liouvilleOp u S U` holds if and only if `S_{xx} + S_{yy} + 2 e^{-2u} S = 0`
pointwise on `U`. -/
theorem isPDESymmetryOn_liouvilleOp_iff {U : Set ℝ²} {u S : ℝ² → ℝ} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hS : ContDiffOn ℝ 2 S U) :
    IsPDESymmetryOn liouvilleOp u S U ↔
      ∀ x ∈ U,
        MinimalSurface.partialXX S x + MinimalSurface.partialYY S x +
          2 * Real.exp (-2 * u x) * S x = 0 :=
  isPDESymmetryOn_iff_of_hasLineDerivAt fun _ hx ↦ hasLineDerivAt_liouvilleOp hU hu hS hx

/-- Addition closure of `C²` Liouville symmetries on an open set `U`. -/
theorem IsPDESymmetryOn.liouvilleOp_add {U : Set ℝ²} {u S₁ S₂ : ℝ² → ℝ} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hS₁ : ContDiffOn ℝ 2 S₁ U) (hS₂ : ContDiffOn ℝ 2 S₂ U)
    (h₁ : IsPDESymmetryOn liouvilleOp u S₁ U) (h₂ : IsPDESymmetryOn liouvilleOp u S₂ U) :
    IsPDESymmetryOn liouvilleOp u (S₁ + S₂) U := by
  refine h₁.add_of_hasLineDerivAt h₂ fun x hx ↦ ?_
  rw [frechetDirDeriv_liouvilleOp hU hu hS₁ hx, frechetDirDeriv_liouvilleOp hU hu hS₂ hx]
  refine (hasLineDerivAt_liouvilleOp hU hu (hS₁.add hS₂) hx).congr_deriv ?_
  have c1 := hS₁.contDiffAt (hU.mem_nhds hx)
  have c2 := hS₂.contDiffAt (hU.mem_nhds hx)
  have hadd_eq : (fun y ↦ S₁ y + S₂ y) = S₁ + (1 : ℝ) • S₂ := by ext y; simp
  rw [liouvilleLinearizedOp_apply, liouvilleLinearizedOp_apply, liouvilleLinearizedOp_apply,
    hadd_eq, partialXX_add_smul c1 c2, partialYY_add_smul c1 c2]; ring

/-- Conformal factor `u(x₀, x₁) = log(cosh x₀)` of the catenoid in isothermal curvature-line
coordinates. -/
noncomputable def catenoidConformalFactor (x : ℝ²) : ℝ := Real.log (Real.cosh (x 0))
/-- Unfolding identity for `catenoidConformalFactor`. -/
@[simp, grind =] theorem catenoidConformalFactor_apply (x : ℝ²) :
    catenoidConformalFactor x = Real.log (Real.cosh (x 0)) := by rfl
/-- Exponential identity `exp(catenoidConformalFactor x) = cosh(x₀)`. -/
@[grind =] theorem exp_catenoidConformalFactor (x : ℝ²) :
    Real.exp (catenoidConformalFactor x) = Real.cosh (x 0) :=
  Real.exp_log (Real.cosh_pos (x 0))
/-- Exponential identity `exp(-2 * catenoidConformalFactor x) = 1 / cosh(x₀)²`. -/
theorem exp_neg_two_mul_catenoidConformalFactor (x : ℝ²) :
    Real.exp (-2 * catenoidConformalFactor x) = 1 / Real.cosh (x 0) ^ 2 := by
  rw [show -2 * catenoidConformalFactor x = -(catenoidConformalFactor x + catenoidConformalFactor x)
    by ring, Real.exp_neg, Real.exp_add, exp_catenoidConformalFactor, sq, one_div]

/-- Smoothness (`ContDiff ℝ ⊤`, hence `C^∞` and `C²`) of `catenoidConformalFactor` on `ℝ²`. -/
theorem contDiff_catenoidConformalFactor : ContDiff ℝ ⊤ catenoidConformalFactor := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (Real.contDiffAt_log.mpr (Real.cosh_pos (x 0)).ne').comp x
    (Real.contDiff_cosh.comp contDiff_coord0).contDiffAt

private theorem hasDerivAt_log_cosh (t : ℝ) :
    HasDerivAt (fun s ↦ Real.log (Real.cosh s)) (Real.tanh t) t := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact (Real.hasDerivAt_cosh t).log (Real.cosh_pos t).ne'

/-- First partial derivative `∂_x` of `catenoidConformalFactor` equals `tanh(x₀)`. -/
@[simp, grind =] theorem partialX_catenoidConformalFactor (x : ℝ²) :
    MinimalSurface.partialX catenoidConformalFactor x = Real.tanh (x 0) := by
  unfold catenoidConformalFactor
  exact partialX_coord0_only x (hasDerivAt_log_cosh (x 0))

/-- First partial derivative `∂_y` of `catenoidConformalFactor` vanishes identically. -/
@[simp, grind =] theorem partialY_catenoidConformalFactor (x : ℝ²) :
    MinimalSurface.partialY catenoidConformalFactor x = 0 := by
  unfold catenoidConformalFactor
  simpa using partialY_prod_coords x (hasDerivAt_log_cosh (x 0)) (hasDerivAt_const (x 1) (1 : ℝ))

/-- Second partial derivative `∂_{xx}` of `catenoidConformalFactor` equals `1 / cosh(x₀)²`. -/
@[simp, grind =] theorem partialXX_catenoidConformalFactor (x : ℝ²) :
    MinimalSurface.partialXX catenoidConformalFactor x = 1 / Real.cosh (x 0) ^ 2 := by
  unfold catenoidConformalFactor
  exact partialXX_coord0_only hasDerivAt_log_cosh hasDerivAt_real_tanh_sech_sq x

/-- Second partial derivative `∂_{yy}` of `catenoidConformalFactor` vanishes identically. -/
@[simp, grind =] theorem partialYY_catenoidConformalFactor (x : ℝ²) :
    MinimalSurface.partialYY catenoidConformalFactor x = 0 := by
  unfold catenoidConformalFactor
  exact partialYY_coord0_only hasDerivAt_log_cosh x

/-- The catenoid conformal factor `log(cosh x₀)` solves the Liouville PDE everywhere on `ℝ²`. -/
theorem isPDESolutionOn_catenoidConformalFactor :
    IsPDESolutionOn liouvilleOp catenoidConformalFactor Set.univ := by
  intro x _
  rw [liouvilleOp_apply, partialXX_catenoidConformalFactor, partialYY_catenoidConformalFactor,
    exp_neg_two_mul_catenoidConformalFactor]; ring

/-- Pöschl–Teller Darboux symmetry mode
`S_k(x₀, x₁) = (k - tanh x₀) exp(k x₀) cos(k x₁)` for the Liouville equation around the catenoid
conformal factor. -/
noncomputable def catenoidSymmetryMode (k : ℝ) (x : ℝ²) : ℝ :=
  (k - Real.tanh (x 0)) * Real.exp (k * x 0) * Real.cos (k * x 1)
/-- Unfolding identity for `catenoidSymmetryMode`. -/
@[simp, grind =] theorem catenoidSymmetryMode_apply (k : ℝ) (x : ℝ²) :
    catenoidSymmetryMode k x =
      (k - Real.tanh (x 0)) * Real.exp (k * x 0) * Real.cos (k * x 1) := by rfl

/-- Real-analytic smoothness (`ContDiff ℝ ⊤`) of every `catenoidSymmetryMode k` on `ℝ²`. -/
theorem contDiff_catenoidSymmetryMode (k : ℝ) : ContDiff ℝ ⊤ (catenoidSymmetryMode k) :=
  ((contDiff_const.sub (contDiff_real_tanh.comp contDiff_coord0)).mul
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_coord0))).mul
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_coord1))

private theorem hasDerivAt_cos_mul (k t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (k * s)) (-k * Real.sin (k * t)) t :=
  ((Real.hasDerivAt_cos (k * t)).comp t
    (((hasDerivAt_id' t).const_mul k).congr_deriv (mul_one k))).congr_deriv (by ring)

private theorem hasDerivAt_neg_mul_sin_mul (k t : ℝ) :
    HasDerivAt (fun s ↦ -k * Real.sin (k * s)) (-(k ^ 2) * Real.cos (k * t)) t :=
  (((Real.hasDerivAt_sin (k * t)).comp t
    (((hasDerivAt_id' t).const_mul k).congr_deriv (mul_one k))).const_mul (-k)).congr_deriv
    (by ring)

/-- Second partial `∂_{xx}` of `catenoidSymmetryMode k`. -/
theorem partialXX_catenoidSymmetryMode (k : ℝ) (x : ℝ²) :
    MinimalSurface.partialXX (catenoidSymmetryMode k) x =
      (k ^ 2 - 2 * (1 - Real.tanh (x 0) ^ 2)) * catenoidSymmetryMode k x := by
  have hprod : catenoidSymmetryMode k = fun y : ℝ² ↦ darbouXMode k (y 0) * Real.cos (k * y 1) :=
    rfl
  rw [hprod, partialXX_prod_coords (hasDerivAt_darbouXMode k) (hasDerivAt_darbouXModeDeriv1 k)
    (hasDerivAt_cos_mul k) x]
  unfold darbouXModeDeriv2 darbouXMode; ring

/-- Second partial `∂_{yy}` of `catenoidSymmetryMode k`. -/
theorem partialYY_catenoidSymmetryMode (k : ℝ) (x : ℝ²) :
    MinimalSurface.partialYY (catenoidSymmetryMode k) x = -(k ^ 2) * catenoidSymmetryMode k x := by
  have hprod : catenoidSymmetryMode k = fun y : ℝ² ↦ darbouXMode k (y 0) * Real.cos (k * y 1) :=
    rfl
  rw [hprod, partialYY_prod_coords (hasDerivAt_darbouXMode k) (hasDerivAt_cos_mul k)
    (hasDerivAt_neg_mul_sin_mul k) x]
  unfold darbouXMode; ring

/-- Every `catenoidSymmetryMode k` (`k ∈ ℝ`) is a PDE symmetry of `liouvilleOp` around
`catenoidConformalFactor` on `ℝ²`. -/
theorem isPDESymmetryOn_catenoidSymmetryMode (k : ℝ) :
    IsPDESymmetryOn liouvilleOp catenoidConformalFactor (catenoidSymmetryMode k) Set.univ := by
  rw [isPDESymmetryOn_liouvilleOp_iff isOpen_univ
    (contDiff_catenoidConformalFactor.contDiffOn.of_le le_top)
    ((contDiff_catenoidSymmetryMode k).contDiffOn.of_le le_top)]
  intro x _
  rw [partialXX_catenoidSymmetryMode, partialYY_catenoidSymmetryMode,
    exp_neg_two_mul_catenoidConformalFactor, ← one_sub_tanh_sq]; ring

/-- **Infinite symmetry family for the Liouville equation on the catenoid**: `liouvilleOp`
possesses infinitely many distinct `C²` symmetries around `catenoidConformalFactor` on `ℝ²`. -/
theorem hasInfinitelyManyPDESymmetriesOn_catenoidConformalFactor :
    HasInfinitelyManyPDESymmetriesOn liouvilleOp catenoidConformalFactor Set.univ := by
  refine hasInfinitelyManyPDESymmetriesOn_of_family catenoidSymmetryMode
    (fun k ↦ (contDiff_catenoidSymmetryMode k).contDiffOn.of_le le_top)
    isPDESymmetryOn_catenoidSymmetryMode (Set.mem_univ (0 : ℝ²)) fun k₁ k₂ hk ↦ ?_
  simpa [catenoidSymmetryMode] using hk

/-! ### Elliptic sinh-Gordon PDE, Fréchet linearization, and CMC cylinder symmetries -/

/-- Planar elliptic sinh-Gordon PDE operator
`F_H(u) = u_{xx} + u_{yy} + 4 H² sinh(u) cosh(u)` governing constant-mean-curvature surfaces in
conformal curvature-line coordinates. -/
noncomputable def ellipticSinhGordonOp (cH : ℝ) (u : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  MinimalSurface.partialXX u x + MinimalSurface.partialYY u x +
    4 * cH ^ 2 * Real.sinh (u x) * Real.cosh (u x)
/-- Unfolding identity for `ellipticSinhGordonOp`. -/
@[simp, grind =] theorem ellipticSinhGordonOp_apply (cH : ℝ) (u : ℝ² → ℝ) (x : ℝ²) :
    ellipticSinhGordonOp cH u x =
      MinimalSurface.partialXX u x + MinimalSurface.partialYY u x +
        4 * cH ^ 2 * Real.sinh (u x) * Real.cosh (u x) := by rfl
/-- Double-angle form `u_{xx} + u_{yy} + 2 H² sinh(2u)` of `ellipticSinhGordonOp`. -/
theorem ellipticSinhGordonOp_eq_sinh_two_mul (cH : ℝ) (u : ℝ² → ℝ) (x : ℝ²) :
    ellipticSinhGordonOp cH u x =
      MinimalSurface.partialXX u x + MinimalSurface.partialYY u x +
        2 * cH ^ 2 * Real.sinh (2 * u x) := by
  rw [ellipticSinhGordonOp_apply, Real.sinh_two_mul]; ring

/-- Linearized elliptic sinh-Gordon (Schrödinger) operator
`L_{H,u}(S) = S_{xx} + S_{yy} + 4 H² cosh(2u) S`. -/
noncomputable def ellipticSinhGordonLinearizedOp (cH : ℝ) (u S : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  MinimalSurface.partialXX S x + MinimalSurface.partialYY S x +
    4 * cH ^ 2 * Real.cosh (2 * u x) * S x
/-- Unfolding identity for `ellipticSinhGordonLinearizedOp`. -/
@[simp, grind =] theorem ellipticSinhGordonLinearizedOp_apply (cH : ℝ) (u S : ℝ² → ℝ) (x : ℝ²) :
    ellipticSinhGordonLinearizedOp cH u S x =
      MinimalSurface.partialXX S x + MinimalSurface.partialYY S x +
        4 * cH ^ 2 * Real.cosh (2 * u x) * S x := by rfl

/-- Pointwise directional Fréchet derivative of `ellipticSinhGordonOp cH` at `C²` functions `u`
and `S`. -/
theorem hasLineDerivAt_ellipticSinhGordonOp_of_contDiffAt {cH : ℝ} {u S : ℝ² → ℝ} {x : ℝ²}
    (hu : ContDiffAt ℝ 2 u x) (hS : ContDiffAt ℝ 2 S x) :
    HasLineDerivAt ℝ (fun v ↦ ellipticSinhGordonOp cH v x)
      (ellipticSinhGordonLinearizedOp cH u S x) u S := by
  have hsc : HasDerivAt (fun z : ℝ ↦ 4 * cH ^ 2 * Real.sinh z * Real.cosh z)
      (4 * cH ^ 2 * Real.cosh (2 * u x)) (u x) :=
    (((Real.hasDerivAt_sinh (u x)).const_mul (4 * cH ^ 2)).mul
      (Real.hasDerivAt_cosh (u x))).congr_deriv (by rw [Real.cosh_two_mul]; ring)
  have hnonlin := hasLineDerivAt_comp_eval (u := u) (S := S) (x := x) hsc
  exact HasDerivAt.fun_add
    (HasDerivAt.fun_add (hasLineDerivAt_partialXX hu hS) (hasLineDerivAt_partialYY hu hS)) hnonlin

/-- Directional Fréchet derivative of `ellipticSinhGordonOp cH` on an open domain `U ⊆ ℝ²` for
`C²` functions `u` and `S`. -/
theorem hasLineDerivAt_ellipticSinhGordonOp {cH : ℝ} {U : Set ℝ²} {u S : ℝ² → ℝ} {x : ℝ²}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hS : ContDiffOn ℝ 2 S U) (hx : x ∈ U) :
    HasLineDerivAt ℝ (fun v ↦ ellipticSinhGordonOp cH v x)
      (ellipticSinhGordonLinearizedOp cH u S x) u S :=
  hasLineDerivAt_ellipticSinhGordonOp_of_contDiffAt (hu.contDiffAt (hU.mem_nhds hx))
    (hS.contDiffAt (hU.mem_nhds hx))

/-- Evaluating `frechetDirDeriv (ellipticSinhGordonOp cH)` on `C²` functions over an open `U`. -/
theorem frechetDirDeriv_ellipticSinhGordonOp {cH : ℝ} {U : Set ℝ²} {u S : ℝ² → ℝ} {x : ℝ²}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hS : ContDiffOn ℝ 2 S U) (hx : x ∈ U) :
    frechetDirDeriv (ellipticSinhGordonOp cH) u S x =
      ellipticSinhGordonLinearizedOp cH u S x :=
  (hasLineDerivAt_ellipticSinhGordonOp hU hu hS hx).lineDeriv

/-- Characterization of `C²` symmetries of the elliptic sinh-Gordon equation on an open set `U`:
`IsPDESymmetryOn (ellipticSinhGordonOp cH) u S U` holds if and only if
`S_{xx} + S_{yy} + 4 H² cosh(2u) S = 0` pointwise on `U`. -/
theorem isPDESymmetryOn_ellipticSinhGordonOp_iff {cH : ℝ} {U : Set ℝ²} {u S : ℝ² → ℝ}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hS : ContDiffOn ℝ 2 S U) :
    IsPDESymmetryOn (ellipticSinhGordonOp cH) u S U ↔
      ∀ x ∈ U,
        MinimalSurface.partialXX S x + MinimalSurface.partialYY S x +
          4 * cH ^ 2 * Real.cosh (2 * u x) * S x = 0 :=
  isPDESymmetryOn_iff_of_hasLineDerivAt fun _ hx ↦ hasLineDerivAt_ellipticSinhGordonOp hU hu hS hx

/-- Addition closure of `C²` elliptic sinh-Gordon symmetries on an open set `U`. -/
theorem IsPDESymmetryOn.ellipticSinhGordonOp_add {cH : ℝ} {U : Set ℝ²} {u S₁ S₂ : ℝ² → ℝ}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hS₁ : ContDiffOn ℝ 2 S₁ U)
    (hS₂ : ContDiffOn ℝ 2 S₂ U) (h₁ : IsPDESymmetryOn (ellipticSinhGordonOp cH) u S₁ U)
    (h₂ : IsPDESymmetryOn (ellipticSinhGordonOp cH) u S₂ U) :
    IsPDESymmetryOn (ellipticSinhGordonOp cH) u (S₁ + S₂) U := by
  refine h₁.add_of_hasLineDerivAt h₂ fun x hx ↦ ?_
  rw [frechetDirDeriv_ellipticSinhGordonOp hU hu hS₁ hx,
    frechetDirDeriv_ellipticSinhGordonOp hU hu hS₂ hx]
  refine (hasLineDerivAt_ellipticSinhGordonOp (cH := cH) hU hu (hS₁.add hS₂) hx).congr_deriv ?_
  have c1 := hS₁.contDiffAt (hU.mem_nhds hx)
  have c2 := hS₂.contDiffAt (hU.mem_nhds hx)
  have hadd_eq : (fun y ↦ S₁ y + S₂ y) = S₁ + (1 : ℝ) • S₂ := by ext y; simp
  rw [ellipticSinhGordonLinearizedOp_apply, ellipticSinhGordonLinearizedOp_apply,
    ellipticSinhGordonLinearizedOp_apply, hadd_eq, partialXX_add_smul c1 c2,
    partialYY_add_smul c1 c2]; ring

/-- The zero conformal factor `u = 0` (modeling a right circular CMC cylinder in isometric
curvature-line coordinates) solves `ellipticSinhGordonOp cH` on all of `ℝ²`. -/
theorem isPDESolutionOn_ellipticSinhGordonOp_zero (cH : ℝ) :
    IsPDESolutionOn (ellipticSinhGordonOp cH) (fun _ ↦ 0) Set.univ :=
  fun _ _ ↦ by simp [ellipticSinhGordonOp]

/-- Dispersive Fourier–hyperbolic symmetry mode
`S_{H,k}(x₀, x₁) = cosh(k x₁) cos(√(k² + 4 H²) x₀)` for the elliptic sinh-Gordon equation around
the CMC cylinder conformal factor `u = 0`. -/
noncomputable def cmcCylinderSymmetryMode (cH : ℝ) (k : ℝ) (x : ℝ²) : ℝ :=
  Real.cosh (k * x 1) * Real.cos (Real.sqrt (k ^ 2 + 4 * cH ^ 2) * x 0)
/-- Unfolding identity for `cmcCylinderSymmetryMode`. -/
@[simp, grind =] theorem cmcCylinderSymmetryMode_apply (cH k : ℝ) (x : ℝ²) :
    cmcCylinderSymmetryMode cH k x =
      Real.cosh (k * x 1) * Real.cos (Real.sqrt (k ^ 2 + 4 * cH ^ 2) * x 0) := by rfl

/-- Real-analytic smoothness (`ContDiff ℝ ⊤`) of `cmcCylinderSymmetryMode cH k` on `ℝ²`. -/
theorem contDiff_cmcCylinderSymmetryMode (cH k : ℝ) :
    ContDiff ℝ ⊤ (cmcCylinderSymmetryMode cH k) :=
  (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_coord1)).mul
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_coord0))

private theorem hasDerivAt_cosh_mul (k t : ℝ) :
    HasDerivAt (fun s ↦ Real.cosh (k * s)) (k * Real.sinh (k * t)) t :=
  ((Real.hasDerivAt_cosh (k * t)).comp t
    (((hasDerivAt_id' t).const_mul k).congr_deriv (mul_one k))).congr_deriv (mul_comm _ _)

private theorem hasDerivAt_mul_sinh_mul (k t : ℝ) :
    HasDerivAt (fun s ↦ k * Real.sinh (k * s)) (k ^ 2 * Real.cosh (k * t)) t :=
  (((Real.hasDerivAt_sinh (k * t)).comp t
    (((hasDerivAt_id' t).const_mul k).congr_deriv (mul_one k))).const_mul k).congr_deriv (by ring)

/-- Second partial `∂_{xx}` of `cmcCylinderSymmetryMode cH k`. -/
theorem partialXX_cmcCylinderSymmetryMode (cH k : ℝ) (x : ℝ²) :
    MinimalSurface.partialXX (cmcCylinderSymmetryMode cH k) x =
      -(k ^ 2 + 4 * cH ^ 2) * cmcCylinderSymmetryMode cH k x := by
  let freq := Real.sqrt (k ^ 2 + 4 * cH ^ 2)
  have hswap : cmcCylinderSymmetryMode cH k =
      fun y : ℝ² ↦ Real.cos (freq * y 0) * Real.cosh (k * y 1) :=
    funext fun _ ↦ mul_comm _ _
  rw [hswap, partialXX_prod_coords (hasDerivAt_cos_mul freq) (hasDerivAt_neg_mul_sin_mul freq)
    (hasDerivAt_cosh_mul k) x]
  have hfreq : freq ^ 2 = k ^ 2 + 4 * cH ^ 2 := Real.sq_sqrt (by positivity)
  rw [hfreq]; ring

/-- Second partial `∂_{yy}` of `cmcCylinderSymmetryMode cH k`. -/
theorem partialYY_cmcCylinderSymmetryMode (cH k : ℝ) (x : ℝ²) :
    MinimalSurface.partialYY (cmcCylinderSymmetryMode cH k) x =
      k ^ 2 * cmcCylinderSymmetryMode cH k x := by
  let freq := Real.sqrt (k ^ 2 + 4 * cH ^ 2)
  have hswap : cmcCylinderSymmetryMode cH k =
      fun y : ℝ² ↦ Real.cos (freq * y 0) * Real.cosh (k * y 1) :=
    funext fun _ ↦ mul_comm _ _
  rw [hswap, partialYY_prod_coords (hasDerivAt_cos_mul freq) (hasDerivAt_cosh_mul k)
    (hasDerivAt_mul_sinh_mul k) x]; ring

/-- Every `cmcCylinderSymmetryMode cH k` (`k ∈ ℝ`) is a PDE symmetry of
`ellipticSinhGordonOp cH` around `u = 0` on `ℝ²`. -/
theorem isPDESymmetryOn_cmcCylinderSymmetryMode (cH k : ℝ) :
    IsPDESymmetryOn (ellipticSinhGordonOp cH) (fun _ ↦ 0) (cmcCylinderSymmetryMode cH k)
      Set.univ := by
  rw [isPDESymmetryOn_ellipticSinhGordonOp_iff isOpen_univ contDiffOn_const
    ((contDiff_cmcCylinderSymmetryMode cH k).contDiffOn.of_le le_top)]
  intro x _
  rw [partialXX_cmcCylinderSymmetryMode, partialYY_cmcCylinderSymmetryMode]
  simp only [mul_zero, Real.cosh_zero, mul_one]; ring

/-- **Infinite symmetry family for the elliptic sinh-Gordon equation on the CMC cylinder**: for
every `cH : ℝ`, `ellipticSinhGordonOp cH` possesses infinitely many distinct `C²` symmetries around
`u = 0` on `ℝ²`. -/
theorem hasInfinitelyManyPDESymmetriesOn_ellipticSinhGordonOp_zero (cH : ℝ) :
    HasInfinitelyManyPDESymmetriesOn (ellipticSinhGordonOp cH) (fun _ ↦ 0) Set.univ := by
  refine hasInfinitelyManyPDESymmetriesOn_of_family
    (fun n : ℕ ↦ cmcCylinderSymmetryMode cH (n : ℝ))
    (fun n ↦ (contDiff_cmcCylinderSymmetryMode cH (n : ℝ)).contDiffOn.of_le le_top)
    (fun n ↦ isPDESymmetryOn_cmcCylinderSymmetryMode cH (n : ℝ))
    (Set.mem_univ (WithLp.toLp 2 ![0, 1])) ?_
  have hmono : StrictMono (fun n : ℕ ↦ cmcCylinderSymmetryMode cH (n : ℝ)
      (WithLp.toLp 2 ![0, 1])) := fun m n hmn ↦ by
    dsimp only
    simp only [cmcCylinderSymmetryMode, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, mul_one, Real.cos_zero]
    exact strictMonoOn_cosh_Ici_zero (Nat.cast_nonneg m) (Nat.cast_nonneg n)
      (Nat.cast_lt.mpr hmn)
  exact hmono.injective

/-! ### Hyperbolic sine-Gordon PDE, Fréchet linearization, and pseudosphere symmetries -/

/-- Planar hyperbolic sine-Gordon PDE operator
`F_ρ(u) = u_{xx} - u_{yy} - (1 / ρ²) sin(u) cos(u)` governing pseudospherical surfaces of constant
Gaussian curvature `-1 / ρ²` in curvature-line coordinates. -/
noncomputable def sineGordonOp (ρ : ℝ) (u : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  MinimalSurface.partialXX u x - MinimalSurface.partialYY u x -
    (1 / ρ ^ 2) * Real.sin (u x) * Real.cos (u x)
/-- Unfolding identity for `sineGordonOp`. -/
@[simp, grind =] theorem sineGordonOp_apply (ρ : ℝ) (u : ℝ² → ℝ) (x : ℝ²) :
    sineGordonOp ρ u x =
      MinimalSurface.partialXX u x - MinimalSurface.partialYY u x -
        (1 / ρ ^ 2) * Real.sin (u x) * Real.cos (u x) := by rfl

/-- Linearized hyperbolic sine-Gordon operator
`L_{ρ,u}(S) = S_{xx} - S_{yy} - (1 / ρ²) cos(2u) S`. -/
noncomputable def sineGordonLinearizedOp (ρ : ℝ) (u S : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  MinimalSurface.partialXX S x - MinimalSurface.partialYY S x -
    (1 / ρ ^ 2) * Real.cos (2 * u x) * S x
/-- Unfolding identity for `sineGordonLinearizedOp`. -/
@[simp, grind =] theorem sineGordonLinearizedOp_apply (ρ : ℝ) (u S : ℝ² → ℝ) (x : ℝ²) :
    sineGordonLinearizedOp ρ u S x =
      MinimalSurface.partialXX S x - MinimalSurface.partialYY S x -
        (1 / ρ ^ 2) * Real.cos (2 * u x) * S x := by rfl

/-- Pointwise directional Fréchet derivative of `sineGordonOp ρ` at `C²` functions `u` and `S`. -/
theorem hasLineDerivAt_sineGordonOp_of_contDiffAt {ρ : ℝ} {u S : ℝ² → ℝ} {x : ℝ²}
    (hu : ContDiffAt ℝ 2 u x) (hS : ContDiffAt ℝ 2 S x) :
    HasLineDerivAt ℝ (fun v ↦ sineGordonOp ρ v x) (sineGordonLinearizedOp ρ u S x) u S := by
  have hsc : HasDerivAt (fun z : ℝ ↦ (1 / ρ ^ 2) * Real.sin z * Real.cos z)
      ((1 / ρ ^ 2) * Real.cos (2 * u x)) (u x) :=
    (((Real.hasDerivAt_sin (u x)).const_mul (1 / ρ ^ 2)).mul
      (Real.hasDerivAt_cos (u x))).congr_deriv (by rw [Real.cos_two_mul']; ring)
  have hnonlin := hasLineDerivAt_comp_eval (u := u) (S := S) (x := x) hsc
  exact HasDerivAt.fun_sub
    (HasDerivAt.fun_sub (hasLineDerivAt_partialXX hu hS) (hasLineDerivAt_partialYY hu hS)) hnonlin

/-- Directional Fréchet derivative of `sineGordonOp ρ` on an open domain `U ⊆ ℝ²` for `C²`
functions `u` and `S`. -/
theorem hasLineDerivAt_sineGordonOp {ρ : ℝ} {U : Set ℝ²} {u S : ℝ² → ℝ} {x : ℝ²}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hS : ContDiffOn ℝ 2 S U) (hx : x ∈ U) :
    HasLineDerivAt ℝ (fun v ↦ sineGordonOp ρ v x) (sineGordonLinearizedOp ρ u S x) u S :=
  hasLineDerivAt_sineGordonOp_of_contDiffAt (hu.contDiffAt (hU.mem_nhds hx))
    (hS.contDiffAt (hU.mem_nhds hx))

/-- Evaluating `frechetDirDeriv (sineGordonOp ρ)` on `C²` functions over an open set `U`. -/
theorem frechetDirDeriv_sineGordonOp {ρ : ℝ} {U : Set ℝ²} {u S : ℝ² → ℝ} {x : ℝ²}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hS : ContDiffOn ℝ 2 S U) (hx : x ∈ U) :
    frechetDirDeriv (sineGordonOp ρ) u S x = sineGordonLinearizedOp ρ u S x :=
  (hasLineDerivAt_sineGordonOp hU hu hS hx).lineDeriv

/-- Characterization of `C²` symmetries of the hyperbolic sine-Gordon equation on an open `U`:
`IsPDESymmetryOn (sineGordonOp ρ) u S U` holds if and only if
`S_{xx} - S_{yy} = (1 / ρ²) cos(2u) S` pointwise on `U`. -/
theorem isPDESymmetryOn_sineGordonOp_iff {ρ : ℝ} {U : Set ℝ²} {u S : ℝ² → ℝ} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hS : ContDiffOn ℝ 2 S U) :
    IsPDESymmetryOn (sineGordonOp ρ) u S U ↔
      ∀ x ∈ U,
        MinimalSurface.partialXX S x - MinimalSurface.partialYY S x =
          (1 / ρ ^ 2) * Real.cos (2 * u x) * S x := by
  rw [isPDESymmetryOn_iff_of_hasLineDerivAt fun _ hx ↦ hasLineDerivAt_sineGordonOp hU hu hS hx]
  exact forall₂_congr fun _ _ ↦ sub_eq_zero

/-- Addition closure of `C²` hyperbolic sine-Gordon symmetries on an open set `U`. -/
theorem IsPDESymmetryOn.sineGordonOp_add {ρ : ℝ} {U : Set ℝ²} {u S₁ S₂ : ℝ² → ℝ} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hS₁ : ContDiffOn ℝ 2 S₁ U) (hS₂ : ContDiffOn ℝ 2 S₂ U)
    (h₁ : IsPDESymmetryOn (sineGordonOp ρ) u S₁ U)
    (h₂ : IsPDESymmetryOn (sineGordonOp ρ) u S₂ U) :
    IsPDESymmetryOn (sineGordonOp ρ) u (S₁ + S₂) U := by
  refine h₁.add_of_hasLineDerivAt h₂ fun x hx ↦ ?_
  rw [frechetDirDeriv_sineGordonOp hU hu hS₁ hx, frechetDirDeriv_sineGordonOp hU hu hS₂ hx]
  refine (hasLineDerivAt_sineGordonOp (ρ := ρ) hU hu (hS₁.add hS₂) hx).congr_deriv ?_
  have c1 := hS₁.contDiffAt (hU.mem_nhds hx)
  have c2 := hS₂.contDiffAt (hU.mem_nhds hx)
  have hadd_eq : (fun y ↦ S₁ y + S₂ y) = S₁ + (1 : ℝ) • S₂ := by ext y; simp
  rw [sineGordonLinearizedOp_apply, sineGordonLinearizedOp_apply, sineGordonLinearizedOp_apply,
    hadd_eq, partialXX_add_smul c1 c2, partialYY_add_smul c1 c2]; ring

/-- Open right half-plane `{x ∈ ℝ² | 0 < x₀}` parameterizing Beltrami's pseudosphere away from its
cuspidal rim `x₀ = 0`. -/
def pseudosphereDomain : Set ℝ² := {x : ℝ² | 0 < x 0}
/-- Unfolding identity for `pseudosphereDomain`. -/
theorem pseudosphereDomain_def : pseudosphereDomain = {x : ℝ² | 0 < x 0} := by rfl
/-- Membership characterization for `pseudosphereDomain`. -/
@[simp, grind =] theorem mem_pseudosphereDomain_iff {x : ℝ²} :
    x ∈ pseudosphereDomain ↔ 0 < x 0 := by rfl
/-- `pseudosphereDomain` is open in `ℝ²`. -/
theorem isOpen_pseudosphereDomain : IsOpen pseudosphereDomain :=
  isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous

/-- Curvature-line Chebyshev half-angle `u_ρ(x₀, x₁) = arccos(tanh(x₀ / ρ))` of Beltrami's
pseudosphere of radius `ρ > 0`. -/
noncomputable def pseudosphereAngle (ρ : ℝ) (x : ℝ²) : ℝ := Real.arccos (Real.tanh (x 0 / ρ))
/-- Unfolding identity for `pseudosphereAngle`. -/
@[simp, grind =] theorem pseudosphereAngle_apply (ρ : ℝ) (x : ℝ²) :
    pseudosphereAngle ρ x = Real.arccos (Real.tanh (x 0 / ρ)) := by rfl

/-- Global real-analytic smoothness (`ContDiff ℝ ⊤`) of `pseudosphereAngle ρ` on `ℝ²`. -/
theorem contDiff_pseudosphereAngle (ρ : ℝ) : ContDiff ℝ ⊤ (pseudosphereAngle ρ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (Real.contDiffAt_arccos (neg_one_lt_tanh _).ne' (tanh_lt_one _).ne).comp x
    (contDiff_real_tanh.comp (contDiff_coord0.div_const ρ)).contDiffAt

/-- Real-analytic smoothness (`ContDiffOn ℝ ⊤`) of `pseudosphereAngle ρ` on `pseudosphereDomain`. -/
theorem contDiffOn_pseudosphereAngle (ρ : ℝ) :
    ContDiffOn ℝ ⊤ (pseudosphereAngle ρ) pseudosphereDomain :=
  (contDiff_pseudosphereAngle ρ).contDiffOn

/-- On `pseudosphereDomain` (`x₀ > 0`) for `ρ > 0`, `pseudosphereAngle ρ x` lies strictly in the
open acute quadrant `(0, π / 2)`. -/
theorem pseudosphereAngle_bounds {ρ : ℝ} (hρ : 0 < ρ) {x : ℝ²} (hx : x ∈ pseudosphereDomain) :
    0 < pseudosphereAngle ρ x ∧ pseudosphereAngle ρ x < Real.pi / 2 := by
  have htanh_pos : 0 < Real.tanh (x 0 / ρ) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (div_pos hx hρ)) (Real.cosh_pos _)
  exact ⟨Real.arccos_pos.mpr (tanh_lt_one _), Real.arccos_lt_pi_div_two.mpr htanh_pos⟩

/-- Cosine identity `cos(pseudosphereAngle ρ x) = tanh(x₀ / ρ)`. -/
@[grind =] theorem cos_pseudosphereAngle (ρ : ℝ) (x : ℝ²) :
    Real.cos (pseudosphereAngle ρ x) = Real.tanh (x 0 / ρ) :=
  Real.cos_arccos (neg_one_lt_tanh _).le (tanh_lt_one _).le

/-- Sine identity `sin(pseudosphereAngle ρ x) = (cosh(x₀ / ρ))⁻¹`. -/
@[grind =] theorem sin_pseudosphereAngle (ρ : ℝ) (x : ℝ²) :
    Real.sin (pseudosphereAngle ρ x) = (Real.cosh (x 0 / ρ))⁻¹ := by
  rw [pseudosphereAngle_apply, Real.sin_arccos, one_sub_tanh_sq, one_div, ← inv_pow,
    Real.sqrt_sq (inv_nonneg.mpr (Real.cosh_pos _).le)]

private theorem hasDerivAt_div_const_id (ρ t : ℝ) : HasDerivAt (fun s : ℝ ↦ s / ρ) (1 / ρ) t :=
  ((hasDerivAt_id' t).div_const ρ).congr_deriv rfl

private theorem hasDerivAt_arccos_tanh (s : ℝ) :
    HasDerivAt (fun t ↦ Real.arccos (Real.tanh t)) (-(Real.cosh s)⁻¹) s := by
  have hc : 0 < Real.cosh s := Real.cosh_pos s
  have hcomp := (Real.hasDerivAt_arccos (neg_one_lt_tanh s).ne' (tanh_lt_one s).ne).comp s
    (hasDerivAt_real_tanh_sech_sq s)
  refine hcomp.congr_deriv ?_
  have hsq : 1 - Real.tanh s ^ 2 = ((Real.cosh s)⁻¹) ^ 2 := by
    rw [one_sub_tanh_sq, one_div, ← inv_pow]
  rw [hsq, Real.sqrt_sq (inv_nonneg.mpr hc.le)]
  field_simp [hc.ne']

private theorem hasDerivAt_pseudosphere_profile (ρ t : ℝ) :
    HasDerivAt (fun s ↦ Real.arccos (Real.tanh (s / ρ))) (-(1 / ρ) * (Real.cosh (t / ρ))⁻¹) t := by
  have h := (hasDerivAt_arccos_tanh (t / ρ)).comp t (hasDerivAt_div_const_id ρ t)
  exact h.congr_deriv (by ring)

private theorem hasDerivAt_pseudosphere_profile_deriv1 (ρ t : ℝ) :
    HasDerivAt (fun s ↦ -(1 / ρ) * (Real.cosh (s / ρ))⁻¹)
      ((1 / ρ ^ 2) * (Real.sinh (t / ρ) / Real.cosh (t / ρ) ^ 2)) t := by
  have hcosh := (Real.hasDerivAt_cosh (t / ρ)).comp t (hasDerivAt_div_const_id ρ t)
  refine ((hcosh.inv (Real.cosh_pos (t / ρ)).ne').const_mul (-(1 / ρ))).congr_deriv ?_
  dsimp only [Function.comp_apply]
  field_simp [(Real.cosh_pos (t / ρ)).ne']

/-- First partial `∂_x` of `pseudosphereAngle ρ`. -/
theorem partialX_pseudosphereAngle (ρ : ℝ) (x : ℝ²) :
    MinimalSurface.partialX (pseudosphereAngle ρ) x = -(1 / ρ) * (Real.cosh (x 0 / ρ))⁻¹ := by
  unfold pseudosphereAngle
  exact partialX_coord0_only x (hasDerivAt_pseudosphere_profile ρ (x 0))

/-- First partial `∂_y` of `pseudosphereAngle ρ` vanishes identically. -/
@[simp, grind =] theorem partialY_pseudosphereAngle (ρ : ℝ) (x : ℝ²) :
    MinimalSurface.partialY (pseudosphereAngle ρ) x = 0 := by
  unfold pseudosphereAngle
  simpa using partialY_prod_coords x (hasDerivAt_pseudosphere_profile ρ (x 0))
    (hasDerivAt_const (x 1) (1 : ℝ))

/-- Second partial `∂_{xx}` of `pseudosphereAngle ρ`. -/
theorem partialXX_pseudosphereAngle (ρ : ℝ) (x : ℝ²) :
    MinimalSurface.partialXX (pseudosphereAngle ρ) x =
      (1 / ρ ^ 2) * (Real.sinh (x 0 / ρ) / Real.cosh (x 0 / ρ) ^ 2) := by
  unfold pseudosphereAngle
  exact partialXX_coord0_only (hasDerivAt_pseudosphere_profile ρ)
    (hasDerivAt_pseudosphere_profile_deriv1 ρ) x

/-- Second partial `∂_{yy}` of `pseudosphereAngle ρ` vanishes identically. -/
@[simp, grind =] theorem partialYY_pseudosphereAngle (ρ : ℝ) (x : ℝ²) :
    MinimalSurface.partialYY (pseudosphereAngle ρ) x = 0 := by
  unfold pseudosphereAngle
  exact partialYY_coord0_only (hasDerivAt_pseudosphere_profile ρ) x

/-- For any `ρ > 0`, `pseudosphereAngle ρ` solves the hyperbolic sine-Gordon PDE on
`pseudosphereDomain`. -/
theorem isPDESolutionOn_pseudosphereAngle {ρ : ℝ} (hρ : 0 < ρ) :
    IsPDESolutionOn (sineGordonOp ρ) (pseudosphereAngle ρ) pseudosphereDomain := by
  intro x _
  rw [sineGordonOp_apply, partialXX_pseudosphereAngle, partialYY_pseudosphereAngle,
    sin_pseudosphereAngle, cos_pseudosphereAngle, Real.tanh_eq_sinh_div_cosh]
  field_simp [hρ.ne', (Real.cosh_pos (x 0 / ρ)).ne']; ring

/-- Bäcklund-linearized symmetry mode
`S_{ρ,θ}(x₀, x₁) = (cosh θ - tanh(x₀ / ρ)) exp((x₀ cosh θ + x₁ sinh θ) / ρ)` for the hyperbolic
sine-Gordon equation around `pseudosphereAngle ρ`. -/
noncomputable def pseudosphereSymmetryMode (ρ θ : ℝ) (x : ℝ²) : ℝ :=
  (Real.cosh θ - Real.tanh (x 0 / ρ)) *
    Real.exp ((x 0 * Real.cosh θ + x 1 * Real.sinh θ) / ρ)
/-- Unfolding identity for `pseudosphereSymmetryMode`. -/
@[simp, grind =] theorem pseudosphereSymmetryMode_apply (ρ θ : ℝ) (x : ℝ²) :
    pseudosphereSymmetryMode ρ θ x =
      (Real.cosh θ - Real.tanh (x 0 / ρ)) *
        Real.exp ((x 0 * Real.cosh θ + x 1 * Real.sinh θ) / ρ) := by rfl

/-- Global real-analytic smoothness (`ContDiff ℝ ⊤`) of `pseudosphereSymmetryMode ρ θ` on `ℝ²`. -/
theorem contDiff_pseudosphereSymmetryMode (ρ θ : ℝ) :
    ContDiff ℝ ⊤ (pseudosphereSymmetryMode ρ θ) :=
  (contDiff_const.sub (contDiff_real_tanh.comp (contDiff_coord0.div_const ρ))).mul
    (Real.contDiff_exp.comp
      (((contDiff_coord0.mul contDiff_const).add (contDiff_coord1.mul contDiff_const)).div_const ρ))

private theorem pseudosphereSymmetryMode_eq_prod (ρ θ : ℝ) (y : ℝ²) :
    pseudosphereSymmetryMode ρ θ y =
      darbouXMode (Real.cosh θ) (y 0 / ρ) * Real.exp ((Real.sinh θ / ρ) * y 1) := by
  rw [pseudosphereSymmetryMode_apply, darbouXMode, mul_assoc, ← Real.exp_add]
  congr 2; ring

private theorem hasDerivAt_darbouXMode_div (c ρ t : ℝ) :
    HasDerivAt (fun s ↦ darbouXMode c (s / ρ)) ((1 / ρ) * darbouXModeDeriv1 c (t / ρ)) t := by
  have h := (hasDerivAt_darbouXMode c (t / ρ)).comp t (hasDerivAt_div_const_id ρ t)
  exact h.congr_deriv (by ring)

private theorem hasDerivAt_darbouXModeDeriv1_div (c ρ t : ℝ) :
    HasDerivAt (fun s ↦ (1 / ρ) * darbouXModeDeriv1 c (s / ρ))
      ((1 / ρ ^ 2) * darbouXModeDeriv2 c (t / ρ)) t :=
  (((hasDerivAt_darbouXModeDeriv1 c (t / ρ)).comp t
    (hasDerivAt_div_const_id ρ t)).const_mul (1 / ρ)).congr_deriv (by ring)

/-- Second partial `∂_{xx}` of `pseudosphereSymmetryMode ρ θ`. -/
theorem partialXX_pseudosphereSymmetryMode (ρ θ : ℝ) (x : ℝ²) :
    MinimalSurface.partialXX (pseudosphereSymmetryMode ρ θ) x =
      (1 / ρ ^ 2) * (Real.cosh θ ^ 2 - 2 * (1 - Real.tanh (x 0 / ρ) ^ 2)) *
        pseudosphereSymmetryMode ρ θ x := by
  have hprod : pseudosphereSymmetryMode ρ θ = fun y : ℝ² ↦
      darbouXMode (Real.cosh θ) (y 0 / ρ) * Real.exp ((Real.sinh θ / ρ) * y 1) :=
    funext (pseudosphereSymmetryMode_eq_prod ρ θ)
  rw [hprod, partialXX_prod_coords (hasDerivAt_darbouXMode_div (Real.cosh θ) ρ)
    (hasDerivAt_darbouXModeDeriv1_div (Real.cosh θ) ρ)
    (hasDerivAt_exp_mul (Real.sinh θ / ρ)) x, darbouXModeDeriv2]; ring

/-- Second partial `∂_{yy}` of `pseudosphereSymmetryMode ρ θ`. -/
theorem partialYY_pseudosphereSymmetryMode (ρ θ : ℝ) (x : ℝ²) :
    MinimalSurface.partialYY (pseudosphereSymmetryMode ρ θ) x =
      (Real.sinh θ / ρ) ^ 2 * pseudosphereSymmetryMode ρ θ x := by
  have hprod : pseudosphereSymmetryMode ρ θ = fun y : ℝ² ↦
      darbouXMode (Real.cosh θ) (y 0 / ρ) * Real.exp ((Real.sinh θ / ρ) * y 1) :=
    funext (pseudosphereSymmetryMode_eq_prod ρ θ)
  rw [hprod, partialYY_prod_coords (hasDerivAt_darbouXMode_div (Real.cosh θ) ρ)
    (hasDerivAt_exp_mul (Real.sinh θ / ρ)) (hasDerivAt_mul_exp_mul (Real.sinh θ / ρ)) x]; ring

/-- For any `ρ > 0` and spectral parameter `θ ∈ ℝ`, `pseudosphereSymmetryMode ρ θ` is a PDE
symmetry of `sineGordonOp ρ` around `pseudosphereAngle ρ` on `pseudosphereDomain`. -/
theorem isPDESymmetryOn_pseudosphereSymmetryMode {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    IsPDESymmetryOn (sineGordonOp ρ) (pseudosphereAngle ρ) (pseudosphereSymmetryMode ρ θ)
      pseudosphereDomain := by
  rw [isPDESymmetryOn_sineGordonOp_iff isOpen_pseudosphereDomain
    ((contDiffOn_pseudosphereAngle ρ).of_le le_top)
    ((contDiff_pseudosphereSymmetryMode ρ θ).contDiffOn.of_le le_top)]
  intro x _
  rw [partialXX_pseudosphereSymmetryMode, partialYY_pseudosphereSymmetryMode,
    Real.cos_two_mul, cos_pseudosphereAngle, Real.cosh_sq θ]
  field_simp [hρ.ne']; ring

/-- **Infinite symmetry family for the hyperbolic sine-Gordon equation on the pseudosphere**: for
every `ρ > 0`, `sineGordonOp ρ` possesses infinitely many distinct `C²` symmetries around
`pseudosphereAngle ρ` on `pseudosphereDomain`. -/
theorem hasInfinitelyManyPDESymmetriesOn_pseudosphereAngle {ρ : ℝ} (hρ : 0 < ρ) :
    HasInfinitelyManyPDESymmetriesOn (sineGordonOp ρ) (pseudosphereAngle ρ) pseudosphereDomain := by
  let x₀ : ℝ² := WithLp.toLp 2 ![ρ, 0]
  have hx₀ : x₀ ∈ pseudosphereDomain := by simpa [pseudosphereDomain, x₀] using hρ
  refine hasInfinitelyManyPDESymmetriesOn_of_family
    (fun n : ℕ ↦ pseudosphereSymmetryMode ρ (n : ℝ))
    (fun n ↦ (contDiff_pseudosphereSymmetryMode ρ (n : ℝ)).contDiffOn.of_le le_top)
    (fun n ↦ isPDESymmetryOn_pseudosphereSymmetryMode hρ (n : ℝ))
    hx₀ ?_
  have heval : ∀ n : ℕ, pseudosphereSymmetryMode ρ (n : ℝ) x₀ =
      (Real.cosh (n : ℝ) - Real.tanh 1) * Real.exp (Real.cosh (n : ℝ)) := fun n ↦ by
    simp only [pseudosphereSymmetryMode, x₀, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, div_self hρ.ne', zero_mul, add_zero,
      mul_div_cancel_left₀ _ hρ.ne']
  have hmono : StrictMono (fun n : ℕ ↦ pseudosphereSymmetryMode ρ (n : ℝ) x₀) := by
    intro m n hmn
    dsimp only
    rw [heval m, heval n]
    have hcm_lt : Real.cosh (m : ℝ) < Real.cosh (n : ℝ) :=
      strictMonoOn_cosh_Ici_zero (Nat.cast_nonneg m) (Nat.cast_nonneg n) (Nat.cast_lt.mpr hmn)
    have h1_le : 1 ≤ Real.cosh (m : ℝ) := by
      nlinarith [Real.cosh_sq (m : ℝ), sq_nonneg (Real.sinh (m : ℝ)), Real.cosh_pos (m : ℝ)]
    have ht1 : Real.tanh 1 < 1 := tanh_lt_one 1
    exact mul_lt_mul'' (by linarith) (Real.exp_lt_exp.mpr hcm_lt)
      (by linarith) (Real.exp_pos _).le
  exact hmono.injective

end Papers.arxiv_2406_05997
