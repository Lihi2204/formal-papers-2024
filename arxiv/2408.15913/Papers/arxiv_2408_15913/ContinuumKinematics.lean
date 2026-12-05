module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondrej Maxian, Aleksandar Donev, "A
   simulation platform for slender, semiflexible, and inextensible fibers with Brownian
   hydrodynamics and steric repulsion", arXiv:2408.15913 (v2; initial submission v1),
   https://arxiv.org/abs/2408.15913v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuum Kinematics and Saddle-Point Formulation for Inextensible Fibers

Deterministic continuum equations of motion, inextensible kinematics, virtual-work adjoint,
Euler-beam line tension, and continuum saddle-point dynamics of slender semiflexible filaments in
`EuclideanSpace ℝ (Fin 3)` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_15913.cross3`: Euclidean 3D cross product on `EuclideanSpace ℝ (Fin 3)` with
  `@[simp, grind =]` algebraic, inner-product, Lagrange triple-product, and calculus APIs.
* `Papers.arxiv_2408_15913.bendingEnergy`, `Papers.arxiv_2408_15913.bendingForceDensity`,
  `Papers.arxiv_2408_15913.SatisfiesFreeFiberBC`, `hasDerivAt_bendingEnergy`,
  `firstVariation_eq_neg_bendingForce_iff_freeFiberBC`: continuum bending energy, fourth-derivative
  force density, and variational characterization of free-fiber boundary conditions.
* `Papers.arxiv_2408_15913.IsInextensible`, `inner_deriv_unit_eq_zero`,
  `orthogonal_unit_iff_exists_cross3`, `kinematicOp`: unit-speed arclength constraint, tangent
  rotation rates, and midpoint-anchored kinematic operator $\mathcal{K}$.
* `Papers.arxiv_2408_15913.l2CurveInner`, `kinematicAdjoint`,
  `l2CurveInner_kinematicOp_eq_adjoint`, `kinematicAdjointPaperFormula`,
  `kinematicAdjointPaperFormula_not_adjoint_counterexample`, `kinematicAdjoint_eq_zero_iff`:
  exact $L^2([0, L])$ adjoint $\mathcal{K}^*$, straight-fiber counterexample for the single-branch
  formula, and sharp zero-locus equivalence on $\mathcal{K}^* \lambda = 0$.
* `Papers.arxiv_2408_15913.exists_lineTension_of_virtualWork`,
  `virtualWork_iff_freeEnd_of_not_straight`, `virtualWork_iff_equalEnds_of_straight`: equivalence
  between $\mathcal{K}^* \lambda = 0$ and $\lambda = \partial_s(T \tau)$ for curved and straight
  fibers.
* `Papers.arxiv_2408_15913.IsSymmetricPositiveDefiniteMobility`,
  `SolvesContinuumSaddlePoint`, `continuumSaddlePoint_unique`,
  `IsSymmetricPositiveDefiniteSuspensionMobility`, `SolvesMultiFiberSaddlePoint`,
  `multiFiberSaddlePoint_unique`, `circularArcFiber`, `coupledSuspensionMobility`,
  `multiFiber_circularArc_instantiation`: single-fiber and coupled $F$-fiber continuum saddle-point
  uniqueness and concrete curved circular-arc instantiations ($F \ge 2$).

## Source correspondence

* Section 2.1: `bendingEnergy`, `bendingForceDensity`, `SatisfiesFreeFiberBC`,
  `firstVariation_eq_neg_bendingForce_iff_freeFiberBC`, `IsSymmetricPositiveDefiniteMobility`,
  `IsInextensible`.
* Section 2.1.1 (`\label{eq:TauCross}`,
  lines 273–276): `inner_deriv_unit_eq_zero`, `orthogonal_unit_iff_exists_cross3`, `kinematicOp`,
  `kinematicAdjoint`, `l2CurveInner_kinematicOp_eq_adjoint`, `kinematicAdjoint_eq_zero_iff`,
  `exists_lineTension_of_virtualWork`, `virtualWork_iff_freeEnd_of_not_straight`,
  `virtualWork_iff_equalEnds_of_straight`.
* Section 2.1.2 (`\label{eq:SPC}`, lines 277–287): `SolvesContinuumSaddlePoint`,
  `continuumSaddlePoint_unique`, `SolvesMultiFiberSaddlePoint`, `multiFiberSaddlePoint_unique`,
  `circularArcFiber_saddlePoint_instantiation`, `multiFiber_circularArc_instantiation`.

## Formalization notes

* In Section 2.1.1 (`\label{eq:Powerz}`, line 265, and line 273 of `arXiv:2408.15913v2`),
  substituting `\label{eq:Kdef}` into `\label{eq:Vwork}` replaces the midpoint lower integration
  limit $L/2$ with $0$, giving $(\mathcal{K}^* \lambda)_1(s) = \tau(s) \times \int_s^L \lambda$ on
  $[0, L]$. For `\label{eq:Kdef}`, the true $L^2$ adjoint has rotational component
  $\tau(s) \times (-\int_0^s \lambda)$ on $[0, L/2)$ and $\tau(s) \times \int_s^L \lambda$ on
  $[L/2, L]$ (`kinematicAdjoint`, `l2CurveInner_kinematicOp_eq_adjoint`);
  `kinematicAdjointPaperFormula_not_adjoint_counterexample` proves `0 ≠ -2` on a unit-speed
  straight fiber of length $L = 2$. Since $(\mathcal{K}^* \lambda)_2 = \int_0^L \lambda = 0$
  implies $-\int_0^s \lambda = \int_s^L \lambda$, the kernel $\mathcal{K}^* \lambda = 0$ is
  unchanged (`kinematicAdjoint_eq_zero_iff`).
-/

public section

noncomputable section

open MeasureTheory Set intervalIntegral
open scoped Matrix InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2408_15913

/-! ### Three-dimensional Euclidean cross product -/

/-- Three-dimensional Euclidean space $\mathbb{R}^3$ equipped with the $L^2$ inner product. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The Euclidean cross product $u \times v$ on `EuclideanSpace ℝ (Fin 3)`. -/
def cross3 (u v : Vec3) : Vec3 :=
  WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)

/-- Unfolding formula for `cross3` in terms of `WithLp` and `crossProduct`. -/
theorem cross3_def (u v : Vec3) :
    cross3 u v = WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v) := by rfl

/-- Coordinatewise formula for the Euclidean cross product at index $0$. -/
@[simp, grind =]
theorem cross3_apply_zero (u v : Vec3) : cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := by rfl

/-- Coordinatewise formula for the Euclidean cross product at index $1$. -/
@[simp, grind =]
theorem cross3_apply_one (u v : Vec3) : cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := by rfl

/-- Coordinatewise formula for the Euclidean cross product at index $2$. -/
@[simp, grind =]
theorem cross3_apply_two (u v : Vec3) : cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := by rfl

/-- Explicit three-component representation of `cross3`. -/
theorem cross3_eq_vec3 (u v : Vec3) :
    cross3 u v = !₂[u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] := by rfl

/-- The cross product of any vector with itself vanishes. -/
@[simp, grind =]
theorem cross3_self (u : Vec3) : cross3 u u = 0 := by ext i; fin_cases i <;> simp <;> ring

/-- The cross product with the zero vector on the left vanishes. -/
@[simp, grind =]
theorem zero_cross3 (v : Vec3) : cross3 0 v = 0 := by ext i; fin_cases i <;> simp

/-- The cross product with the zero vector on the right vanishes. -/
@[simp, grind =]
theorem cross3_zero (u : Vec3) : cross3 u 0 = 0 := by ext i; fin_cases i <;> simp

/-- Anticommutativity of the Euclidean cross product (`-(u × v) = v × u`). -/
@[simp, grind =]
theorem cross3_anticomm (u v : Vec3) : -cross3 u v = cross3 v u := by
  ext i; fin_cases i <;> simp <;> ring

/-- Swapping arguments of `cross3` negates the result. -/
theorem cross3_comm (u v : Vec3) : cross3 u v = -cross3 v u := by rw [← cross3_anticomm]

/-- Left additivity of `cross3`. -/
@[simp, grind =]
theorem add_cross3 (u₁ u₂ v : Vec3) : cross3 (u₁ + u₂) v = cross3 u₁ v + cross3 u₂ v := by
  ext i; fin_cases i <;> simp <;> ring

/-- Right additivity of `cross3`. -/
@[simp, grind =]
theorem cross3_add (u v₁ v₂ : Vec3) : cross3 u (v₁ + v₂) = cross3 u v₁ + cross3 u v₂ := by
  ext i; fin_cases i <;> simp <;> ring

/-- Left negation for `cross3`. -/
@[simp, grind =]
theorem neg_cross3 (u v : Vec3) : cross3 (-u) v = -cross3 u v := by
  ext i; fin_cases i <;> simp <;> ring

/-- Right negation for `cross3`. -/
@[simp, grind =]
theorem cross3_neg (u v : Vec3) : cross3 u (-v) = -cross3 u v := by
  ext i; fin_cases i <;> simp <;> ring

/-- Left subtraction for `cross3`. -/
@[simp, grind =]
theorem sub_cross3 (u₁ u₂ v : Vec3) : cross3 (u₁ - u₂) v = cross3 u₁ v - cross3 u₂ v := by
  ext i; fin_cases i <;> simp <;> ring

/-- Right subtraction for `cross3`. -/
@[simp, grind =]
theorem cross3_sub (u v₁ v₂ : Vec3) : cross3 u (v₁ - v₂) = cross3 u v₁ - cross3 u v₂ := by
  ext i; fin_cases i <;> simp <;> ring

/-- Left scalar linearity of `cross3`. -/
@[simp, grind =]
theorem smul_cross3 (c : ℝ) (u v : Vec3) : cross3 (c • u) v = c • cross3 u v := by
  ext i; fin_cases i <;> simp <;> ring

/-- Right scalar linearity of `cross3`. -/
@[simp, grind =]
theorem cross3_smul (c : ℝ) (u v : Vec3) : cross3 u (c • v) = c • cross3 u v := by
  ext i; fin_cases i <;> simp <;> ring

private lemma inner_vec3_eq (u v : Vec3) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

private lemma continuous_inner_vec3 {X : Type*} [TopologicalSpace X] {f g : X → Vec3}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x ↦ ⟪f x, g x⟫_ℝ) :=
  Continuous.inner (𝕜 := ℝ) (E := Vec3) hf hg

private lemma continuousOn_inner_vec3 {X : Type*} [TopologicalSpace X] {f g : X → Vec3}
    {s : Set X} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x ↦ ⟪f x, g x⟫_ℝ) s :=
  ContinuousOn.inner (𝕜 := ℝ) (E := Vec3) hf hg

private lemma intble {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : Continuous f) (a b : ℝ) : IntervalIntegrable f volume a b := hf.intervalIntegrable a b

/-- Orthogonality of `cross3 u v` to its first factor `u` on the left of the inner product. -/
@[simp, grind =]
theorem inner_cross3_self_left (u v : Vec3) : ⟪cross3 u v, u⟫_ℝ = 0 := by
  rw [inner_vec3_eq]; simp only [cross3_apply_zero, cross3_apply_one, cross3_apply_two]; ring

/-- Orthogonality of `cross3 u v` to its second factor `v` on the left of the inner product. -/
@[simp, grind =]
theorem inner_cross3_self_right (u v : Vec3) : ⟪cross3 u v, v⟫_ℝ = 0 := by
  rw [inner_vec3_eq]; simp only [cross3_apply_zero, cross3_apply_one, cross3_apply_two]; ring

/-- Orthogonality of `u` to `cross3 u v` on the right of the inner product. -/
@[simp, grind =]
theorem inner_self_cross3_left (u v : Vec3) : ⟪u, cross3 u v⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_cross3_self_left]

/-- Orthogonality of `v` to `cross3 u v` on the right of the inner product. -/
@[simp, grind =]
theorem inner_self_cross3_right (u v : Vec3) : ⟪v, cross3 u v⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_cross3_self_right]

/-- Cyclic scalar triple product identity $\langle u \times v, w \rangle =
\langle u, v \times w \rangle$. -/
theorem inner_cross3_left (u v w : Vec3) : ⟪cross3 u v, w⟫_ℝ = ⟪u, cross3 v w⟫_ℝ := by
  rw [inner_vec3_eq, inner_vec3_eq]
  simp only [cross3_apply_zero, cross3_apply_one, cross3_apply_two]; ring

/-- Cyclic scalar triple product identity shifting the cross product to the left slot. -/
theorem inner_cross3_right (u v w : Vec3) : ⟪u, cross3 v w⟫_ℝ = ⟪cross3 u v, w⟫_ℝ :=
  (inner_cross3_left u v w).symm

/-- Vector triple product identity $u \times (v \times w) =
\langle u, w \rangle v - \langle u, v \rangle w$. -/
@[simp, grind =]
theorem cross3_cross3 (u v w : Vec3) : cross3 u (cross3 v w) = ⟪u, w⟫_ℝ • v - ⟪u, v⟫_ℝ • w := by
  ext i; rw [inner_vec3_eq, inner_vec3_eq]; fin_cases i <;> simp <;> ring

/-- Lagrange quadruple identity $\langle u \times v, w \times x \rangle =
\langle u, w \rangle \langle v, x \rangle - \langle u, x \rangle \langle v, w \rangle$. -/
theorem inner_cross3_cross3 (u v w x : Vec3) :
    ⟪cross3 u v, cross3 w x⟫_ℝ = ⟪u, w⟫_ℝ * ⟪v, x⟫_ℝ - ⟪u, x⟫_ℝ * ⟪v, w⟫_ℝ := by
  rw [inner_cross3_left, cross3_cross3, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right]; ring

/-- Submultiplicative Euclidean norm bound $\|u \times v\| \le \|u\| \|v\|$. -/
theorem norm_cross3_le (u v : Vec3) : ‖cross3 u v‖ ≤ ‖u‖ * ‖v‖ := by
  have hsq : ‖cross3 u v‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_cross3_cross3,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm v u, mul_pow]
    nlinarith [sq_nonneg ⟪u, v⟫_ℝ]
  nlinarith [norm_nonneg (cross3 u v), mul_nonneg (norm_nonneg u) (norm_nonneg v)]

/-- Boundedness and bilinearity of the uncurried Euclidean cross product. -/
theorem isBoundedBilinearMap_cross3 :
    IsBoundedBilinearMap ℝ (fun p : Vec3 × Vec3 ↦ cross3 p.1 p.2) where
  add_left := add_cross3
  smul_left := smul_cross3
  add_right := cross3_add
  smul_right := cross3_smul
  bound := ⟨1, one_pos, fun x y ↦ by simpa [one_mul] using norm_cross3_le x y⟩

/-- Continuity of the cross product of two continuous vector-valued maps. -/
theorem continuous_cross3 {X : Type*} [TopologicalSpace X] {f g : X → Vec3}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x ↦ cross3 (f x) (g x)) :=
  isBoundedBilinearMap_cross3.continuous.comp (hf.prodMk hg)

/-- `ContDiff` regularity of the cross product of two smooth vector-valued maps. -/
theorem contDiff_cross3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → Vec3} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun x ↦ cross3 (f x) (g x)) :=
  isBoundedBilinearMap_cross3.contDiff.comp (hf.prodMk hg)

/-- Product rule for `HasDerivWithinAt` of the Euclidean cross product. -/
theorem hasDerivWithinAt_cross3 {f g : ℝ → Vec3} {f' g' : Vec3} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) (hg : HasDerivWithinAt g g' s t) :
    HasDerivWithinAt (fun u ↦ cross3 (f u) (g u)) (cross3 f' (g t) + cross3 (f t) g') s t := by
  have h := (isBoundedBilinearMap_cross3.hasFDerivAt (f t, g t)).comp_hasFDerivWithinAt t
    (hf.hasFDerivWithinAt.prodMk hg.hasFDerivWithinAt)
  simpa [Function.comp_def, add_comm] using h.hasDerivWithinAt

/-- Product rule for `HasDerivAt` of the Euclidean cross product. -/
theorem hasDerivAt_cross3 {f g : ℝ → Vec3} {f' g' : Vec3} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun u ↦ cross3 (f u) (g u)) (cross3 f' (g t) + cross3 (f t) g') t := by
  simpa only [← hasDerivWithinAt_univ] using
    hasDerivWithinAt_cross3 hf.hasDerivWithinAt hg.hasDerivWithinAt

/-- Commuting `cross3` with interval integration on the right factor. -/
theorem cross3_intervalIntegral_right (u : Vec3) {f : ℝ → Vec3} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    cross3 u (∫ s in a..b, f s) = ∫ s in a..b, cross3 u (f s) := by
  let L : Vec3 →L[ℝ] Vec3 := isBoundedBilinearMap_cross3.toContinuousLinearMap u
  simpa [L] using (L.intervalIntegral_comp_comm hf).symm

/-! ### Bending energy, bending force density, and free-fiber boundary conditions -/

/-- Continuum Euler-Bernoulli bending energy $\mathcal{E}^{(\kappa)}[X] =
\frac{\kappa}{2} \int_0^L \langle \partial_s^2 X(s), \partial_s^2 X(s) \rangle \, ds$ of a
filament centerline $X : \mathbb{R} \to \mathbb{R}^3$ of length $L$ and bending stiffness
$\kappa$. -/
def bendingEnergy (κ L : ℝ) (X : ℝ → Vec3) : ℝ :=
  (κ / 2) * ∫ s in (0 : ℝ)..L, ⟪iteratedDeriv 2 X s, iteratedDeriv 2 X s⟫_ℝ

/-- Unfolding formula for `bendingEnergy`. -/
theorem bendingEnergy_def (κ L : ℝ) (X : ℝ → Vec3) :
    bendingEnergy κ L X =
      (κ / 2) * ∫ s in (0 : ℝ)..L, ⟪iteratedDeriv 2 X s, iteratedDeriv 2 X s⟫_ℝ := by rfl

/-- Pointwise continuum bending force density $f^{(\kappa)}(s) = -\kappa \partial_s^4 X(s)$. -/
def bendingForceDensity (κ : ℝ) (X : ℝ → Vec3) (s : ℝ) : Vec3 :=
  -(κ • iteratedDeriv 4 X s)

/-- Pointwise evaluation formula for `bendingForceDensity`. -/
@[simp, grind =]
theorem bendingForceDensity_apply (κ : ℝ) (X : ℝ → Vec3) (s : ℝ) :
    bendingForceDensity κ X s = -(κ • iteratedDeriv 4 X s) := by rfl

/-- Natural free-fiber boundary conditions $\partial_s^2 X(0) = \partial_s^2 X(L) = 0$ and
$\partial_s^3 X(0) = \partial_s^3 X(L) = 0$ at the two filament endpoints. -/
def SatisfiesFreeFiberBC (L : ℝ) (X : ℝ → Vec3) : Prop :=
  iteratedDeriv 2 X 0 = 0 ∧ iteratedDeriv 2 X L = 0 ∧
    iteratedDeriv 3 X 0 = 0 ∧ iteratedDeriv 3 X L = 0

/-- Characterization of `SatisfiesFreeFiberBC` as vanishing second and third derivatives at
$0$ and $L$. -/
@[simp, grind =]
theorem satisfiesFreeFiberBC_iff (L : ℝ) (X : ℝ → Vec3) :
    SatisfiesFreeFiberBC L X ↔
      iteratedDeriv 2 X 0 = 0 ∧ iteratedDeriv 2 X L = 0 ∧
        iteratedDeriv 3 X 0 = 0 ∧ iteratedDeriv 3 X L = 0 := Iff.rfl

private lemma integral_inner_deriv_right {a b : ℝ} {u u' v v' : ℝ → Vec3}
    (hu : ∀ s, HasDerivAt u (u' s) s) (hv : ∀ s, HasDerivAt v (v' s) s)
    (hu' : Continuous u') (hv' : Continuous v') :
    (∫ s in a..b, ⟪u s, v' s⟫_ℝ) =
      ⟪u b, v b⟫_ℝ - ⟪u a, v a⟫_ℝ - ∫ s in a..b, ⟪u' s, v s⟫_ℝ := by
  have huc : Continuous u := Differentiable.continuous fun s ↦ (hu s).differentiableAt
  have hvc : Continuous v := Differentiable.continuous fun s ↦ (hv s).differentiableAt
  have hprod : ∀ x ∈ uIcc a b,
      HasDerivAt (fun s ↦ ⟪u s, v s⟫_ℝ) (⟪u x, v' x⟫_ℝ + ⟪u' x, v x⟫_ℝ) x :=
    fun x _ ↦ (hu x).inner ℝ (hv x)
  have hi1 := intble (continuous_inner_vec3 huc hv') a b
  have hi2 := intble (continuous_inner_vec3 hu' hvc) a b
  have hftc := integral_eq_sub_of_hasDerivAt hprod (hi1.add hi2)
  rw [integral_add hi1 hi2] at hftc
  linarith

/-- Exact first-variation formula for the continuum bending energy with boundary terms: for
$C^4$ centerline $X$ and $C^2$ perturbation $\eta$, differentiating
$\varepsilon \mapsto \mathcal{E}^{(\kappa)}[X + \varepsilon \eta]$ at $\varepsilon = 0$ yields
boundary terms at $s = 0, L$ plus $\int_0^L \langle \kappa \partial_s^4 X(s), \eta(s) \rangle$. -/
theorem hasDerivAt_bendingEnergy (κ L : ℝ) {X η : ℝ → Vec3}
    (hX : ContDiff ℝ 4 X) (hη : ContDiff ℝ 2 η) :
    HasDerivAt (fun ε : ℝ ↦ bendingEnergy κ L (fun s ↦ X s + ε • η s))
      (κ * (⟪iteratedDeriv 2 X L, deriv η L⟫_ℝ - ⟪iteratedDeriv 2 X 0, deriv η 0⟫_ℝ -
          ⟪iteratedDeriv 3 X L, η L⟫_ℝ + ⟪iteratedDeriv 3 X 0, η 0⟫_ℝ) +
        ∫ s in (0 : ℝ)..L, ⟪κ • iteratedDeriv 4 X s, η s⟫_ℝ) 0 := by
  have h2_add : ∀ (ε s : ℝ), iteratedDeriv 2 (fun t ↦ X t + ε • η t) s =
      iteratedDeriv 2 X s + ε • iteratedDeriv 2 η s := by
    intro ε s
    have hX2 : ContDiffAt ℝ (2 : ℕ) X s := (hX.of_le (by norm_num)).contDiffAt
    have hη2 : ContDiffAt ℝ (2 : ℕ) (fun t ↦ ε • η t) s :=
      ((contDiff_const (c := ε)).smul hη).contDiffAt
    have hsmul : iteratedDeriv 2 (fun t ↦ ε • η t) s = ε • iteratedDeriv 2 η s := by
      rw [← iteratedDerivWithin_univ,
        iteratedDerivWithin_fun_const_smul (Set.mem_univ s) uniqueDiffOn_univ ε
          hη.contDiffAt.contDiffWithinAt, iteratedDerivWithin_univ]
    rw [iteratedDeriv_fun_add hX2 hη2, hsmul]
  have hfunc : (fun ε : ℝ ↦ bendingEnergy κ L (fun s ↦ X s + ε • η s)) =
      fun ε : ℝ ↦ (κ / 2) * ((∫ s in (0 : ℝ)..L, ⟪iteratedDeriv 2 X s, iteratedDeriv 2 X s⟫_ℝ) +
        ε * (2 * ∫ s in (0 : ℝ)..L, ⟪iteratedDeriv 2 X s, iteratedDeriv 2 η s⟫_ℝ) +
        ε ^ 2 * ∫ s in (0 : ℝ)..L, ⟪iteratedDeriv 2 η s, iteratedDeriv 2 η s⟫_ℝ) := by
    ext ε; rw [bendingEnergy_def]; congr 1
    have hX2c : Continuous (iteratedDeriv 2 X) := hX.continuous_iteratedDeriv 2 (by norm_num)
    have hη2c : Continuous (iteratedDeriv 2 η) := hη.continuous_iteratedDeriv 2 (by norm_num)
    have hiXX := intble (continuous_inner_vec3 hX2c hX2c) 0 L
    have hiXη := intble (continuous_inner_vec3 hX2c hη2c) 0 L
    have hiηη := intble (continuous_inner_vec3 hη2c hη2c) 0 L
    have hexp : ∀ s, ⟪iteratedDeriv 2 (fun t ↦ X t + ε • η t) s,
        iteratedDeriv 2 (fun t ↦ X t + ε • η t) s⟫_ℝ =
        ⟪iteratedDeriv 2 X s, iteratedDeriv 2 X s⟫_ℝ +
          ε * (2 * ⟪iteratedDeriv 2 X s, iteratedDeriv 2 η s⟫_ℝ) +
          ε ^ 2 * ⟪iteratedDeriv 2 η s, iteratedDeriv 2 η s⟫_ℝ := fun s ↦ by
      rw [h2_add, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm (iteratedDeriv 2 η s) (iteratedDeriv 2 X s)]; ring
    simp_rw [hexp]
    rw [integral_add (hiXX.add ((hiXη.const_mul 2).const_mul ε)) (hiηη.const_mul (ε ^ 2)),
      integral_add hiXX ((hiXη.const_mul 2).const_mul ε),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hquad : HasDerivAt
      (fun ε : ℝ ↦ (κ / 2) * ((∫ s in (0 : ℝ)..L, ⟪iteratedDeriv 2 X s, iteratedDeriv 2 X s⟫_ℝ) +
        ε * (2 * ∫ s in (0 : ℝ)..L, ⟪iteratedDeriv 2 X s, iteratedDeriv 2 η s⟫_ℝ) +
        ε ^ 2 * ∫ s in (0 : ℝ)..L, ⟪iteratedDeriv 2 η s, iteratedDeriv 2 η s⟫_ℝ))
      (κ * ∫ s in (0 : ℝ)..L, ⟪iteratedDeriv 2 X s, iteratedDeriv 2 η s⟫_ℝ) 0 := by
    have hd1 := (hasDerivAt_const 0
      (∫ s in (0 : ℝ)..L, ⟪iteratedDeriv 2 X s, iteratedDeriv 2 X s⟫_ℝ)).fun_add
      ((hasDerivAt_id' 0).mul_const
        (2 * ∫ s in (0 : ℝ)..L, ⟪iteratedDeriv 2 X s, iteratedDeriv 2 η s⟫_ℝ))
    have hd2 := (hasDerivAt_pow 2 (0 : ℝ)).mul_const
      (∫ s in (0 : ℝ)..L, ⟪iteratedDeriv 2 η s, iteratedDeriv 2 η s⟫_ℝ)
    convert (hd1.fun_add hd2).const_mul (κ / 2) using 1; ring
  rw [hfunc]; convert hquad using 1
  have hX2d : ∀ s, HasDerivAt (iteratedDeriv 2 X) (iteratedDeriv 3 X s) s := fun s ↦ by
    rw [congrFun (iteratedDeriv_succ (n := 2) (f := X)) s]
    exact (hX.differentiable_iteratedDeriv 2 (by norm_num) s).hasDerivAt
  have hX3d : ∀ s, HasDerivAt (iteratedDeriv 3 X) (iteratedDeriv 4 X s) s := fun s ↦ by
    rw [congrFun (iteratedDeriv_succ (n := 3) (f := X)) s]
    exact (hX.differentiable_iteratedDeriv 3 (by norm_num) s).hasDerivAt
  have hη1d : ∀ s, HasDerivAt (deriv η) (iteratedDeriv 2 η s) s := fun s ↦ by
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    have hd1 := hη.differentiable_iteratedDeriv 1 (by norm_num)
    rw [iteratedDeriv_one] at hd1; exact (hd1 s).hasDerivAt
  have hη0d : ∀ s, HasDerivAt η (deriv η s) s := fun s ↦ by
    have hd0 := hη.differentiable_iteratedDeriv 0 (by norm_num)
    rw [iteratedDeriv_zero] at hd0; exact (hd0 s).hasDerivAt
  have hη1c : Continuous (deriv η) := by
    simpa [iteratedDeriv_one] using hη.continuous_iteratedDeriv 1 (by norm_num)
  have hibp1 := integral_inner_deriv_right hX2d hη1d
    (hX.continuous_iteratedDeriv 3 (by norm_num)) (hη.continuous_iteratedDeriv 2 (by norm_num))
    (a := 0) (b := L)
  have hibp2 := integral_inner_deriv_right hX3d hη0d
    (hX.continuous_iteratedDeriv 4 (by norm_num)) hη1c (a := 0) (b := L)
  have hsmul_int : (∫ s in (0 : ℝ)..L, ⟪κ • iteratedDeriv 4 X s, η s⟫_ℝ) =
      κ * ∫ s in (0 : ℝ)..L, ⟪iteratedDeriv 4 X s, η s⟫_ℝ := by
    simp_rw [real_inner_smul_left]; exact intervalIntegral.integral_const_mul κ _
  rw [hsmul_int, hibp1, hibp2]; ring

private def cubicHermiteVec3 (L : ℝ) (v₀ w₀ vL wL : Vec3) (s : ℝ) : Vec3 :=
  (1 - 3 * (s / L) ^ 2 + 2 * (s / L) ^ 3) • v₀ +
    ((s / L) - 2 * (s / L) ^ 2 + (s / L) ^ 3) • (L • w₀) +
    (3 * (s / L) ^ 2 - 2 * (s / L) ^ 3) • vL +
    (-(s / L) ^ 2 + (s / L) ^ 3) • (L • wL)

private lemma cubicHermiteVec3_spec {L : ℝ} (hL : 0 < L) (v₀ w₀ vL wL : Vec3) :
    ContDiff ℝ 2 (cubicHermiteVec3 L v₀ w₀ vL wL) ∧
      cubicHermiteVec3 L v₀ w₀ vL wL 0 = v₀ ∧
      cubicHermiteVec3 L v₀ w₀ vL wL L = vL ∧
      deriv (cubicHermiteVec3 L v₀ w₀ vL wL) 0 = w₀ ∧
      deriv (cubicHermiteVec3 L v₀ w₀ vL wL) L = wL := by
  have hLne : L ≠ 0 := hL.ne'
  have hd_all : ∀ s : ℝ, HasDerivAt (cubicHermiteVec3 L v₀ w₀ vL wL)
      (((-6 * (s / L) + 6 * (s / L) ^ 2) * (1 / L)) • v₀ +
        ((1 - 4 * (s / L) + 3 * (s / L) ^ 2) * (1 / L)) • (L • w₀) +
        ((6 * (s / L) - 6 * (s / L) ^ 2) * (1 / L)) • vL +
        ((-2 * (s / L) + 3 * (s / L) ^ 2) * (1 / L)) • (L • wL)) s := by
    intro s; unfold cubicHermiteVec3
    have ht : HasDerivAt (fun u : ℝ ↦ u / L) (1 / L) s := (hasDerivAt_id' s).div_const L
    have hp2 : HasDerivAt (fun u : ℝ ↦ (u / L) ^ 2) ((2 : ℕ) * (s / L) ^ 1 * (1 / L)) s :=
      ht.pow 2
    have hp3 : HasDerivAt (fun u : ℝ ↦ (u / L) ^ 3) ((3 : ℕ) * (s / L) ^ 2 * (1 / L)) s :=
      ht.pow 3
    have d1 := (((hasDerivAt_const s (1 : ℝ)).fun_sub (hp2.const_mul 3)).fun_add
      (hp3.const_mul 2)).smul_const v₀
    have d2 := ((ht.fun_sub (hp2.const_mul 2)).fun_add hp3).smul_const (L • w₀)
    have d3 := ((hp2.const_mul 3).fun_sub (hp3.const_mul 2)).smul_const vL
    have d4 := (hp2.fun_neg.fun_add hp3).smul_const (L • wL)
    convert ((d1.fun_add d2).fun_add d3).fun_add d4 using 1
    ext i; simp; ring
  refine ⟨by unfold cubicHermiteVec3; fun_prop, by ext i; simp [cubicHermiteVec3],
    by ext i; simp [cubicHermiteVec3, div_self hLne]; ring, ?_, ?_⟩
  · rw [(hd_all 0).deriv]; ext i; simp [div_eq_mul_inv, hLne]
  · rw [(hd_all L).deriv]; ext i; simp [div_self hLne]; field_simp [hLne]; ring

/-- Variational characterization of the free-fiber boundary conditions: for $0 < L$, $\kappa \ne 0$,
and a $C^4$ centerline $X$, the first variation of the bending energy equals
$-\int_0^L \langle f^{(\kappa)}(s), \eta(s) \rangle \, ds$ for *all* $C^2$ variations $\eta$
if and only if $X$ satisfies the natural free-fiber boundary conditions at $s = 0$ and $s = L$. -/
theorem firstVariation_eq_neg_bendingForce_iff_freeFiberBC {κ L : ℝ} (hL : 0 < L) (hκ : κ ≠ 0)
    {X : ℝ → Vec3} (hX : ContDiff ℝ 4 X) :
    (∀ η : ℝ → Vec3, ContDiff ℝ 2 η →
      deriv (fun ε : ℝ ↦ bendingEnergy κ L (fun s ↦ X s + ε • η s)) 0 =
        -∫ s in (0 : ℝ)..L, ⟪bendingForceDensity κ X s, η s⟫_ℝ) ↔
      SatisfiesFreeFiberBC L X := by
  have hbulk : ∀ η : ℝ → Vec3,
      -∫ s in (0 : ℝ)..L, ⟪bendingForceDensity κ X s, η s⟫_ℝ =
        ∫ s in (0 : ℝ)..L, ⟪κ • iteratedDeriv 4 X s, η s⟫_ℝ := fun η ↦ by
    simp_rw [bendingForceDensity_apply, inner_neg_left, intervalIntegral.integral_neg, neg_neg]
  constructor
  · intro hvar
    let η₀ := cubicHermiteVec3 L
      (iteratedDeriv 3 X 0) (-iteratedDeriv 2 X 0) (-iteratedDeriv 3 X L) (iteratedDeriv 2 X L)
    obtain ⟨hη, h0, hL0, hd0, hdL⟩ := cubicHermiteVec3_spec hL
      (iteratedDeriv 3 X 0) (-iteratedDeriv 2 X 0) (-iteratedDeriv 3 X L) (iteratedDeriv 2 X L)
    have hd := (hasDerivAt_bendingEnergy κ L hX hη).deriv
    have heq := hvar η₀ hη; rw [hbulk] at heq
    have hmul : κ * (⟪iteratedDeriv 2 X L, deriv η₀ L⟫_ℝ - ⟪iteratedDeriv 2 X 0, deriv η₀ 0⟫_ℝ -
        ⟪iteratedDeriv 3 X L, η₀ L⟫_ℝ + ⟪iteratedDeriv 3 X 0, η₀ 0⟫_ℝ) = 0 := by linarith
    have hbnd := (mul_eq_zero.mp hmul).resolve_left hκ
    dsimp only [η₀] at hbnd; rw [h0, hL0, hd0, hdL] at hbnd
    simp only [inner_neg_right, sub_neg_eq_add, real_inner_self_eq_norm_sq] at hbnd
    have n20 := sq_nonneg ‖iteratedDeriv 2 X 0‖; have n2L := sq_nonneg ‖iteratedDeriv 2 X L‖
    have n30 := sq_nonneg ‖iteratedDeriv 3 X 0‖; have n3L := sq_nonneg ‖iteratedDeriv 3 X L‖
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)),
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)),
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)),
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))⟩
  · rintro ⟨h20, h2L, h30, h3L⟩ η hη
    rw [(hasDerivAt_bendingEnergy κ L hX hη).deriv, hbulk, h20, h2L, h30, h3L]; simp

/-! ### Inextensibility constraint and tangent rotation rate -/

/-- Arclength inextensibility predicate $\langle \partial_s X(s), \partial_s X(s) \rangle = 1$
for all $s \in [0, L]$. -/
def IsInextensible (L : ℝ) (X : ℝ → Vec3) : Prop := ∀ s ∈ Icc 0 L, ⟪deriv X s, deriv X s⟫_ℝ = 1

/-- Unfolding equivalence for `IsInextensible`. -/
@[simp, grind =]
theorem isInextensible_iff (L : ℝ) (X : ℝ → Vec3) :
    IsInextensible L X ↔ ∀ s ∈ Icc 0 L, ⟪deriv X s, deriv X s⟫_ℝ = 1 := Iff.rfl

/-- Equivalence between `IsInextensible L X` and unit Euclidean tangent norm $\|\partial_s X\| = 1$
on $[0, L]$. -/
theorem isInextensible_iff_norm_eq_one (L : ℝ) (X : ℝ → Vec3) :
    IsInextensible L X ↔ ∀ s ∈ Icc 0 L, ‖deriv X s‖ = 1 := by
  refine forall₂_congr fun s _ ↦ ?_; rw [real_inner_self_eq_norm_sq]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg (deriv X s)], fun h ↦ by rw [h, one_pow]⟩

/-- Differentiating $\langle \tau(t'), \tau(t') \rangle = 1$ gives
$\langle \partial_t \tau(t), \tau(t) \rangle = 0$. -/
theorem inner_deriv_unit_eq_zero {τ : ℝ → Vec3} {t : ℝ}
    (hdiff : DifferentiableAt ℝ τ t) (hunit : ∀ t', ⟪τ t', τ t'⟫_ℝ = 1) :
    ⟪deriv τ t, τ t⟫_ℝ = 0 := by
  have hd : HasDerivAt (fun t' ↦ ⟪τ t', τ t'⟫_ℝ) (⟪τ t, deriv τ t⟫_ℝ + ⟪deriv τ t, τ t⟫_ℝ) t :=
    hdiff.hasDerivAt.inner ℝ hdiff.hasDerivAt
  rw [funext hunit] at hd
  linarith [hd.unique (hasDerivAt_const t (1 : ℝ)), real_inner_comm (τ t) (deriv τ t)]

/-- Explicit reconstruction formula $v = (\tau \times v) \times \tau$ for $v \perp \tau$ with
$\|\tau\| = 1$. -/
theorem eq_cross3_of_orthogonal_unit {τ v : Vec3} (hτ : ‖τ‖ = 1) (hv : ⟪v, τ⟫_ℝ = 0) :
    v = cross3 (cross3 τ v) τ := by
  have hv' : ⟪τ, v⟫_ℝ = 0 := by rw [real_inner_comm, hv]
  rw [cross3_comm (cross3 τ v) τ, cross3_cross3, hv', zero_smul, zero_sub,
    neg_neg, real_inner_self_eq_norm_sq, hτ, one_pow, one_smul]

/-- For unit $\tau \in \mathbb{R}^3$, $v \perp \tau$ holds iff $v = \Omega \times \tau$ for some
$\Omega \in \mathbb{R}^3$. -/
theorem orthogonal_unit_iff_exists_cross3 {τ : Vec3} (hτ : ‖τ‖ = 1) (v : Vec3) :
    ⟪v, τ⟫_ℝ = 0 ↔ ∃ Ω : Vec3, v = cross3 Ω τ :=
  ⟨fun hv ↦ ⟨cross3 τ v, eq_cross3_of_orthogonal_unit hτ hv⟩,
    by rintro ⟨Ω, rfl⟩; exact inner_cross3_self_right Ω τ⟩

/-! ### Midpoint-anchored kinematic operator $\mathcal{K}$ -/

/-- Midpoint-anchored continuum kinematic operator
$(\mathcal{K}(\Omega, U_{\mathrm{MP}}))(s) = U_{\mathrm{MP}} +
\int_{L/2}^s (\Omega(s') \times \tau(s')) \, ds'$. -/
def kinematicOp (L : ℝ) (τ Ω : ℝ → Vec3) (Ump : Vec3) (s : ℝ) : Vec3 :=
  Ump + ∫ s' in (L / 2)..s, cross3 (Ω s') (τ s')

/-- Pointwise evaluation formula for `kinematicOp`. -/
@[simp, grind =]
theorem kinematicOp_apply (L : ℝ) (τ Ω : ℝ → Vec3) (Ump : Vec3) (s : ℝ) :
    kinematicOp L τ Ω Ump s = Ump + ∫ s' in (L / 2)..s, cross3 (Ω s') (τ s') := by rfl

/-- Evaluating `kinematicOp` at the midpoint $s = L / 2$ recovers $U_{\mathrm{MP}}$. -/
@[grind =]
theorem kinematicOp_midpoint (L : ℝ) (τ Ω : ℝ → Vec3) (Ump : Vec3) :
    kinematicOp L τ Ω Ump (L / 2) = Ump := by simp [kinematicOp]

/-- Continuity of `kinematicOp` for continuous $\tau$ and $\Omega$. -/
theorem continuous_kinematicOp (L : ℝ) {τ Ω : ℝ → Vec3} (hτ : Continuous τ) (hΩ : Continuous Ω)
    (Ump : Vec3) : Continuous (kinematicOp L τ Ω Ump) :=
  continuous_const.add (intervalIntegral.continuous_primitive
    (fun a b ↦ intble (continuous_cross3 hΩ hτ) a b) (L / 2))

/-- Fundamental theorem of calculus for `kinematicOp`:
$\partial_s (\mathcal{K}(\Omega, U_{\mathrm{MP}}))(s) = \Omega(s) \times \tau(s)$. -/
theorem hasDerivAt_kinematicOp (L : ℝ) {τ Ω : ℝ → Vec3} (hτ : Continuous τ) (hΩ : Continuous Ω)
    (Ump : Vec3) (s : ℝ) : HasDerivAt (kinematicOp L τ Ω Ump) (cross3 (Ω s) (τ s)) s := by
  have hc : Continuous (fun s' ↦ cross3 (Ω s') (τ s')) := continuous_cross3 hΩ hτ
  exact (integral_hasDerivAt_right (intble hc (L / 2) s)
    (hc.stronglyMeasurableAtFilter volume (𝓝 s)) hc.continuousAt).const_add Ump

/-- Arclength derivative formula `deriv (kinematicOp L τ Ω Ump) s = cross3 (Ω s) (τ s)`. -/
@[simp, grind =]
theorem deriv_kinematicOp (L : ℝ) {τ Ω : ℝ → Vec3} (hτ : Continuous τ) (hΩ : Continuous Ω)
    (Ump : Vec3) (s : ℝ) : deriv (kinematicOp L τ Ω Ump) s = cross3 (Ω s) (τ s) :=
  (hasDerivAt_kinematicOp L hτ hΩ Ump s).deriv

/-- Infinitesimal inextensibility $\langle \partial_s (\mathcal{K}(\Omega, U_{\mathrm{MP}}))(s),
\tau(s) \rangle = 0$. -/
theorem inner_deriv_kinematicOp_tangent (L : ℝ) {τ Ω : ℝ → Vec3}
    (hτ : Continuous τ) (hΩ : Continuous Ω) (Ump : Vec3) (s : ℝ) :
    ⟪deriv (kinematicOp L τ Ω Ump) s, τ s⟫_ℝ = 0 := by
  rw [deriv_kinematicOp L hτ hΩ Ump s, inner_cross3_self_right]

/-- Gauge invariance of `kinematicOp` under shifts $\Omega \mapsto \Omega + \varphi \tau$. -/
theorem kinematicOp_add_smul_tangent (L : ℝ) (τ Ω : ℝ → Vec3) (φ : ℝ → ℝ) (Ump : Vec3) :
    kinematicOp L τ (fun s ↦ Ω s + φ s • τ s) Ump = kinematicOp L τ Ω Ump := by
  ext s i; simp [kinematicOp]

/-! ### Virtual work, exact $L^2$ adjoint $\mathcal{K}^*$, and Euler-beam line tension -/

/-- Continuum $L^2([0, L]; \mathbb{R}^3)$ inner product $\int_0^L \langle u(s), v(s) \rangle$. -/
def l2CurveInner (L : ℝ) (u v : ℝ → Vec3) : ℝ := ∫ s in (0 : ℝ)..L, ⟪u s, v s⟫_ℝ

/-- Unfolding formula for `l2CurveInner`. -/
@[simp, grind =]
theorem l2CurveInner_apply (L : ℝ) (u v : ℝ → Vec3) :
    l2CurveInner L u v = ∫ s in (0 : ℝ)..L, ⟪u s, v s⟫_ℝ := by rfl

/-- Symmetry of the continuum $L^2([0, L]; \mathbb{R}^3)$ inner product. -/
theorem l2CurveInner_comm (L : ℝ) (u v : ℝ → Vec3) : l2CurveInner L u v = l2CurveInner L v u := by
  simp_rw [l2CurveInner_apply, real_inner_comm]

/-- Exact $L^2([0, L])$ adjoint $\mathcal{K}^*[\tau] \lambda$ of the midpoint-anchored kinematic
operator `kinematicOp L τ`. -/
def kinematicAdjoint (L : ℝ) (τ lam : ℝ → Vec3) : (ℝ → Vec3) × Vec3 :=
  (fun s ↦ if s < L / 2 then cross3 (τ s) (-(∫ s' in (0 : ℝ)..s, lam s'))
      else cross3 (τ s) (∫ s' in s..L, lam s'), ∫ s in (0 : ℝ)..L, lam s)

/-- Rotational component formula for `kinematicAdjoint`. -/
@[simp, grind =]
theorem kinematicAdjoint_fst_apply (L : ℝ) (τ lam : ℝ → Vec3) (s : ℝ) :
    (kinematicAdjoint L τ lam).1 s =
      if s < L / 2 then cross3 (τ s) (-(∫ s' in (0 : ℝ)..s, lam s'))
      else cross3 (τ s) (∫ s' in s..L, lam s') := by rfl

/-- Translational component formula for `kinematicAdjoint`. -/
@[simp, grind =]
theorem kinematicAdjoint_snd (L : ℝ) (τ lam : ℝ → Vec3) :
    (kinematicAdjoint L τ lam).2 = ∫ s in (0 : ℝ)..L, lam s := by rfl

/-- Single-branch formula $(\tau(s) \times \int_s^L \lambda(s') \, ds', \int_0^L \lambda(s) \, ds)$
obtained when integrating from $0$ rather than from $L/2$. -/
def kinematicAdjointPaperFormula (L : ℝ) (τ lam : ℝ → Vec3) : (ℝ → Vec3) × Vec3 :=
  (fun s ↦ cross3 (τ s) (∫ s' in s..L, lam s'), ∫ s in (0 : ℝ)..L, lam s)

/-- Rotational component of `kinematicAdjointPaperFormula`. -/
@[simp, grind =]
theorem kinematicAdjointPaperFormula_fst_apply (L : ℝ) (τ lam : ℝ → Vec3) (s : ℝ) :
    (kinematicAdjointPaperFormula L τ lam).1 s = cross3 (τ s) (∫ s' in s..L, lam s') := by rfl

/-- Translational component of `kinematicAdjointPaperFormula`. -/
@[simp, grind =]
theorem kinematicAdjointPaperFormula_snd (L : ℝ) (τ lam : ℝ → Vec3) :
    (kinematicAdjointPaperFormula L τ lam).2 = ∫ s in (0 : ℝ)..L, lam s := by rfl

private lemma integral_inner_primitive_upper (a b : ℝ) {f g : ℝ → Vec3}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ s in a..b, ⟪f s, ∫ u in a..s, g u⟫_ℝ) =
      ∫ s in a..b, ⟪∫ u in s..b, f u, g s⟫_ℝ := by
  let F : ℝ → Vec3 := fun s ↦ ∫ u in b..s, f u
  let G : ℝ → Vec3 := fun s ↦ ∫ u in a..s, g u
  have hFd : ∀ s, HasDerivAt F (f s) s := fun s ↦
    integral_hasDerivAt_right (intble hf b s)
      (hf.stronglyMeasurableAtFilter volume (𝓝 s)) hf.continuousAt
  have hGd : ∀ s, HasDerivAt G (g s) s := fun s ↦
    integral_hasDerivAt_right (intble hg a s)
      (hg.stronglyMeasurableAtFilter volume (𝓝 s)) hg.continuousAt
  have hibp := integral_inner_deriv_right hGd hFd hg hf (a := a) (b := b)
  have hFb : F b = 0 := by simp [F]
  have hGa : G a = 0 := by simp [G]
  have h1 : (∫ s in a..b, ⟪G s, f s⟫_ℝ) = ∫ s in a..b, ⟪f s, ∫ u in a..s, g u⟫_ℝ :=
    integral_congr fun s _ ↦ by simp [G, real_inner_comm]
  have h2 : -(∫ s in a..b, ⟪g s, F s⟫_ℝ) = ∫ s in a..b, ⟪∫ u in s..b, f u, g s⟫_ℝ := by
    rw [← intervalIntegral.integral_neg]
    refine integral_congr fun s _ ↦ ?_
    dsimp only [F]
    rw [real_inner_comm, ← inner_neg_left, integral_symm s b, neg_neg]
  rw [← h1, hibp, hFb, hGa, inner_zero_right, inner_zero_left, sub_zero, zero_sub, h2]

private lemma integral_inner_primitive_lower (a b : ℝ) {f g : ℝ → Vec3}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ s in a..b, ⟪f s, ∫ u in b..s, g u⟫_ℝ) =
      ∫ s in a..b, ⟪-(∫ u in a..s, f u), g s⟫_ℝ := by
  rw [integral_symm b a, integral_inner_primitive_upper b a hf hg]
  conv_rhs => rw [integral_symm b a]
  congr 1
  exact integral_congr fun s _ ↦ by rw [integral_symm a s]

private lemma continuous_cross3_tailIntegral (L : ℝ) {τ lam : ℝ → Vec3}
    (hτ : Continuous τ) (hlam : Continuous lam) :
    Continuous (fun s ↦ cross3 (τ s) (∫ s' in s..L, lam s')) := by
  let P : ℝ → Vec3 := fun s ↦ -(∫ s' in L..s, lam s')
  have hP : Continuous P :=
    (intervalIntegral.continuous_primitive (fun a b ↦ intble hlam a b) L).neg
  have heq : (fun s ↦ cross3 (τ s) (∫ s' in s..L, lam s')) = fun s ↦ cross3 (τ s) (P s) := by
    ext s i
    have hs : ∫ s' in s..L, lam s' = P s := integral_symm L s
    rw [hs]
  rw [heq]; exact continuous_cross3 hτ hP

/-- Exact $L^2$ adjoint identity
$\langle \lambda, \mathcal{K}(\Omega, U_{\mathrm{MP}}) \rangle_{L^2} =
\langle (\mathcal{K}^* \lambda)_1, \Omega \rangle_{L^2} +
\langle (\mathcal{K}^* \lambda)_2, U_{\mathrm{MP}} \rangle$ for the midpoint-anchored kinematic
operator on $[0, L]$. -/
theorem l2CurveInner_kinematicOp_eq_adjoint {L : ℝ} (hL : 0 < L) {τ Ω lam : ℝ → Vec3}
    (hτ : Continuous τ) (hΩ : Continuous Ω) (hlam : Continuous lam) (Ump : Vec3) :
    l2CurveInner L lam (kinematicOp L τ Ω Ump) =
      l2CurveInner L (kinematicAdjoint L τ lam).1 Ω +
        ⟪(kinematicAdjoint L τ lam).2, Ump⟫_ℝ := by
  have hc : Continuous (fun s' ↦ cross3 (Ω s') (τ s')) := continuous_cross3 hΩ hτ
  have hprim : Continuous (fun s ↦ ∫ s' in (L / 2)..s, cross3 (Ω s') (τ s')) :=
    intervalIntegral.continuous_primitive (fun a b ↦ intble hc a b) (L / 2)
  have hsplit_inner : l2CurveInner L lam (kinematicOp L τ Ω Ump) =
      (∫ s in (0 : ℝ)..L, ⟪lam s, Ump⟫_ℝ) +
        ∫ s in (0 : ℝ)..L, ⟪lam s, ∫ s' in (L / 2)..s, cross3 (Ω s') (τ s')⟫_ℝ := by
    rw [l2CurveInner_apply]; simp_rw [kinematicOp_apply, inner_add_right]
    exact integral_add (intble (continuous_inner_vec3 hlam continuous_const) 0 L)
      (intble (continuous_inner_vec3 hlam hprim) 0 L)
  have htrans : (∫ s in (0 : ℝ)..L, ⟪lam s, Ump⟫_ℝ) =
      ⟪(kinematicAdjoint L τ lam).2, Ump⟫_ℝ := by
    have hcomm := (innerSL ℝ Ump).intervalIntegral_comp_comm (intble hlam 0 L)
    simp only [innerSL_apply_apply] at hcomm
    calc (∫ s in (0 : ℝ)..L, ⟪lam s, Ump⟫_ℝ) = ∫ s in (0 : ℝ)..L, ⟪Ump, lam s⟫_ℝ :=
          integral_congr fun s _ ↦ real_inner_comm _ _
      _ = ⟪(kinematicAdjoint L τ lam).2, Ump⟫_ℝ := by
          rw [hcomm, kinematicAdjoint_snd, real_inner_comm]
  have hP_adj :
      (∫ s in (0 : ℝ)..L, ⟪lam s, ∫ s' in (L / 2)..s, cross3 (Ω s') (τ s')⟫_ℝ) =
        (∫ s in (0 : ℝ)..(L / 2), ⟪-(∫ u in (0 : ℝ)..s, lam u), cross3 (Ω s) (τ s)⟫_ℝ) +
          ∫ s in (L / 2)..L, ⟪∫ u in s..L, lam u, cross3 (Ω s) (τ s)⟫_ℝ := by
    rw [← integral_add_adjacent_intervals
        (intble (continuous_inner_vec3 hlam hprim) 0 (L / 2))
        (intble (continuous_inner_vec3 hlam hprim) (L / 2) L),
      integral_inner_primitive_lower 0 (L / 2) hlam hc,
      integral_inner_primitive_upper (L / 2) L hlam hc]
  have htriple : ∀ v s, ⟪v, cross3 (Ω s) (τ s)⟫_ℝ = ⟪cross3 (τ s) v, Ω s⟫_ℝ := fun v s ↦ by
    rw [cross3_comm (Ω s) (τ s), inner_neg_right, ← inner_cross3_left,
      cross3_comm v (τ s), inner_neg_left, neg_neg]
  have hA1 : Continuous (fun s ↦ cross3 (τ s) (-(∫ s' in (0 : ℝ)..s, lam s'))) :=
    continuous_cross3 hτ (intervalIntegral.continuous_primitive
      (fun a b ↦ intble hlam a b) 0).neg
  have hA2 : Continuous (fun s ↦ cross3 (τ s) (∫ s' in s..L, lam s')) :=
    continuous_cross3_tailIntegral L hτ hlam
  have hae_left : ∀ᵐ s ∂(volume.restrict (Ioc 0 (L / 2))),
      (kinematicAdjoint L τ lam).1 s = cross3 (τ s) (-(∫ s' in (0 : ℝ)..s, lam s')) := by
    have hne : ∀ᵐ s ∂volume, s ≠ L / 2 := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Ioc] with s hsne hsioc
    have hslt : s < L / 2 := lt_of_le_of_ne hsioc.2 hsne
    rw [kinematicAdjoint_fst_apply]; split_ifs; rfl
  have hle_left : (0 : ℝ) ≤ L / 2 := by linarith
  have hle_right : L / 2 ≤ L := by linarith
  have hL2_left :
      (∫ s in (0 : ℝ)..(L / 2), ⟪(kinematicAdjoint L τ lam).1 s, Ω s⟫_ℝ) =
        ∫ s in (0 : ℝ)..(L / 2), ⟪-(∫ u in (0 : ℝ)..s, lam u), cross3 (Ω s) (τ s)⟫_ℝ := by
    rw [integral_of_le hle_left, integral_of_le hle_left]
    refine integral_congr_ae (hae_left.mono fun s hs ↦ ?_)
    dsimp only; rw [hs, ← htriple]
  have hL2_right :
      (∫ s in (L / 2)..L, ⟪(kinematicAdjoint L τ lam).1 s, Ω s⟫_ℝ) =
        ∫ s in (L / 2)..L, ⟪∫ u in s..L, lam u, cross3 (Ω s) (τ s)⟫_ℝ := by
    refine integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hle_right] at hs
    have hnot : ¬ s < L / 2 := not_lt.mpr hs.1
    rw [kinematicAdjoint_fst_apply]; split_ifs; exact (htriple _ s).symm
  have hi_adj_left : IntervalIntegrable
      (fun s ↦ ⟪(kinematicAdjoint L τ lam).1 s, Ω s⟫_ℝ) volume 0 (L / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle_left]
    exact ((intble (continuous_inner_vec3 hA1 hΩ) 0 (L / 2)).1).congr_fun_ae
      (hae_left.mono fun s hs ↦ by dsimp only; rw [hs])
  have hi_adj_right : IntervalIntegrable
      (fun s ↦ ⟪(kinematicAdjoint L τ lam).1 s, Ω s⟫_ℝ) volume (L / 2) L := by
    refine (intble (continuous_inner_vec3 hA2 hΩ) (L / 2) L).congr fun s hs ↦ ?_
    rw [uIoc_of_le hle_right] at hs
    have hnot : ¬ s < L / 2 := not_lt.mpr hs.1.le
    rw [kinematicAdjoint_fst_apply]; split_ifs; rfl
  rw [hsplit_inner, htrans, hP_adj, l2CurveInner_apply,
    ← integral_add_adjacent_intervals hi_adj_left hi_adj_right, hL2_left, hL2_right, add_comm]

/-- Concrete straight-fiber counterexample showing that the unconditioned single-branch formula
`kinematicAdjointPaperFormula` is *not* the $L^2([0, L])$ adjoint of the midpoint-anchored
kinematic operator `kinematicOp`: on the smooth, inextensible, free-boundary straight fiber
$X(s) = (0, s, 0)$ of length $L = 2$ with tangent $\tau(s) = (0, 1, 0)$, constant force density
$\lambda(s) = (1, 0, 0)$, uniform rotation rate $\Omega(s) = (0, 0, 1)$, and $U_{\mathrm{MP}} = 0$,
we have $\langle \lambda, \mathcal{K}(\Omega, U_{\mathrm{MP}}) \rangle_{L^2} = 0$ whereas
$\langle (\mathcal{K}^*_{\mathrm{paper}} \lambda)_1, \Omega \rangle_{L^2} +
\langle (\mathcal{K}^*_{\mathrm{paper}} \lambda)_2, U_{\mathrm{MP}} \rangle = -2 \ne 0$. -/
theorem kinematicAdjointPaperFormula_not_adjoint_counterexample :
    let L : ℝ := 2
    let X : ℝ → Vec3 := fun s ↦ !₂[0, s, 0]
    let τ : ℝ → Vec3 := fun _ ↦ !₂[0, 1, 0]
    let lam : ℝ → Vec3 := fun _ ↦ !₂[1, 0, 0]
    let Ω : ℝ → Vec3 := fun _ ↦ !₂[0, 0, 1]
    let Ump : Vec3 := 0
    0 < L ∧ ContDiff ℝ 4 X ∧ IsInextensible L X ∧ SatisfiesFreeFiberBC L X ∧
      (∀ s, deriv X s = τ s) ∧ Continuous τ ∧ Continuous lam ∧ Continuous Ω ∧
      l2CurveInner L lam (kinematicOp L τ Ω Ump) ≠
        l2CurveInner L (kinematicAdjointPaperFormula L τ lam).1 Ω +
          ⟪(kinematicAdjointPaperFormula L τ lam).2, Ump⟫_ℝ := by
  dsimp only
  have hXeq : (fun s : ℝ ↦ (!₂[0, s, 0] : Vec3)) = fun s ↦ s • (!₂[0, 1, 0] : Vec3) := by
    ext s i; fin_cases i <;> simp
  have hdX : deriv (fun t : ℝ ↦ (!₂[0, t, 0] : Vec3)) = fun _ ↦ !₂[0, 1, 0] := by
    rw [hXeq]; ext s i
    have hd := ((hasDerivAt_id' s).smul_const (!₂[0, 1, 0] : Vec3)).deriv
    rw [one_smul] at hd; rw [hd]
  have hX4 : ContDiff ℝ 4 (fun s : ℝ ↦ (!₂[0, s, 0] : Vec3)) := by
    rw [hXeq]; exact contDiff_id.smul contDiff_const
  have hX2_zero : iteratedDeriv 2 (fun t : ℝ ↦ (!₂[0, t, 0] : Vec3)) = 0 := by
    ext s i; rw [iteratedDeriv_succ' (n := 1), hdX, iteratedDeriv_one]; simp
  have hX3_zero : iteratedDeriv 3 (fun t : ℝ ↦ (!₂[0, t, 0] : Vec3)) = 0 := by
    ext s i; rw [iteratedDeriv_succ (n := 2), hX2_zero]; simp
  refine ⟨by norm_num, hX4, fun s _ ↦ by rw [hdX, inner_vec3_eq]; norm_num,
    by rw [satisfiesFreeFiberBC_iff, hX2_zero, hX3_zero]; simp,
    fun s ↦ congrFun hdX s, continuous_const, continuous_const, continuous_const, ?_⟩
  have hcross_Ωτ : cross3 (!₂[0, 0, 1] : Vec3) (!₂[0, 1, 0] : Vec3) = !₂[-1, 0, 0] := by
    ext i; fin_cases i <;> simp
  have hK : ∀ s : ℝ, kinematicOp 2 (fun _ ↦ !₂[0, 1, 0]) (fun _ ↦ !₂[0, 0, 1]) 0 s =
      (s - 1) • (!₂[-1, 0, 0] : Vec3) := fun s ↦ by
    rw [kinematicOp_apply, zero_add]; simp_rw [hcross_Ωτ]
    rw [intervalIntegral.integral_const]; norm_num
  have hLHS : l2CurveInner 2 (fun _ ↦ !₂[1, 0, 0])
      (kinematicOp 2 (fun _ ↦ !₂[0, 1, 0]) (fun _ ↦ !₂[0, 0, 1]) 0) = 0 := by
    rw [l2CurveInner_apply]
    have hint_eq : (fun s : ℝ ↦ ⟪(!₂[1, 0, 0] : Vec3),
        kinematicOp 2 (fun _ ↦ !₂[0, 1, 0]) (fun _ ↦ !₂[0, 0, 1]) 0 s⟫_ℝ) =
        fun s ↦ 1 - s := by ext s; rw [hK s, inner_vec3_eq]; simp
    rw [hint_eq]
    have hftc : ∀ x ∈ uIcc (0 : ℝ) 2,
        HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - x) x := fun x _ ↦ by
      convert (hasDerivAt_id' x).fun_sub ((hasDerivAt_pow 2 x).div_const 2) using 1; norm_num
    rw [integral_eq_sub_of_hasDerivAt hftc (intble (continuous_const.sub continuous_id) 0 2)]
    norm_num
  have hRHS : l2CurveInner 2
      (kinematicAdjointPaperFormula 2 (fun _ ↦ !₂[0, 1, 0]) (fun _ ↦ !₂[1, 0, 0])).1
      (fun _ ↦ !₂[0, 0, 1]) +
      ⟪(kinematicAdjointPaperFormula 2 (fun _ ↦ !₂[0, 1, 0]) (fun _ ↦ !₂[1, 0, 0])).2,
        (0 : Vec3)⟫_ℝ = -2 := by
    rw [inner_zero_right, add_zero, l2CurveInner_apply]
    have hint_eq : (fun s : ℝ ↦
        ⟪(kinematicAdjointPaperFormula 2 (fun _ ↦ !₂[0, 1, 0]) (fun _ ↦ !₂[1, 0, 0])).1 s,
          (!₂[0, 0, 1] : Vec3)⟫_ℝ) = fun s ↦ s - 2 := by
      ext s
      rw [kinematicAdjointPaperFormula_fst_apply, intervalIntegral.integral_const, cross3_smul,
        real_inner_smul_left, inner_vec3_eq]
      simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two]
    rw [hint_eq]
    have hftc : ∀ x ∈ uIcc (0 : ℝ) 2,
        HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 - 2 * s) (x - 2) x := fun x _ ↦ by
      convert ((hasDerivAt_pow 2 x).div_const 2).fun_sub
        ((hasDerivAt_id' x).const_mul 2) using 1; norm_num
    rw [integral_eq_sub_of_hasDerivAt hftc (intble (continuous_id.sub continuous_const) 0 2)]
    norm_num
  rw [hLHS, hRHS]; norm_num

private lemma l2_zero_on_Icc_of_forall_continuous {L : ℝ} (hL : 0 < L) {g : ℝ → Vec3}
    (hg : ContinuousOn g (Icc 0 L))
    (h_orth : ∀ Ω : ℝ → Vec3, Continuous Ω → (∫ s in (0 : ℝ)..L, ⟪g s, Ω s⟫_ℝ) = 0) :
    ∀ s ∈ Icc 0 L, g s = 0 := by
  by_contra hnot; push Not at hnot
  rcases hnot with ⟨s₀, hs₀, hne⟩
  let Ω₀ : ℝ → Vec3 := fun s ↦ g (max 0 (min L s))
  have hΩ_cont : Continuous Ω₀ :=
    hg.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun s ↦ ⟨le_max_left 0 _, max_le hL.le (min_le_left L s)⟩
  have hΩ_eq : ∀ s ∈ Icc 0 L, Ω₀ s = g s :=
    fun s hs ↦ by simp [Ω₀, min_eq_right hs.2, max_eq_right hs.1]
  have hint_zero := h_orth Ω₀ hΩ_cont
  have hlt := integral_lt_integral_of_continuousOn_of_le_of_exists_lt (f := fun _ ↦ (0 : ℝ)) hL
    continuousOn_const (continuousOn_inner_vec3 hg hΩ_cont.continuousOn)
    (fun s hs ↦ by rw [hΩ_eq s (Ioc_subset_Icc_self hs), real_inner_self_eq_norm_sq]; positivity)
    ⟨s₀, hs₀, by
      rw [hΩ_eq s₀ hs₀, real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hne)⟩
  simp only [intervalIntegral.integral_zero] at hlt
  linarith

/-- Sharp zero-locus equivalence: despite the midpoint sign split in `kinematicAdjoint`,
because the translational constraint enforces $\int_0^L \lambda(s) \, ds = 0$ (hence
$-\int_0^s \lambda = \int_s^L \lambda$), the exact adjoint `kinematicAdjoint` and the single-branch
expression `kinematicAdjointPaperFormula` define the **exact same** constraint-force kernel on
$[0, L]$. -/
theorem kinematicAdjoint_eq_zero_iff (L : ℝ) (τ : ℝ → Vec3) {lam : ℝ → Vec3}
    (hlam : Continuous lam) :
    ((∀ s ∈ Icc 0 L, (kinematicAdjoint L τ lam).1 s = 0) ∧
        (kinematicAdjoint L τ lam).2 = 0) ↔
      ((∀ s ∈ Icc 0 L, cross3 (τ s) (∫ s' in s..L, lam s') = 0) ∧
        (∫ s in (0 : ℝ)..L, lam s) = 0) := by
  have hneg_eq : (∫ s in (0 : ℝ)..L, lam s) = 0 →
      ∀ s, -(∫ s' in (0 : ℝ)..s, lam s') = ∫ s' in s..L, lam s' := by
    intro hsum s
    have hs := integral_add_adjacent_intervals (intble hlam 0 s) (intble hlam s L)
    rw [hsum] at hs
    exact neg_eq_iff_add_eq_zero.mpr hs
  constructor
  · rintro ⟨hfst, hsnd⟩
    rw [kinematicAdjoint_snd] at hsnd
    refine ⟨fun s hs ↦ ?_, hsnd⟩
    have h0 := hfst s hs
    rw [kinematicAdjoint_fst_apply] at h0; split_ifs at h0
    · rwa [hneg_eq hsnd s] at h0
    · exact h0
  · rintro ⟨hfst, hsnd⟩
    refine ⟨fun s hs ↦ ?_, hsnd⟩
    rw [kinematicAdjoint_fst_apply]; split_ifs
    · rw [hneg_eq hsnd s]; exact hfst s hs
    · exact hfst s hs

/-- Equivalence between the virtual-work principle
$\forall \Omega, U_{\mathrm{MP}},
\langle \lambda, \mathcal{K}(\Omega, U_{\mathrm{MP}}) \rangle_{L^2} = 0$
and the pointwise adjoint kernel equation $\mathcal{K}^* \lambda = 0$ on $[0, L]$. -/
theorem virtualWork_iff_kinematicAdjoint_eq_zero {L : ℝ} (hL : 0 < L) {τ lam : ℝ → Vec3}
    (hτ : Continuous τ) (hlam : Continuous lam) :
    (∀ (Ω : ℝ → Vec3) (Ump : Vec3), Continuous Ω →
        l2CurveInner L lam (kinematicOp L τ Ω Ump) = 0) ↔
      ((∀ s ∈ Icc 0 L, (kinematicAdjoint L τ lam).1 s = 0) ∧
        (kinematicAdjoint L τ lam).2 = 0) := by
  constructor
  · intro hvw
    have hsnd : (kinematicAdjoint L τ lam).2 = 0 := by
      have h0 := hvw (fun _ ↦ 0) ((kinematicAdjoint L τ lam).2) continuous_const
      rw [l2CurveInner_kinematicOp_eq_adjoint hL hτ continuous_const hlam,
        l2CurveInner_apply] at h0
      simpa only [inner_zero_right, intervalIntegral.integral_zero, zero_add,
        inner_self_eq_zero] using h0
    have h_orth_paper : ∀ Ω : ℝ → Vec3, Continuous Ω →
        (∫ s in (0 : ℝ)..L, ⟪cross3 (τ s) (∫ s' in s..L, lam s'), Ω s⟫_ℝ) = 0 := by
      intro Ω hΩ
      have h0 := hvw Ω 0 hΩ
      rw [l2CurveInner_kinematicOp_eq_adjoint hL hτ hΩ hlam, inner_zero_right, add_zero,
        l2CurveInner_apply] at h0
      have hsum_zero : (∫ s in (0 : ℝ)..L, lam s) = 0 := hsnd
      have hcongr : (∫ s in (0 : ℝ)..L, ⟪(kinematicAdjoint L τ lam).1 s, Ω s⟫_ℝ) =
          ∫ s in (0 : ℝ)..L, ⟪cross3 (τ s) (∫ s' in s..L, lam s'), Ω s⟫_ℝ := by
        refine integral_congr fun s _ ↦ ?_
        rw [kinematicAdjoint_fst_apply]; split_ifs
        · have hs := integral_add_adjacent_intervals (intble hlam 0 s) (intble hlam s L)
          rw [hsum_zero] at hs
          rw [neg_eq_iff_add_eq_zero.mpr hs]
        · rfl
      rwa [← hcongr]
    exact (kinematicAdjoint_eq_zero_iff L τ hlam).mpr
      ⟨l2_zero_on_Icc_of_forall_continuous hL
        (continuous_cross3_tailIntegral L hτ hlam).continuousOn h_orth_paper, hsnd⟩
  · rintro ⟨hfst, hsnd⟩ Ω Ump hΩ
    rw [l2CurveInner_kinematicOp_eq_adjoint hL hτ hΩ hlam, hsnd, inner_zero_left, add_zero,
      l2CurveInner_apply]
    have hcongr : EqOn (fun s ↦ ⟪(kinematicAdjoint L τ lam).1 s, Ω s⟫_ℝ)
        (fun _ ↦ (0 : ℝ)) (uIcc 0 L) := by
      rw [uIcc_of_le hL.le]; intro s hs; dsimp only; rw [hfst s hs, inner_zero_left]
    rw [integral_congr hcongr, intervalIntegral.integral_zero]

/-- Forward Euler-beam line-tension theorem: if a continuous constraint force density $\lambda$
satisfies $\mathcal{K}^* \lambda = 0$ on $[0, L]$ along a $C^1$ unit-tangent curve $\tau$, then
$T(s) := -\langle \tau(s), \int_s^L \lambda(s') \, ds' \rangle$ is $C^1$, satisfies the free-end
boundary conditions $T(0) = 0$ and $T(L) = 0$, and recovers $\lambda(s) = \partial_s(T \tau)(s)$
throughout $[0, L]$. -/
theorem exists_lineTension_of_virtualWork (L : ℝ) {τ lam : ℝ → Vec3}
    (hτ : ContDiff ℝ 1 τ) (hunit : ∀ s ∈ Icc 0 L, ‖τ s‖ = 1) (hlam : Continuous lam)
    (hvw : (∀ s ∈ Icc 0 L, (kinematicAdjoint L τ lam).1 s = 0) ∧
      (kinematicAdjoint L τ lam).2 = 0) :
    let T : ℝ → ℝ := fun s ↦ -⟪τ s, ∫ s' in s..L, lam s'⟫_ℝ
    ContDiff ℝ 1 T ∧ T 0 = 0 ∧ T L = 0 ∧
      ∀ s ∈ Icc 0 L, HasDerivWithinAt (fun u ↦ T u • τ u) (lam s) (Icc 0 L) s := by
  obtain ⟨hrot, hsum⟩ := (kinematicAdjoint_eq_zero_iff L τ hlam).mp hvw
  let G : ℝ → Vec3 := fun s ↦ ∫ s' in s..L, lam s'
  have hGd : ∀ s, HasDerivAt G (-lam s) s := fun s ↦ integral_hasDerivAt_left (intble hlam s L)
    (hlam.stronglyMeasurableAtFilter volume (𝓝 s)) hlam.continuousAt
  have hGc1 : ContDiff ℝ 1 G := contDiff_one_iff_deriv.mpr
    ⟨fun s ↦ (hGd s).differentiableAt, by simpa [funext fun s ↦ (hGd s).deriv] using hlam.neg⟩
  let T : ℝ → ℝ := fun s ↦ -⟪τ s, G s⟫_ℝ
  refine ⟨(hτ.inner ℝ hGc1).neg,
    by change -⟪τ 0, ∫ s' in (0 : ℝ)..L, lam s'⟫_ℝ = 0; rw [hsum, inner_zero_right, neg_zero],
    by change -⟪τ L, ∫ s' in L..L, lam s'⟫_ℝ = 0; simp, fun s hs ↦ ?_⟩
  have h_eq : EqOn (fun u ↦ T u • τ u) (fun u ↦ -G u) (Icc 0 L) := fun u hu ↦ by
    have hvec : cross3 (τ u) (cross3 (τ u) (G u)) = 0 := by rw [hrot u hu, cross3_zero]
    rw [cross3_cross3, real_inner_self_eq_norm_sq, hunit u hu, one_pow, one_smul,
      sub_eq_zero] at hvec
    change (-⟪τ u, G u⟫_ℝ) • τ u = -G u; rw [neg_smul, hvec]
  have hd_negG : HasDerivWithinAt (fun u ↦ -G u) (lam s) (Icc 0 L) s := by
    simpa using ((hGd s).fun_neg).hasDerivWithinAt (s := Icc 0 L)
  exact hd_negG.congr h_eq (h_eq hs)

private lemma tailIntegral_eq_sub_smul {L : ℝ} {τ lam : ℝ → Vec3} {T : ℝ → ℝ}
    (hτ : ContDiff ℝ 1 τ) (hT : ContDiff ℝ 1 T)
    (hlam_eq : ∀ s ∈ Icc 0 L, lam s = deriv (fun u ↦ T u • τ u) s) :
    ∀ s ∈ Icc 0 L, (∫ s' in s..L, lam s') = T L • τ L - T s • τ s := by
  have hd_prod : ∀ u, HasDerivAt (fun r ↦ T r • τ r) (T u • deriv τ u + deriv T u • τ u) u :=
    fun u ↦ ((hT.differentiable (by norm_num) u).hasDerivAt).fun_smul
      ((hτ.differentiable (by norm_num) u).hasDerivAt)
  intro s hs
  have heq_on : EqOn lam (fun u ↦ deriv (fun r ↦ T r • τ r) u) (uIcc s L) := fun u hu ↦ by
    rw [uIcc_of_le hs.2] at hu; exact hlam_eq u ⟨hs.1.trans hu.1, hu.2⟩
  rw [integral_congr heq_on]
  have hcT' : Continuous (deriv T) := by
    simpa [iteratedDeriv_one] using hT.continuous_iteratedDeriv 1 (by norm_num)
  have hcτ' : Continuous (deriv τ) := by
    simpa [iteratedDeriv_one] using hτ.continuous_iteratedDeriv 1 (by norm_num)
  refine integral_eq_sub_of_hasDerivAt (fun u _ ↦ (hd_prod u).differentiableAt.hasDerivAt) ?_
  rw [show (deriv fun r ↦ T r • τ r) =
    fun u ↦ T u • deriv τ u + deriv T u • τ u from funext fun u ↦ (hd_prod u).deriv]
  exact intble ((hT.continuous.smul hcτ').add (hcT'.smul hτ.continuous)) s L

/-- Converse Euler-beam line-tension theorem for **curved (non-straight)** fibers: if
$T \in C^1(\mathbb{R})$ and $\lambda(s) = \partial_s(T \tau)(s)$ on $[0, L]$ along a $C^1$
unit-tangent curve $\tau$ with $\tau(s) \times \tau(L) \ne 0$ for some $s \in [0, L]$, then
$\mathcal{K}^* \lambda = 0$ holds on $[0, L]$ iff $T(0) = 0$ and $T(L) = 0$. -/
theorem virtualWork_iff_freeEnd_of_not_straight {L : ℝ} (hL : 0 < L) {τ lam : ℝ → Vec3}
    {T : ℝ → ℝ} (hτ : ContDiff ℝ 1 τ) (hunit : ∀ s ∈ Icc 0 L, ‖τ s‖ = 1)
    (hT : ContDiff ℝ 1 T) (hlam : Continuous lam)
    (hlam_eq : ∀ s ∈ Icc 0 L, lam s = deriv (fun u ↦ T u • τ u) s)
    (hcurved : ∃ s ∈ Icc 0 L, cross3 (τ s) (τ L) ≠ 0) :
    ((∀ s ∈ Icc 0 L, (kinematicAdjoint L τ lam).1 s = 0) ∧
        (kinematicAdjoint L τ lam).2 = 0) ↔ (T 0 = 0 ∧ T L = 0) := by
  have hτ0 : τ 0 ≠ 0 := fun h0 ↦ by
    have hnorm := hunit 0 ⟨le_rfl, hL.le⟩; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  rw [kinematicAdjoint_eq_zero_iff L τ hlam]
  have hint_sub := tailIntegral_eq_sub_smul hτ hT hlam_eq
  refine ⟨?_, fun ⟨hT0, hTL⟩ ↦ ⟨fun s hs ↦ by simp [hint_sub s hs, hTL],
    by simp [hint_sub 0 ⟨le_rfl, hL.le⟩, hT0, hTL]⟩⟩
  rintro ⟨hrot, hsum⟩; rcases hcurved with ⟨s₁, hs₁, hne⟩
  have h1 := hrot s₁ hs₁
  rw [hint_sub s₁ hs₁, cross3_sub, cross3_smul, cross3_smul, cross3_self, smul_zero,
    sub_zero, smul_eq_zero] at h1
  have hTL : T L = 0 := h1.resolve_right hne
  have h0 := hint_sub 0 ⟨le_rfl, hL.le⟩
  rw [hsum, hTL, zero_smul, zero_sub, eq_comm, neg_eq_zero, smul_eq_zero] at h0
  exact ⟨h0.resolve_right hτ0, hTL⟩

/-- Converse Euler-beam line-tension theorem for **straight** fibers: when $\tau(s) = \tau(L)$
across $[0, L]$ along a $C^1$ unit-tangent curve and $\lambda(s) = \partial_s(T \tau)(s)$ on
$[0, L]$, we have $\lambda(s) = T'(s) \tau(L)$ on $(0, L)$ and $\mathcal{K}^* \lambda = 0$ holds on
$[0, L]$ iff $T(L) = T(0)$. -/
theorem virtualWork_iff_equalEnds_of_straight {L : ℝ} (hL : 0 < L) {τ lam : ℝ → Vec3}
    {T : ℝ → ℝ} (hτ : ContDiff ℝ 1 τ) (hunit : ∀ s ∈ Icc 0 L, ‖τ s‖ = 1)
    (hT : ContDiff ℝ 1 T) (hlam : Continuous lam) (hstraight : ∀ s ∈ Icc 0 L, τ s = τ L)
    (hlam_eq : ∀ s ∈ Icc 0 L, lam s = deriv (fun u ↦ T u • τ u) s) :
    (∀ s ∈ Ioo 0 L, lam s = deriv T s • τ L) ∧
      (((∀ s ∈ Icc 0 L, (kinematicAdjoint L τ lam).1 s = 0) ∧
          (kinematicAdjoint L τ lam).2 = 0) ↔ T L = T 0) := by
  have hint_sub : ∀ s ∈ Icc 0 L, (∫ s' in s..L, lam s') = (T L - T s) • τ L := fun s hs ↦ by
    rw [tailIntegral_eq_sub_smul hτ hT hlam_eq s hs, hstraight s hs, sub_smul]
  refine ⟨fun s hs ↦ ?_, ?_⟩
  · rw [hlam_eq s (Ioo_subset_Icc_self hs)]
    have hev : (fun u ↦ T u • τ u) =ᶠ[𝓝 s] (fun u ↦ T u • τ L) := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
      rw [hstraight u (Ioo_subset_Icc_self hu)]
    rw [hev.deriv_eq]
    exact (((hT.differentiable (by norm_num) s).hasDerivAt).smul_const (τ L)).deriv
  · rw [kinematicAdjoint_eq_zero_iff L τ hlam]
    have hτL_ne : τ L ≠ 0 := fun h0 ↦ by
      have hnorm := hunit L ⟨hL.le, le_rfl⟩; rw [h0, norm_zero] at hnorm; norm_num at hnorm
    refine ⟨fun ⟨_, hsum⟩ ↦ ?_, fun hTeq ↦
      ⟨fun s hs ↦ by rw [hint_sub s hs, hstraight s hs, cross3_smul, cross3_self, smul_zero],
        by rw [hint_sub 0 ⟨le_rfl, hL.le⟩, hTeq, sub_self, zero_smul]⟩⟩
    have h0 := hint_sub 0 ⟨le_rfl, hL.le⟩; rw [hsum] at h0
    linarith [(smul_eq_zero.mp h0.symm).resolve_right hτL_ne]

/-! ### Continuum saddle-point system and positive power dissipation -/

/-- Linear continuum mobility operator $\mathcal{M}$ that is symmetric and strictly positive
definite with respect to `l2CurveInner L` on $C([0, L]; \mathbb{R}^3)$. -/
structure IsSymmetricPositiveDefiniteMobility (L : ℝ) (M : (ℝ → Vec3) →ₗ[ℝ] (ℝ → Vec3)) : Prop where
  /-- Continuity preservation: continuous force densities map to continuous velocities. -/
  maps_continuous : ∀ {f : ℝ → Vec3}, Continuous f → Continuous (M f)
  /-- Locality to $[0, L]$: `M f` on $[0, L]$ depends only on `f` restricted to $[0, L]`. -/
  congr_Icc : ∀ {f g : ℝ → Vec3}, EqOn f g (Icc 0 L) → EqOn (M f) (M g) (Icc 0 L)
  /-- Symmetry with respect to the $L^2([0, L])$ inner product. -/
  symm : ∀ {f g : ℝ → Vec3}, Continuous f → Continuous g →
    l2CurveInner L (M f) g = l2CurveInner L f (M g)
  /-- Positive power dissipation for any continuous force density nonzero somewhere on $[0, L]$. -/
  pos_def : ∀ {f : ℝ → Vec3}, Continuous f → (∃ s ∈ Icc 0 L, f s ≠ 0) → 0 < l2CurveInner L (M f) f

/-- Vanishing power dissipation $\langle \mathcal{M} f, f \rangle_{L^2} = 0$ characterizes zero
force density on $[0, L]$. -/
theorem IsSymmetricPositiveDefiniteMobility.power_eq_zero_iff {L : ℝ} (hL : 0 ≤ L)
    {M : (ℝ → Vec3) →ₗ[ℝ] (ℝ → Vec3)} (hM : IsSymmetricPositiveDefiniteMobility L M)
    {f : ℝ → Vec3} (hf : Continuous f) :
    l2CurveInner L (M f) f = 0 ↔ ∀ s ∈ Icc 0 L, f s = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hzero ↦ ?_⟩
  · by_contra hnot; push Not at hnot; linarith [hM.pos_def hf hnot]
  · rw [l2CurveInner_apply]
    have hcongr : EqOn (fun s ↦ ⟪M f s, f s⟫_ℝ) (fun _ ↦ (0 : ℝ)) (uIcc 0 L) := by
      rw [uIcc_of_le hL]; intro s hs; dsimp only; rw [hzero s hs, inner_zero_right]
    rw [integral_congr hcongr, intervalIntegral.integral_zero]

/-- Nonnegativity of dissipated fluid power $\langle \mathcal{M} f, f \rangle_{L^2} \ge 0$ for any
symmetric positive-definite continuum mobility operator $\mathcal{M}$. -/
theorem IsSymmetricPositiveDefiniteMobility.power_nonneg {L : ℝ} (hL : 0 ≤ L)
    {M : (ℝ → Vec3) →ₗ[ℝ] (ℝ → Vec3)} (hM : IsSymmetricPositiveDefiniteMobility L M)
    {f : ℝ → Vec3} (hf : Continuous f) : 0 ≤ l2CurveInner L (M f) f := by
  by_cases hne : ∃ s ∈ Icc 0 L, f s ≠ 0
  · exact (hM.pos_def hf hne).le
  · push Not at hne; rw [(hM.power_eq_zero_iff hL hf).mpr hne]

/-- Single-fiber continuum saddle-point system coupling constraint force density $\lambda$ and
kinematic variables $(\Omega, U_{\mathrm{MP}})$ on $[0, L]$. -/
structure SolvesContinuumSaddlePoint (κ L : ℝ) (X : ℝ → Vec3)
    (M : (ℝ → Vec3) →ₗ[ℝ] (ℝ → Vec3)) (f_ext lam Ω : ℝ → Vec3) (Ump : Vec3) : Prop where
  /-- Continuity of the constraint force density $\lambda$. -/
  continuous_lam : Continuous lam
  /-- Continuity of the tangent rotation rate $\Omega$. -/
  continuous_Ω : Continuous Ω
  /-- First block row: $-\mathcal{M} \lambda + \mathcal{K}(\Omega, U_{\mathrm{MP}}) =
  \mathcal{M}(f^{(\kappa)} + f^{(\mathrm{ext})})$ on $[0, L]$. -/
  motion_eq : ∀ s ∈ Icc 0 L, -(M lam s) + kinematicOp L (deriv X) Ω Ump s =
    M (fun u ↦ bendingForceDensity κ X u + f_ext u) s
  /-- Second block row: $\mathcal{K}^* \lambda = 0$ on $[0, L]$. -/
  virtual_work : (∀ s ∈ Icc 0 L, (kinematicAdjoint L (deriv X) lam).1 s = 0) ∧
    (kinematicAdjoint L (deriv X) lam).2 = 0

/-- Equivalent equation-of-motion form $\mathcal{K}(\Omega, U_{\mathrm{MP}}) =
\mathcal{M}(f^{(\kappa)} + \lambda + f^{(\mathrm{ext})})$ for `SolvesContinuumSaddlePoint`. -/
theorem SolvesContinuumSaddlePoint.velocity_eq_mobility_totalForce {κ L : ℝ} {X : ℝ → Vec3}
    {M : (ℝ → Vec3) →ₗ[ℝ] (ℝ → Vec3)} {f_ext lam Ω : ℝ → Vec3} {Ump : Vec3}
    (hsol : SolvesContinuumSaddlePoint κ L X M f_ext lam Ω Ump) :
    ∀ s ∈ Icc 0 L, kinematicOp L (deriv X) Ω Ump s =
      M (fun u ↦ bendingForceDensity κ X u + lam u + f_ext u) s := by
  intro s hs; have hm := hsol.motion_eq s hs
  have hfun : (fun u ↦ bendingForceDensity κ X u + lam u + f_ext u) =
      lam + (fun u ↦ bendingForceDensity κ X u + f_ext u) := by ext u i; simp; ring
  rw [hfun, map_add, Pi.add_apply, ← hm]; abel

private lemma kinematicOp_sub (L : ℝ) {τ Ω₁ Ω₂ : ℝ → Vec3} (hτ : Continuous τ)
    (hΩ₁ : Continuous Ω₁) (hΩ₂ : Continuous Ω₂) (Ump₁ Ump₂ : Vec3) (s : ℝ) :
    kinematicOp L τ Ω₁ Ump₁ s - kinematicOp L τ Ω₂ Ump₂ s =
      kinematicOp L τ (Ω₁ - Ω₂) (Ump₁ - Ump₂) s := by
  have hsub := (integral_sub (intble (continuous_cross3 hΩ₁ hτ) (L / 2) s)
    (intble (continuous_cross3 hΩ₂ hτ) (L / 2) s)).symm
  simp only [← sub_cross3] at hsub
  rw [kinematicOp_apply, kinematicOp_apply, kinematicOp_apply]
  simp only [Pi.sub_apply]; rw [← hsub]; abel

/-- Continuum $L^2([0, L])^F$ inner product across a suspension of $F$ filaments. -/
def l2SuspensionInner (F : ℕ) (L : ℝ) (u v : Fin F → ℝ → Vec3) : ℝ :=
  ∑ i : Fin F, l2CurveInner L (u i) (v i)

/-- Unfolding formula for `l2SuspensionInner`. -/
@[simp, grind =]
theorem l2SuspensionInner_apply (F : ℕ) (L : ℝ) (u v : Fin F → ℝ → Vec3) :
    l2SuspensionInner F L u v = ∑ i : Fin F, l2CurveInner L (u i) (v i) := by rfl

/-- Symmetric positive-definiteness of a coupled $F$-fiber hydrodynamic mobility operator
$\mathcal{M}$ (allowing non-block-diagonal hydrodynamic coupling across distinct fibers). -/
structure IsSymmetricPositiveDefiniteSuspensionMobility (F : ℕ) (L : ℝ)
    (M : (Fin F → ℝ → Vec3) →ₗ[ℝ] (Fin F → ℝ → Vec3)) : Prop where
  /-- Continuity preservation on every fiber. -/
  maps_continuous : ∀ {f : Fin F → ℝ → Vec3}, (∀ i, Continuous (f i)) → ∀ i, Continuous (M f i)
  /-- Locality to $[0, L]$ across all $F$ fibers. -/
  congr_Icc : ∀ {f g : Fin F → ℝ → Vec3},
    (∀ i, EqOn (f i) (g i) (Icc 0 L)) → ∀ i, EqOn (M f i) (M g i) (Icc 0 L)
  /-- Symmetry with respect to the $F$-fiber $L^2$ inner product. -/
  symm : ∀ {f g : Fin F → ℝ → Vec3}, (∀ i, Continuous (f i)) → (∀ i, Continuous (g i)) →
    l2SuspensionInner F L (M f) g = l2SuspensionInner F L f (M g)
  /-- Positive suspension power dissipation whenever some fiber has nonzero force on $[0, L]$. -/
  pos_def : ∀ {f : Fin F → ℝ → Vec3}, (∀ i, Continuous (f i)) →
    (∃ i, ∃ s ∈ Icc 0 L, f i s ≠ 0) → 0 < l2SuspensionInner F L (M f) f

/-- Coupled $F$-fiber continuum saddle-point system with block-diagonal kinematic operator
$\mathcal{K}$ and hydrodynamic mobility $\mathcal{M}$. -/
structure SolvesMultiFiberSaddlePoint (F : ℕ) (κ L : ℝ) (X : Fin F → ℝ → Vec3)
    (M : (Fin F → ℝ → Vec3) →ₗ[ℝ] (Fin F → ℝ → Vec3))
    (f_ext lam Ω : Fin F → ℝ → Vec3) (Ump : Fin F → Vec3) : Prop where
  /-- Continuity of constraint force densities across all fibers. -/
  continuous_lam : ∀ i, Continuous (lam i)
  /-- Continuity of tangent rotation rates across all fibers. -/
  continuous_Ω : ∀ i, Continuous (Ω i)
  /-- Coupled equation of motion on each fiber $i \in \{0, \dots, F-1\}$. -/
  motion_eq : ∀ i, ∀ s ∈ Icc 0 L, -(M lam i s) + kinematicOp L (deriv (X i)) (Ω i) (Ump i) s =
    M (fun j u ↦ bendingForceDensity κ (X j) u + f_ext j u) i s
  /-- Block-diagonal virtual-work constraint $\mathcal{K}_i^* \lambda_i = 0$ on each fiber. -/
  virtual_work : ∀ i, (∀ s ∈ Icc 0 L, (kinematicAdjoint L (deriv (X i)) (lam i)).1 s = 0) ∧
    (kinematicAdjoint L (deriv (X i)) (lam i)).2 = 0

/-- Uniqueness of constraint force densities, inextensible centerline velocities, and midpoint
velocities for the coupled $F$-fiber continuum saddle-point system under any symmetric
positive-definite suspension mobility $\mathcal{M}$. -/
theorem multiFiberSaddlePoint_unique {F : ℕ} {κ L : ℝ} (hL : 0 < L)
    {X : Fin F → ℝ → Vec3} (hX : ∀ i, ContDiff ℝ 1 (X i))
    {M : (Fin F → ℝ → Vec3) →ₗ[ℝ] (Fin F → ℝ → Vec3)}
    (hM : IsSymmetricPositiveDefiniteSuspensionMobility F L M)
    {f_ext lam₁ Ω₁ lam₂ Ω₂ : Fin F → ℝ → Vec3} {Ump₁ Ump₂ : Fin F → Vec3}
    (h₁ : SolvesMultiFiberSaddlePoint F κ L X M f_ext lam₁ Ω₁ Ump₁)
    (h₂ : SolvesMultiFiberSaddlePoint F κ L X M f_ext lam₂ Ω₂ Ump₂) :
    (∀ i, ∀ s ∈ Icc 0 L, lam₁ i s = lam₂ i s) ∧
      (∀ i, ∀ s ∈ Icc 0 L,
        kinematicOp L (deriv (X i)) (Ω₁ i) (Ump₁ i) s =
          kinematicOp L (deriv (X i)) (Ω₂ i) (Ump₂ i) s) ∧
      Ump₁ = Ump₂ := by
  have hτ : ∀ i, Continuous (deriv (X i)) := fun i ↦ by
    simpa [iteratedDeriv_one] using (hX i).continuous_iteratedDeriv 1 (by norm_num)
  let δlam : Fin F → ℝ → Vec3 := lam₁ - lam₂
  let δΩ : Fin F → ℝ → Vec3 := Ω₁ - Ω₂
  let δUmp : Fin F → Vec3 := Ump₁ - Ump₂
  have hδlam_cont : ∀ i, Continuous (δlam i) :=
    fun i ↦ (h₁.continuous_lam i).sub (h₂.continuous_lam i)
  have hδΩ_cont : ∀ i, Continuous (δΩ i) := fun i ↦ (h₁.continuous_Ω i).sub (h₂.continuous_Ω i)
  have hK_diff : ∀ i s, kinematicOp L (deriv (X i)) (Ω₁ i) (Ump₁ i) s -
      kinematicOp L (deriv (X i)) (Ω₂ i) (Ump₂ i) s =
      kinematicOp L (deriv (X i)) (δΩ i) (δUmp i) s :=
    fun i ↦ kinematicOp_sub L (hτ i) (h₁.continuous_Ω i) (h₂.continuous_Ω i) (Ump₁ i) (Ump₂ i)
  have hM_eq_K : ∀ i, ∀ s ∈ Icc 0 L,
      M δlam i s = kinematicOp L (deriv (X i)) (δΩ i) (δUmp i) s := by
    intro i s hs
    have hm1 := h₁.motion_eq i s hs; have hm2 := h₂.motion_eq i s hs
    have hMsub : M δlam i s = M lam₁ i s - M lam₂ i s := by
      change M (lam₁ - lam₂) i s = M lam₁ i s - M lam₂ i s; rw [map_sub, Pi.sub_apply, Pi.sub_apply]
    rw [← hK_diff i s, hMsub]
    have hdiff : -(M lam₁ i s) + kinematicOp L (deriv (X i)) (Ω₁ i) (Ump₁ i) s -
        (-(M lam₂ i s) + kinematicOp L (deriv (X i)) (Ω₂ i) (Ump₂ i) s) = 0 := by
      rw [hm1, hm2, sub_self]
    have rearr : M lam₁ i s - M lam₂ i s -
        (kinematicOp L (deriv (X i)) (Ω₁ i) (Ump₁ i) s -
          kinematicOp L (deriv (X i)) (Ω₂ i) (Ump₂ i) s) =
        -(-(M lam₁ i s) + kinematicOp L (deriv (X i)) (Ω₁ i) (Ump₁ i) s -
          (-(M lam₂ i s) + kinematicOp L (deriv (X i)) (Ω₂ i) (Ump₂ i) s)) := by abel
    exact sub_eq_zero.mp (by rw [rearr, hdiff, neg_zero])
  have hpower_zero : l2SuspensionInner F L (M δlam) δlam = 0 := by
    rw [l2SuspensionInner_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hvw1 := (virtualWork_iff_kinematicAdjoint_eq_zero hL (hτ i) (h₁.continuous_lam i)).mpr
      (h₁.virtual_work i) (δΩ i) (δUmp i) (hδΩ_cont i)
    have hvw2 := (virtualWork_iff_kinematicAdjoint_eq_zero hL (hτ i) (h₂.continuous_lam i)).mpr
      (h₂.virtual_work i) (δΩ i) (δUmp i) (hδΩ_cont i)
    have heq_inner : l2CurveInner L (M δlam i) (δlam i) =
        l2CurveInner L (δlam i) (kinematicOp L (deriv (X i)) (δΩ i) (δUmp i)) := by
      rw [l2CurveInner_comm, l2CurveInner_apply, l2CurveInner_apply]
      refine integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hL.le] at hs; rw [hM_eq_K i s hs]
    have hcK := continuous_kinematicOp L (hτ i) (hδΩ_cont i) (δUmp i)
    have hi1 := intble (continuous_inner_vec3 (h₁.continuous_lam i) hcK) 0 L
    have hi2 := intble (continuous_inner_vec3 (h₂.continuous_lam i) hcK) 0 L
    have hlin : l2CurveInner L (δlam i) (kinematicOp L (deriv (X i)) (δΩ i) (δUmp i)) =
        l2CurveInner L (lam₁ i) (kinematicOp L (deriv (X i)) (δΩ i) (δUmp i)) -
          l2CurveInner L (lam₂ i) (kinematicOp L (deriv (X i)) (δΩ i) (δUmp i)) := by
      rw [l2CurveInner_apply, l2CurveInner_apply, l2CurveInner_apply, ← integral_sub hi1 hi2]
      exact integral_congr fun s _ ↦ by simp [δlam, inner_sub_left]
    rw [heq_inner, hlin, hvw1, hvw2, sub_self]
  have hδlam_zero : ∀ i, ∀ s ∈ Icc 0 L, δlam i s = 0 := by
    by_contra hnot; push Not at hnot; linarith [hM.pos_def hδlam_cont hnot]
  have hMδlam_zero : ∀ i, ∀ s ∈ Icc 0 L, M δlam i s = 0 := by
    have hcongr := hM.congr_Icc (g := 0) hδlam_zero
    exact fun i s hs ↦ by simpa using hcongr i hs
  have hvel_eq : ∀ i, ∀ s ∈ Icc 0 L, kinematicOp L (deriv (X i)) (Ω₁ i) (Ump₁ i) s =
      kinematicOp L (deriv (X i)) (Ω₂ i) (Ump₂ i) s := fun i s hs ↦ by
    have h0 : kinematicOp L (deriv (X i)) (δΩ i) (δUmp i) s = 0 := by
      rw [← hM_eq_K i s hs, hMδlam_zero i s hs]
    exact sub_eq_zero.mp (by rw [hK_diff i s, h0])
  refine ⟨fun i s hs ↦ sub_eq_zero.mp (hδlam_zero i s hs), hvel_eq, ?_⟩
  ext i j
  have hm := hvel_eq i (L / 2) ⟨by linarith, by linarith⟩
  simpa [kinematicOp_midpoint] using congrArg (fun v : Vec3 ↦ v j) hm

/-- Uniqueness of the constraint force density $\lambda$ and inextensible centerline velocity
$U = \mathcal{K}(\Omega, U_{\mathrm{MP}})$ (including uniqueness of the midpoint velocity
$U_{\mathrm{MP}}$) for the single-fiber continuum saddle-point system under any symmetric
positive-definite mobility $\mathcal{M}$. -/
theorem continuumSaddlePoint_unique {κ L : ℝ} (hL : 0 < L) {X : ℝ → Vec3}
    (hX : ContDiff ℝ 1 X) {M : (ℝ → Vec3) →ₗ[ℝ] (ℝ → Vec3)}
    (hM : IsSymmetricPositiveDefiniteMobility L M) {f_ext lam₁ Ω₁ lam₂ Ω₂ : ℝ → Vec3}
    {Ump₁ Ump₂ : Vec3}
    (h₁ : SolvesContinuumSaddlePoint κ L X M f_ext lam₁ Ω₁ Ump₁)
    (h₂ : SolvesContinuumSaddlePoint κ L X M f_ext lam₂ Ω₂ Ump₂) :
    (∀ s ∈ Icc 0 L, lam₁ s = lam₂ s) ∧
      (∀ s ∈ Icc 0 L, kinematicOp L (deriv X) Ω₁ Ump₁ s = kinematicOp L (deriv X) Ω₂ Ump₂ s) ∧
      Ump₁ = Ump₂ := by
  let M₁ : (Fin 1 → ℝ → Vec3) →ₗ[ℝ] (Fin 1 → ℝ → Vec3) :=
    { toFun := fun f _ ↦ M (f 0)
      map_add' := fun f g ↦ by ext _ s j; simp
      map_smul' := fun c f ↦ by ext _ s j; simp }
  have hM₁ : IsSymmetricPositiveDefiniteSuspensionMobility 1 L M₁ :=
    { maps_continuous := fun hf _ ↦ hM.maps_continuous (hf 0)
      congr_Icc := fun hfg _ ↦ hM.congr_Icc (hfg 0)
      symm := fun hf hg ↦ by simpa [l2SuspensionInner, M₁] using hM.symm (hf 0) (hg 0)
      pos_def := fun hf ⟨i, s, hs, hne⟩ ↦ by
        fin_cases i; simpa [l2SuspensionInner, M₁] using hM.pos_def (hf 0) ⟨s, hs, hne⟩ }
  have liftSol : ∀ {lam Ω : ℝ → Vec3} {Ump : Vec3},
      SolvesContinuumSaddlePoint κ L X M f_ext lam Ω Ump →
      SolvesMultiFiberSaddlePoint 1 κ L (fun _ ↦ X) M₁ (fun _ ↦ f_ext)
        (fun _ ↦ lam) (fun _ ↦ Ω) (fun _ ↦ Ump) := fun h ↦
    { continuous_lam := fun _ ↦ h.continuous_lam
      continuous_Ω := fun _ ↦ h.continuous_Ω
      motion_eq := fun _ s hs ↦ h.motion_eq s hs
      virtual_work := fun _ ↦ h.virtual_work }
  obtain ⟨hlam, hvel, hU⟩ :=
    multiFiberSaddlePoint_unique hL (fun _ ↦ hX) hM₁ (liftSol h₁) (liftSol h₂)
  exact ⟨hlam 0, hvel 0, congrFun hU 0⟩

/-! ### Concrete instantiation: isotropic drag mobility and curved circular-arc fiber -/

/-- Coupled $F$-fiber hydrodynamic mobility $\mathcal{M}_{\mu,\gamma}(f)_i(s) = \mu f_i(s) +
\gamma \sum_j f_j(s)$ combining local drag $\mu > 0$ with non-block-diagonal cross-fiber
hydrodynamic coupling $\gamma \ge 0$. -/
def coupledSuspensionMobility (F : ℕ) (μ γ : ℝ) :
    (Fin F → ℝ → Vec3) →ₗ[ℝ] (Fin F → ℝ → Vec3) where
  toFun f i s := μ • f i s + γ • ∑ j : Fin F, f j s
  map_add' f g := by ext i s; simp [Finset.sum_add_distrib, smul_add]; abel
  map_smul' c f := by ext i s k; simp [← Finset.mul_sum]; ring

/-- Pointwise evaluation formula for `coupledSuspensionMobility`. -/
@[simp, grind =]
theorem coupledSuspensionMobility_apply (F : ℕ) (μ γ : ℝ) (f : Fin F → ℝ → Vec3)
    (i : Fin F) (s : ℝ) :
    coupledSuspensionMobility F μ γ f i s = μ • f i s + γ • ∑ j : Fin F, f j s := by rfl

/-- `coupledSuspensionMobility F μ γ` is symmetric positive-definite on $[0, L]$ whenever
$0 < L$, $0 < \mu$, and $0 \le \gamma$. -/
theorem isSymmetricPositiveDefiniteSuspensionMobility_coupled (F : ℕ) {L μ γ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hγ : 0 ≤ γ) :
    IsSymmetricPositiveDefiniteSuspensionMobility F L (coupledSuspensionMobility F μ γ) := by
  have hcM : ∀ {u : Fin F → ℝ → Vec3}, (∀ i, Continuous (u i)) →
      ∀ i, Continuous (coupledSuspensionMobility F μ γ u i) := fun {u} hu i ↦ by
    change Continuous fun s ↦ μ • u i s + γ • ∑ j : Fin F, u j s; fun_prop
  refine ⟨hcM, fun hfg i s hs ↦ ?_, fun {f g} hf hg ↦ ?_, fun {f} hf ⟨i₀, s₀, hs₀, hne⟩ ↦ ?_⟩
  · simp only [coupledSuspensionMobility_apply, hfg i hs]
    congr 2; exact Finset.sum_congr rfl fun j _ ↦ hfg j hs
  · have hsum : ∀ (u v : Fin F → ℝ → Vec3), (∀ i, Continuous (u i)) → (∀ i, Continuous (v i)) →
        l2SuspensionInner F L (coupledSuspensionMobility F μ γ u) v =
          ∫ s in (0 : ℝ)..L, (μ * (∑ i, ⟪u i s, v i s⟫_ℝ) +
            γ * ⟪∑ j, u j s, ∑ i, v i s⟫_ℝ) := fun u v hu hv ↦ by
      rw [l2SuspensionInner_apply]; simp_rw [l2CurveInner_apply]
      rw [← intervalIntegral.integral_finsetSum
        fun i _ ↦ intble (continuous_inner_vec3 (hcM hu i) (hv i)) 0 L]
      refine integral_congr fun s _ ↦ ?_
      simp_rw [coupledSuspensionMobility_apply, inner_add_left, real_inner_smul_left]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← inner_sum]
    have hrhs : l2SuspensionInner F L f (coupledSuspensionMobility F μ γ g) =
        l2SuspensionInner F L (coupledSuspensionMobility F μ γ g) f := by
      simp_rw [l2SuspensionInner_apply, l2CurveInner_comm]
    rw [hrhs, hsum f g hf hg, hsum g f hg hf]
    exact integral_congr fun s _ ↦ by
      simp_rw [real_inner_comm (f _ s) (g _ s), real_inner_comm (∑ j, f j s) (∑ i, g i s)]
  · rw [l2SuspensionInner_apply]; simp_rw [l2CurveInner_apply]
    rw [← intervalIntegral.integral_finsetSum
      fun i _ ↦ intble (continuous_inner_vec3 (hcM hf i) (hf i)) 0 L]
    have hpt : ∀ s, (∑ i : Fin F, ⟪coupledSuspensionMobility F μ γ f i s, f i s⟫_ℝ) =
        μ * (∑ i : Fin F, ‖f i s‖ ^ 2) + γ * ‖∑ j : Fin F, f j s‖ ^ 2 := fun s ↦ by
      simp_rw [coupledSuspensionMobility_apply, inner_add_left, real_inner_smul_left]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← inner_sum]
      simp_rw [real_inner_self_eq_norm_sq]
    simp_rw [hpt]
    have hfc : ContinuousOn (fun s ↦ μ * (∑ i, ‖f i s‖ ^ 2) + γ * ‖∑ j, f j s‖ ^ 2) (Icc 0 L) :=
      (by fun_prop : Continuous _).continuousOn
    have hlt := integral_lt_integral_of_continuousOn_of_le_of_exists_lt (f := fun _ ↦ (0 : ℝ)) hL
      continuousOn_const hfc
      (fun s _ ↦ add_nonneg (mul_nonneg hμ.le (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
        (mul_nonneg hγ (sq_nonneg _)))
      ⟨s₀, hs₀, by
        have hle := Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖f i s₀‖) (Finset.mem_univ i₀)
        have hpos : 0 < ‖f i₀ s₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
        nlinarith [sq_nonneg ‖∑ j : Fin F, f j s₀‖]⟩
    simpa only [intervalIntegral.integral_zero] using hlt

/-- Isotropic local drag mobility $\mathcal{M}_{\mu}(f)(s) = \mu f(s)$ ($\mu > 0$). -/
def isotropicDragMobility (μ : ℝ) : (ℝ → Vec3) →ₗ[ℝ] (ℝ → Vec3) := μ • LinearMap.id

/-- Pointwise evaluation formula for `isotropicDragMobility`. -/
@[simp, grind =]
theorem isotropicDragMobility_apply (μ : ℝ) (f : ℝ → Vec3) (s : ℝ) :
    isotropicDragMobility μ f s = μ • f s := by rfl

/-- `isotropicDragMobility μ` is symmetric positive-definite on $[0, L]$ when $0 < L$ and
$0 < \mu$. -/
theorem isSymmetricPositiveDefiniteMobility_isotropicDrag {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) :
    IsSymmetricPositiveDefiniteMobility L (isotropicDragMobility μ) := by
  have hc := isSymmetricPositiveDefiniteSuspensionMobility_coupled 1 hL hμ le_rfl
  exact
    { maps_continuous := fun hf ↦ hf.const_smul μ
      congr_Icc := fun hfg _ hs ↦ by simp [hfg hs]
      symm := fun {f g} hf hg ↦ by
        simpa [l2SuspensionInner] using hc.symm (f := fun _ ↦ f) (g := fun _ ↦ g)
          (fun _ ↦ hf) (fun _ ↦ hg)
      pos_def := fun {f} hf ⟨s, hs, hne⟩ ↦ by
        simpa [l2SuspensionInner] using hc.pos_def (f := fun _ ↦ f) (fun _ ↦ hf) ⟨0, s, hs, hne⟩ }

/-- Curved circular-arc centerline $X_R(s) = (R \cos(s / R), R \sin(s / R), 0)$ in
$\mathbb{R}^3$. -/
def circularArcFiber (R : ℝ) (s : ℝ) : Vec3 := !₂[R * Real.cos (s / R), R * Real.sin (s / R), 0]

/-- Coordinatewise formula for `circularArcFiber`. -/
@[simp, grind =]
theorem circularArcFiber_apply (R s : ℝ) :
    circularArcFiber R s = !₂[R * Real.cos (s / R), R * Real.sin (s / R), 0] := by rfl

/-- Smoothness ($C^\infty$) of `circularArcFiber R`. -/
theorem contDiff_circularArcFiber (R : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (circularArcFiber R) := by
  rw [contDiff_euclidean]; intro i; fin_cases i
  · exact contDiff_const.mul ((contDiff_id.div_const R).cos)
  · exact contDiff_const.mul ((contDiff_id.div_const R).sin)
  · exact contDiff_const

/-- Arclength derivative $\partial_s X_R(s) = (-\sin(s / R), \cos(s / R), 0)$ for $R \ne 0$. -/
theorem hasDerivAt_circularArcFiber {R : ℝ} (hR : R ≠ 0) (s : ℝ) :
    HasDerivAt (circularArcFiber R) (!₂[-Real.sin (s / R), Real.cos (s / R), 0]) s := by
  have heq : circularArcFiber R = fun t ↦ (R * Real.cos (t / R)) • (!₂[1, 0, 0] : Vec3) +
      (R * Real.sin (t / R)) • (!₂[0, 1, 0] : Vec3) := by ext t i; fin_cases i <;> simp
  have hd0 : HasDerivAt (fun t : ℝ ↦ R * Real.cos (t / R)) (-Real.sin (s / R)) s := by
    convert (((hasDerivAt_id' s).div_const R).cos).const_mul R using 1; field_simp [hR]
  have hd1 : HasDerivAt (fun t : ℝ ↦ R * Real.sin (t / R)) (Real.cos (s / R)) s := by
    convert (((hasDerivAt_id' s).div_const R).sin).const_mul R using 1; field_simp [hR]
  rw [heq]; convert (hd0.smul_const (!₂[1, 0, 0] : Vec3)).fun_add
    (hd1.smul_const (!₂[0, 1, 0] : Vec3)) using 1; ext i; fin_cases i <;> simp

/-- Pointwise `deriv` formula for `circularArcFiber R` when $R \ne 0$. -/
@[simp, grind =]
theorem deriv_circularArcFiber {R : ℝ} (hR : R ≠ 0) (s : ℝ) :
    deriv (circularArcFiber R) s = !₂[-Real.sin (s / R), Real.cos (s / R), 0] :=
  (hasDerivAt_circularArcFiber hR s).deriv

/-- Every circular-arc centerline `circularArcFiber R` ($R \ne 0$) is unit-speed inextensible on
$[0, L]$. -/
theorem isInextensible_circularArcFiber (L : ℝ) {R : ℝ} (hR : R ≠ 0) :
    IsInextensible L (circularArcFiber R) := fun s _ ↦ by
  rw [deriv_circularArcFiber hR s, inner_vec3_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [Real.sin_sq_add_cos_sq (s / R)]

private lemma exists_curved_circularArc {L R : ℝ} (hL : 0 < L) (hR : 0 < R)
    (harc : L ≤ Real.pi * R / 2) :
    ∃ s ∈ Icc 0 L, cross3 (deriv (circularArcFiber R) s) (deriv (circularArcFiber R) L) ≠ 0 := by
  refine ⟨0, ⟨le_rfl, hL.le⟩, fun hzero ↦ ?_⟩
  have hsin : Real.sin (L / R) = 0 := by
    rw [deriv_circularArcFiber hR.ne' 0, deriv_circularArcFiber hR.ne' L] at hzero
    simpa [cross3_apply_two, zero_div] using congrArg (fun v : Vec3 ↦ v 2) hzero
  have hle_half : L / R ≤ Real.pi / 2 := (div_le_iff₀ hR).mpr (by linarith)
  exact (Real.sin_pos_of_pos_of_lt_pi (div_pos hL hR) (by linarith [Real.pi_pos])).ne' hsin

/-- Single-fiber curved circular-arc instantiation of `IsSymmetricPositiveDefiniteMobility` and
`SolvesContinuumSaddlePoint` for $R > 0$ and $0 < L \le \pi R / 2$. -/
theorem circularArcFiber_saddlePoint_instantiation {κ L R μ : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hμ : 0 < μ) (harc : L ≤ Real.pi * R / 2) (ω : ℝ) (Ump : Vec3) :
    let X := circularArcFiber R
    let M := isotropicDragMobility μ
    let Ω : ℝ → Vec3 := fun _ ↦ !₂[0, 0, ω]
    let f_ext : ℝ → Vec3 := fun s ↦
      -bendingForceDensity κ X s + μ⁻¹ • kinematicOp L (deriv X) Ω Ump s
    ContDiff ℝ 4 X ∧ IsInextensible L X ∧ (∃ s ∈ Icc 0 L, cross3 (deriv X s) (deriv X L) ≠ 0) ∧
      IsSymmetricPositiveDefiniteMobility L M ∧
      SolvesContinuumSaddlePoint κ L X M f_ext (fun _ ↦ 0) Ω Ump := by
  dsimp only
  refine ⟨contDiff_circularArcFiber R, isInextensible_circularArcFiber L hR.ne',
    exists_curved_circularArc hL hR harc, isSymmetricPositiveDefiniteMobility_isotropicDrag hL hμ,
    continuous_const, continuous_const, fun s _ ↦ ?_,
    ⟨fun s _ ↦ by rw [kinematicAdjoint_fst_apply]; split_ifs <;> simp, by simp⟩⟩
  ext i; simp [isotropicDragMobility, smul_smul, mul_inv_cancel₀ hμ.ne']

/-- Coupled multi-fiber circular-arc instantiation ($F \ge 2$): $F$ distinct smooth, inextensible,
curved circular-arc filaments $X_i = X_{R + i}$ coupled through genuinely non-block-diagonal
mobility `coupledSuspensionMobility F μ γ` ($\mu, \gamma > 0$) jointly satisfy
`IsSymmetricPositiveDefiniteSuspensionMobility` and `SolvesMultiFiberSaddlePoint`. -/
theorem multiFiber_circularArc_instantiation {F : ℕ} (hF : 2 ≤ F) {κ L R μ γ : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hμ : 0 < μ) (hγ : 0 < γ) (harc : L ≤ Real.pi * R / 2)
    (ω : Fin F → ℝ) (Ump : Fin F → Vec3) :
    let X : Fin F → ℝ → Vec3 := fun i ↦ circularArcFiber (R + (i : ℝ))
    let M := coupledSuspensionMobility F μ γ
    let Ω : Fin F → ℝ → Vec3 := fun i _ ↦ !₂[0, 0, ω i]
    let V : Fin F → ℝ → Vec3 := fun i ↦ kinematicOp L (deriv (X i)) (Ω i) (Ump i)
    let f_ext : Fin F → ℝ → Vec3 := fun i s ↦ -bendingForceDensity κ (X i) s +
      μ⁻¹ • (V i s - (γ / (μ + (F : ℝ) * γ)) • ∑ j : Fin F, V j s)
    Function.Injective X ∧ (∀ i, ContDiff ℝ 4 (X i) ∧ IsInextensible L (X i) ∧
      ∃ s ∈ Icc 0 L, cross3 (deriv (X i) s) (deriv (X i) L) ≠ 0) ∧
      (∃ i₀ i₁ : Fin F, i₀ ≠ i₁ ∧ ∃ g : Fin F → ℝ → Vec3, g i₀ = 0 ∧ M g i₀ 0 ≠ 0) ∧
      IsSymmetricPositiveDefiniteSuspensionMobility F L M ∧
      SolvesMultiFiberSaddlePoint F κ L X M f_ext (fun _ _ ↦ 0) Ω Ump := by
  intro X M Ω V f_ext
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, ?_,
    isSymmetricPositiveDefiniteSuspensionMobility_coupled F hL hμ hγ.le,
    fun _ ↦ continuous_const, fun _ ↦ continuous_const, fun i s _ ↦ ?_, fun i ↦ ?_⟩
  · have h0 := congrArg (fun c : ℝ → Vec3 ↦ c 0 0) hij
    simp only [X, circularArcFiber_apply, zero_div, Real.cos_zero, mul_one,
      Matrix.cons_val_zero] at h0
    exact Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))
  · have hRi : 0 < R + (i : ℝ) := by positivity
    have harci : L ≤ Real.pi * (R + (i : ℝ)) / 2 := by
      nlinarith [Real.pi_pos, (Nat.cast_nonneg i : (0 : ℝ) ≤ (i : ℝ))]
    exact ⟨contDiff_circularArcFiber _, isInextensible_circularArcFiber L hRi.ne',
      exists_curved_circularArc hL hRi harci⟩
  · let i₀ : Fin F := ⟨0, by omega⟩
    let i₁ : Fin F := ⟨1, by omega⟩
    have hne : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
    refine ⟨i₀, i₁, hne, fun j _ ↦ if j = i₁ then !₂[1, 0, 0] else 0, by ext; simp [hne], ?_⟩
    intro hzero
    have h0 := congrArg (fun v : Vec3 ↦ v 0) hzero
    simp [M, coupledSuspensionMobility_apply, hne, hγ.ne'] at h0
  · have hμne : μ ≠ 0 := hμ.ne'
    have hden : μ + (F : ℝ) * γ ≠ 0 := (by positivity : 0 < μ + (F : ℝ) * γ).ne'
    have hMzero : M (fun _ _ ↦ (0 : Vec3)) i s = 0 := by ext k; simp [M]
    rw [hMzero, neg_zero, zero_add]
    change V i s = M (fun j u ↦ bendingForceDensity κ (X j) u + f_ext j u) i s
    ext k
    have hcancel : ∀ j : Fin F, bendingForceDensity κ (X j) s + f_ext j s =
        μ⁻¹ • (V j s - (γ / (μ + (F : ℝ) * γ)) • ∑ m : Fin F, V m s) :=
      fun j ↦ add_neg_cancel_left _ _
    have hsumV : ∀ (g : Fin F → Vec3), (∑ j : Fin F, g j) k = ∑ j : Fin F, g j k := by simp
    simp only [M, coupledSuspensionMobility_apply, hcancel, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul, hsumV, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hμne, hden]; ring
  · exact ⟨fun s _ ↦ by rw [kinematicAdjoint_fst_apply]; split_ifs <;> simp, by simp⟩

end Papers.arxiv_2408_15913
