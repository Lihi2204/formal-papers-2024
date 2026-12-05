module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shakir Showkat Sofi, Mosaib Ul Munieeb,
   Fazil Bashir, Munieeb Ul Hassan, Shahkar Ahmad Nahvi, "Some contributions to Lagrangian
   modelling of Power Converters", arXiv:2406.09826 (v1), https://arxiv.org/abs/2406.09826, DOI:
   https://doi.org/10.1016/j.fraope.2024.100125. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# General Euler-Lagrange Equations and Variational Calculus Helpers

Formalizes the general unconstrained and constrained Euler-Lagrange equations with Rayleigh
dissipation and generalized forcing from Section 2 of `arXiv:2406.09826v1` (*Some contributions to
Lagrangian modelling of Power Converters* by M. U. Munieeb, S. S. Sofi, F. Bashir, M. U. Hassan,
and S. A. Nahvi) under standard Lean axioms:

1. The unconstrained Euler-Lagrange equation (Eq. 1, `\label{Eq1}`) and its conservative
   specialization ($\mathcal{D} = 0$).
2. The constrained loop-formulation Euler-Lagrange system with Kirchhoff current law constraint
   matrix $A(q, u)$ and Lagrange multiplier $\lambda$ (Eqs. 2–3, `\label{elc}`, `\label{eld}`,
   `\label{constr}`), and its equivalence with Eq. (1) when $A = 0$.
3. Componentwise vector time derivatives (`vecDeriv`), quadratic coordinate partial-derivative
   evaluators, linear pullback chain rules (`coordPartial_comp_mulVec`), and smooth quadratic test
   trajectories (`quadTraj`).

## Main declarations

* `Papers.«arxiv-2406.09826».vecDeriv`: Componentwise time derivative $\dot{\mathbf{x}}(t)$ of a
  vector-valued trajectory $\mathbf{x} : \mathbb{R} \to (\mathrm{Fin}\, n \to \mathbb{R})$.
* `Papers.«arxiv-2406.09826».EulerLagrangeEquation`: Unconstrained Euler-Lagrange equation
  (Eq. 1).
* `Papers.«arxiv-2406.09826».ConstrainedEulerLagrange`: Constrained Euler-Lagrange system
  (Eqs. 2–3).
* `Papers.«arxiv-2406.09826».constrainedEulerLagrange_zero_iff`: Equivalence of Eqs. (2)–(3) with
  Eq. (1) when $A = 0$.
* `Papers.«arxiv-2406.09826».coordPartial_comp_mulVec`: Chain rule for coordinate partial
  derivatives under a linear parameterization $z = P q$.
* `Papers.«arxiv-2406.09826».quadTraj`: Smooth ($C^\infty$) quadratic trajectory with prescribed
  position, velocity, and acceleration at $t = 0$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_09826

open Matrix

/-! ## Section 2.1: General Unconstrained and Constrained Euler-Lagrange Equations (Eqs. 1–3) -/

/-- Instantaneous generalized coordinate vector $z(t) \in \mathbb{R}^n$ of a trajectory
$z : \mathrm{Fin}\, n \to \mathbb{R} \to \mathbb{R}$ at time $t$. -/
def posAt {n : ℕ} (z : Fin n → ℝ → ℝ) (t : ℝ) : Fin n → ℝ :=
  fun i => z i t

/-- Instantaneous generalized velocity (current) vector $\dot{z}(t) \in \mathbb{R}^n$ of a
trajectory $z : \mathrm{Fin}\, n \to \mathbb{R} \to \mathbb{R}$ at time $t$. -/
def velAt {n : ℕ} (z : Fin n → ℝ → ℝ) (t : ℝ) : Fin n → ℝ :=
  fun i => deriv (z i) t

/-- Instantaneous generalized acceleration vector $\ddot{z}(t) \in \mathbb{R}^n$ of a trajectory
$z : \mathrm{Fin}\, n \to \mathbb{R} \to \mathbb{R}$ at time $t$. -/
def accAt {n : ℕ} (z : Fin n → ℝ → ℝ) (t : ℝ) : Fin n → ℝ :=
  fun i => deriv (deriv (z i)) t

/-- Componentwise time derivative $\dot{\mathbf{x}}(t) \in \mathbb{R}^n$ of a vector-valued
trajectory $\mathbf{x} : \mathbb{R} \to (\mathrm{Fin}\, n \to \mathbb{R})$ at time $t$. -/
def vecDeriv {n : ℕ} (x : ℝ → Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  fun i => deriv (fun τ => x τ i) t

@[simp]
theorem posAt_apply {n : ℕ} (z : Fin n → ℝ → ℝ) (t : ℝ) (i : Fin n) :
    posAt z t i = z i t := rfl

@[simp]
theorem velAt_apply {n : ℕ} (z : Fin n → ℝ → ℝ) (t : ℝ) (i : Fin n) :
    velAt z t i = deriv (z i) t := rfl

@[simp]
theorem accAt_apply {n : ℕ} (z : Fin n → ℝ → ℝ) (t : ℝ) (i : Fin n) :
    accAt z t i = deriv (deriv (z i)) t := rfl

@[simp]
theorem vecDeriv_apply {n : ℕ} (x : ℝ → Fin n → ℝ) (t : ℝ) (i : Fin n) :
    vecDeriv x t i = deriv (fun τ => x τ i) t := rfl

@[simp]
theorem vecDeriv_posAt {n : ℕ} (z : Fin n → ℝ → ℝ) (t : ℝ) :
    vecDeriv (posAt z) t = velAt z t := rfl

/-- The Lagrangian $\mathcal{L}(z, \dot{z}) = \mathcal{T}(z, \dot{z}) - \mathcal{V}(z)$ as the
difference between kinetic energy (magnetic co-energy) $\mathcal{T}$ and potential energy
(electric field energy) $\mathcal{V}$ (Section 2, line 90). -/
def lagrangianFromEnergy {n : ℕ} (T : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (V : (Fin n → ℝ) → ℝ) (z dz : Fin n → ℝ) : ℝ :=
  T z dz - V z

@[simp]
theorem lagrangianFromEnergy_apply {n : ℕ} (T : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (V : (Fin n → ℝ) → ℝ) (z dz : Fin n → ℝ) :
    lagrangianFromEnergy T V z dz = T z dz - V z := rfl

/-- Coordinate partial derivative $\frac{\partial \Phi}{\partial x_i}(x)$ along coordinate
$i \in \mathrm{Fin}\, n$. -/
def coordPartial {n : ℕ} (Φ : (Fin n → ℝ) → ℝ) (i : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  deriv (fun s => Φ (Function.update x i s)) (x i)

/-- Partial derivative $\frac{\partial \mathcal{L}(z, \dot{z})}{\partial \dot{z}_i}$ with respect
to generalized velocity coordinate $i$. -/
def partialVel {n : ℕ} (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (i : Fin n) (z dz : Fin n → ℝ) : ℝ :=
  coordPartial (L z) i dz

/-- Partial derivative $\frac{\partial \mathcal{L}(z, \dot{z})}{\partial z_i}$ with respect to
generalized position (charge) coordinate $i$. -/
def partialPos {n : ℕ} (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (i : Fin n) (z dz : Fin n → ℝ) : ℝ :=
  coordPartial (fun x => L x dz) i z

/-- Left-hand side
$\frac{d}{dt}\left(\frac{\partial \mathcal{L}(z, \dot{z})}{\partial \dot{z}_i}\right)
- \frac{\partial \mathcal{L}(z, \dot{z})}{\partial z_i}$ of the Euler-Lagrange equation (Eq. 1)
for coordinate $i$ at time $t$. -/
def eulerLagrangeLHS {n : ℕ} (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (z : Fin n → ℝ → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  deriv (fun τ => partialVel L i (posAt z τ) (velAt z τ)) t -
    partialPos L i (posAt z t) (velAt z t)

theorem eulerLagrangeLHS_def {n : ℕ} (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (z : Fin n → ℝ → ℝ) (i : Fin n) (t : ℝ) :
    eulerLagrangeLHS L z i t =
      deriv (fun τ => partialVel L i (posAt z τ) (velAt z τ)) t -
        partialPos L i (posAt z t) (velAt z t) := rfl

/-- Right-hand side $-\frac{\partial \mathcal{D}(\dot{z})}{\partial \dot{z}_i} + \mathcal{F}_i(z)$
of the Euler-Lagrange equation (Eq. 1) for coordinate $i$ at time $t$. -/
def eulerLagrangeRHS {n : ℕ} (D : (Fin n → ℝ) → ℝ)
    (F : (Fin n → ℝ) → Fin n → ℝ) (z : Fin n → ℝ → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  -coordPartial D i (velAt z t) + F (posAt z t) i

theorem eulerLagrangeRHS_def {n : ℕ} (D : (Fin n → ℝ) → ℝ)
    (F : (Fin n → ℝ) → Fin n → ℝ) (z : Fin n → ℝ → ℝ) (i : Fin n) (t : ℝ) :
    eulerLagrangeRHS D F z i t =
      -coordPartial D i (velAt z t) + F (posAt z t) i := rfl

/-- The unconstrained Euler-Lagrange equation with Rayleigh dissipation $\mathcal{D}$ and
generalized forcing $\mathcal{F}$ (Section 2, Eq. 1, `\label{Eq1}`):
$$\frac{d}{dt}\left(\frac{\partial \mathcal{L}(z, \dot{z})}{\partial \dot{z}}\right)
  - \frac{\partial \mathcal{L}(z, \dot{z})}{\partial z}
  = -\frac{\partial \mathcal{D}(\dot{z})}{\partial \dot{z}} + \mathcal{F}(z).$$ -/
def EulerLagrangeEquation {n : ℕ} (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (D : (Fin n → ℝ) → ℝ) (F : (Fin n → ℝ) → Fin n → ℝ)
    (z : Fin n → ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ i : Fin n, eulerLagrangeLHS L z i t = eulerLagrangeRHS D F z i t

theorem eulerLagrangeEquation_iff {n : ℕ} (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (D : (Fin n → ℝ) → ℝ) (F : (Fin n → ℝ) → Fin n → ℝ)
    (z : Fin n → ℝ → ℝ) (t : ℝ) :
    EulerLagrangeEquation L D F z t ↔
      ∀ i : Fin n, eulerLagrangeLHS L z i t = eulerLagrangeRHS D F z i t := Iff.rfl

@[simp]
theorem coordPartial_const {n : ℕ} (c : ℝ) (i : Fin n) (x : Fin n → ℝ) :
    coordPartial (fun _ => c) i x = 0 := by
  unfold coordPartial
  exact deriv_const (x i) c

/-- For conservative systems ($\mathcal{D} = 0$), the dissipation term in Eq. (1) vanishes
(Section 2, line 92). -/
@[simp]
theorem eulerLagrangeRHS_zero_dissipation {n : ℕ}
    (F : (Fin n → ℝ) → Fin n → ℝ) (z : Fin n → ℝ → ℝ) (i : Fin n) (t : ℝ) :
    eulerLagrangeRHS (fun _ => 0) F z i t = F (posAt z t) i := by
  simp [eulerLagrangeRHS]

/-- The constrained Euler-Lagrange equations in the loop formulation with Kirchhoff current law
constraint matrix $A(q, u)$ and Lagrange multiplier $\lambda$ (Section 2, Eqs. 2–3,
`\label{elc}`, `\label{eld}`, `\label{constr}`):
$$\frac{d}{dt}\left(\frac{\partial \mathcal{L}(q, \dot{q})}{\partial \dot{q}}\right)
  - \frac{\partial \mathcal{L}(q, \dot{q})}{\partial q}
  = -\frac{\partial \mathcal{D}(\dot{q}, u)}{\partial \dot{q}}
    + A(q, u)\lambda + \mathcal{F}(q, u), \qquad A(q, u)^T \dot{q} = 0.$$ -/
def ConstrainedEulerLagrange {n m : ℕ} (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (D : (Fin n → ℝ) → ℝ) (F : (Fin n → ℝ) → Fin n → ℝ)
    (A : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (q : Fin n → ℝ → ℝ) (lam : ℝ → Fin m → ℝ) (t : ℝ) : Prop :=
  (∀ i : Fin n,
    eulerLagrangeLHS L q i t =
      -coordPartial D i (velAt q t) +
        mulVec (A (posAt q t)) (lam t) i + F (posAt q t) i) ∧
    mulVec (transpose (A (posAt q t))) (velAt q t) = 0

/-- When the constraint matrix $A(q, u)$ vanishes identically (constraints incorporated directly
into the coordinate relations, Section 2, line 171), the constrained Euler-Lagrange system
(Eqs. 2–3) is equivalent to the unconstrained Euler-Lagrange equation (Eq. 1). -/
@[simp]
theorem constrainedEulerLagrange_zero_iff {n m : ℕ}
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (D : (Fin n → ℝ) → ℝ)
    (F : (Fin n → ℝ) → Fin n → ℝ) (q : Fin n → ℝ → ℝ)
    (lam : ℝ → Fin m → ℝ) (t : ℝ) :
    ConstrainedEulerLagrange L D F (fun _ => 0) q lam t ↔
      EulerLagrangeEquation L D F q t := by
  simp [ConstrainedEulerLagrange, EulerLagrangeEquation, eulerLagrangeRHS]

/-! ## Calculus Helpers for Coordinate Partial Derivatives and Chain Rules -/

/-- General evaluation helper for single-variable derivatives of quadratic polynomials
$s \mapsto a s^2 + b s + c$. -/
theorem deriv_quadratic (a b c x : ℝ) :
    deriv (fun s : ℝ => a * s ^ 2 + b * s + c) x = 2 * a * x + b := by
  have h1 : HasDerivAt (fun s : ℝ => a * s ^ 2) (a * (2 * x ^ (2 - 1))) x :=
    (hasDerivAt_pow 2 x).const_mul a
  have h2 : HasDerivAt (fun s : ℝ => b * s) (b * 1) x :=
    (hasDerivAt_id x).const_mul b
  have h3 : HasDerivAt (fun _ : ℝ => c) 0 x :=
    hasDerivAt_const x c
  have h : HasDerivAt (fun s : ℝ => a * s ^ 2 + b * s + c) (2 * a * x + b) x := by
    convert (h1.add h2).add h3 using 1
    ring
  exact h.deriv

/-- Derivative evaluation for any function pointwise equal to $s \mapsto a s^2 + b s + c$. -/
theorem deriv_of_eq_quadratic {f : ℝ → ℝ} (a b c x : ℝ)
    (hf : ∀ s, f s = a * s ^ 2 + b * s + c) :
    deriv f x = 2 * a * x + b := by
  have hfun : f = fun s : ℝ => a * s ^ 2 + b * s + c := funext hf
  rw [hfun, deriv_quadratic]

/-- Coordinate partial derivative evaluation when $s \mapsto \Phi(\mathrm{update}\, x\, i\, s)$
is quadratic in $s$. -/
theorem coordPartial_of_quadratic {n : ℕ} (Φ : (Fin n → ℝ) → ℝ) (i : Fin n)
    (x : Fin n → ℝ) (a b c : ℝ)
    (hΦ : ∀ s, Φ (Function.update x i s) = a * s ^ 2 + b * s + c) :
    coordPartial Φ i x = 2 * a * x i + b :=
  deriv_of_eq_quadratic a b c (x i) hΦ

/-- Velocity partial derivative evaluation when
$s \mapsto \mathcal{L}(q, \mathrm{update}\, \dot{q}\, i\, s)$ is quadratic in $s$. -/
theorem partialVel_of_quadratic {n : ℕ} (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (i : Fin n) (q dq : Fin n → ℝ) (a b c : ℝ)
    (hL : ∀ s, L q (Function.update dq i s) = a * s ^ 2 + b * s + c) :
    partialVel L i q dq = 2 * a * dq i + b :=
  coordPartial_of_quadratic (L q) i dq a b c hL

/-- Position partial derivative evaluation when
$s \mapsto \mathcal{L}(\mathrm{update}\, q\, i\, s, \dot{q})$ is quadratic in $s$. -/
theorem partialPos_of_quadratic {n : ℕ} (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (i : Fin n) (q dq : Fin n → ℝ) (a b c : ℝ)
    (hL : ∀ s, L (Function.update q i s) dq = a * s ^ 2 + b * s + c) :
    partialPos L i q dq = 2 * a * q i + b :=
  coordPartial_of_quadratic (fun x => L x dq) i q a b c hL

/-- Time derivative of a constant multiple of the $i$-th generalized velocity equals the same
constant multiple of the $i$-th generalized acceleration. -/
theorem deriv_const_mul_velAt {n : ℕ} (c : ℝ) (z : Fin n → ℝ → ℝ) (i : Fin n) (t : ℝ) :
    deriv (fun τ => c * velAt z τ i) t = c * accAt z t i := by
  simp [velAt, accAt]

private theorem hasDerivAt_update {m : ℕ} (x : Fin m → ℝ) (j : Fin m) (s : ℝ) :
    HasDerivAt (fun τ : ℝ => Function.update x j τ) (Pi.single j (1 : ℝ)) s := by
  have heq : (fun τ : ℝ => Function.update x j τ) =
      fun τ : ℝ => x + (τ - x j) • Pi.single j (1 : ℝ) := by
    ext τ k
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  rw [heq]
  have h1 := ((hasDerivAt_id' s).sub_const (x j)).smul_const (Pi.single j (1 : ℝ) : Fin m → ℝ)
  simpa using h1.const_add x

/-- For a differentiable function $\Phi : (\mathrm{Fin}\, n \to \mathbb{R}) \to \mathbb{R}$, the
coordinate partial derivative equals the Fréchet derivative applied to the $i$-th standard basis
vector. -/
theorem coordPartial_eq_fderiv_single {n : ℕ} (Φ : (Fin n → ℝ) → ℝ) (i : Fin n)
    (x : Fin n → ℝ) (hΦ : DifferentiableAt ℝ Φ x) :
    coordPartial Φ i x = fderiv ℝ Φ x (Pi.single i (1 : ℝ)) := by
  have hΦ' := hΦ.hasFDerivAt
  rw [← Function.update_eq_self i x] at hΦ'
  simpa [coordPartial, Function.comp_def] using
    (hΦ'.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))).deriv

/-- Chain rule for coordinate partial derivatives under a linear coordinate parameterization
$z = P q$:
$$\frac{\partial (\Phi \circ P)}{\partial q_j}(q)
  = \sum_{i=1}^n P_{ij} \frac{\partial \Phi}{\partial z_i}(P q).$$ -/
theorem coordPartial_comp_mulVec {n N : ℕ} (Φ : (Fin n → ℝ) → ℝ)
    (P : Matrix (Fin n) (Fin N) ℝ) (q : Fin N → ℝ) (j : Fin N)
    (hΦ : DifferentiableAt ℝ Φ (mulVec P q)) :
    coordPartial (fun x => Φ (mulVec P x)) j q =
      ∑ i : Fin n, P i j * coordPartial Φ i (mulVec P q) := by
  let L : (Fin N → ℝ) →L[ℝ] (Fin n → ℝ) := (Matrix.mulVecLin P).toContinuousLinearMap
  have hcomp := hΦ.hasFDerivAt.comp q L.hasFDerivAt
  rw [← Function.update_eq_self j q] at hcomp
  have hd := hcomp.comp_hasDerivAt (q j) (hasDerivAt_update q j (q j))
  have hderiv : coordPartial (fun x => Φ (mulVec P x)) j q =
      fderiv ℝ Φ (mulVec P q) (mulVec P (Pi.single j (1 : ℝ))) := by
    simpa [coordPartial, Function.comp_def, L] using hd.deriv
  have hbasis : mulVec P (Pi.single j (1 : ℝ)) =
      ∑ i : Fin n, P i j • Pi.single i (1 : ℝ) := by
    ext k
    simp [mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
  rw [hderiv, hbasis, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, coordPartial_eq_fderiv_single Φ i (mulVec P q) hΦ]

/-- If $z(\tau) = P q(\tau)$ identically and each component $q_j$ is differentiable at $t$, then
$\dot{z}(t) = P \dot{q}(t)$. -/
theorem velAt_eq_mulVec {n N : ℕ} (P : Matrix (Fin n) (Fin N) ℝ)
    (z : Fin n → ℝ → ℝ) (q : Fin N → ℝ → ℝ) (t : ℝ)
    (hz : ∀ τ, posAt z τ = mulVec P (posAt q τ))
    (hq : ∀ j, DifferentiableAt ℝ (q j) t) :
    velAt z t = mulVec P (velAt q t) := by
  ext i
  have hzi : z i = fun τ => ∑ j : Fin N, P i j * q j τ := by
    ext τ
    have h := congrFun (hz τ) i
    simpa [posAt, mulVec, dotProduct] using h
  have hd : HasDerivAt (fun τ => ∑ j : Fin N, P i j * q j τ)
      (∑ j : Fin N, P i j * deriv (q j) t) t := by
    simpa using HasDerivAt.fun_sum (u := Finset.univ)
      (fun j _ => (hq j).hasDerivAt.const_mul (P i j))
  rw [velAt_apply, hzi, hd.deriv]
  simp [mulVec, dotProduct, velAt]

/-! ## Smooth Quadratic Trajectories for Intended-Domain Witnesses -/

/-- Smooth ($C^\infty$) quadratic trajectory $t \mapsto a_i + b_i t + \frac{1}{2} c_i t^2$ with
prescribed position $a$, velocity $b$, and acceleration $c$ at $t = 0$. -/
def quadTraj {n : ℕ} (a b c : Fin n → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  a i + b i * t + (1 / 2) * c i * t ^ 2

/-- Every component of `quadTraj a b c` is $C^\infty$ smooth on $\mathbb{R}$. -/
theorem contDiff_quadTraj {n : ℕ} (a b c : Fin n → ℝ) (i : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (quadTraj a b c i) := by
  unfold quadTraj
  fun_prop

@[simp]
theorem quadTraj_zero {n : ℕ} (a b c : Fin n → ℝ) (i : Fin n) :
    quadTraj a b c i 0 = a i := by
  simp [quadTraj]

@[simp]
theorem deriv_quadTraj {n : ℕ} (a b c : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    deriv (quadTraj a b c i) t = b i + c i * t := by
  rw [deriv_of_eq_quadratic ((1 / 2) * c i) (b i) (a i) t]
  · ring
  · intro s
    unfold quadTraj
    ring

@[simp]
theorem deriv_deriv_quadTraj {n : ℕ} (a b c : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    deriv (deriv (quadTraj a b c i)) t = c i := by
  have hfun : deriv (quadTraj a b c i) = fun τ => b i + c i * τ :=
    funext (deriv_quadTraj a b c i)
  rw [hfun, deriv_of_eq_quadratic 0 (c i) (b i) t]
  · ring
  · intro s
    ring

theorem posAt_quadTraj_zero {n : ℕ} (a b c : Fin n → ℝ) (i : Fin n) :
    posAt (quadTraj a b c) 0 i = a i := by
  simp

theorem velAt_quadTraj_zero {n : ℕ} (a b c : Fin n → ℝ) (i : Fin n) :
    velAt (quadTraj a b c) 0 i = b i := by
  simp

theorem accAt_quadTraj_zero {n : ℕ} (a b c : Fin n → ℝ) (i : Fin n) :
    accAt (quadTraj a b c) 0 i = c i := by
  simp

end Papers.arxiv_2406_09826

end
