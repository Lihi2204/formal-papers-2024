module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinrich Freistuhler, "Linear Degeneracy in
   a Class of Nonlinear Second-Order Hyperbolic Systems", arXiv:2406.00719 (v1),
   https://arxiv.org/abs/2406.00719. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Definitions for Second-Order Hyperbolic Systems and First-Order Reformulations

Core definitions and API lemmas for Heinrich Freistühler,
*Linear Degeneracy in a Class of Nonlinear Second-Order Hyperbolic Systems*
(`arXiv:2406.00719v1`): first-order genuine nonlinearity, constant-coefficient second-order
systems, semi-strictly definite hyperbolicity, first-order reformulations, dispersion polynomials,
and amplitude spaces.

## Main declarations

- **Section 1 (1D first-order systems & genuine nonlinearity)**:
  `SatisfiesFirstOrderQuasilinear1D`, `SatisfiesFirstOrderBalance1D`, `IsEquilibrium1D`,
  `IsFirstOrderMode1D`, `IsGenuinelyNonlinear1D`, `burgersA1D`, `isFirstOrderMode1D_burgers`,
  `isGenuinelyNonlinear1D_burgers`, `not_isGenuinelyNonlinear1D_const`.
- **Section 2 (Constant-coefficient second-order systems & hyperbolicity)**:
  `LinearSecondOrderSystem`, `LinearSecondOrderSystem.SatisfiesSecondOrderLinear`,
  `LinearSecondOrderSystem.CMat`, `LinearSecondOrderSystem.BMat`,
  `LinearSecondOrderSystem.pencil`, `LinearSecondOrderSystem.dispersionPoly`,
  `LinearSecondOrderSystem.amplitudeSpace`, `polyRootMultiplicities`,
  `LinearSecondOrderSystem.IsSemiStrictlyDefinitelyHyperbolic`.
- **Section 2 (First-order reformulation & modes)**:
  `FirstOrderIdx`, `FirstOrderState`, `firstOrderStateEquiv`,
  `LinearSecondOrderSystem.A0`, `LinearSecondOrderSystem.Ak`,
  `linearLiftSolution`, `LinearSecondOrderSystem.SatisfiesFirstOrderLinear`,
  `LinearSecondOrderSystem.firstOrderDirMat`, `LinearSecondOrderSystem.firstOrderPencil`,
  `LinearSecondOrderSystem.firstOrderDispersionPoly`,
  `LinearSecondOrderSystem.liftedAmplitudeSpace`,
  `LinearSecondOrderSystem.IsFirstOrderNonzeroMode`,
  `LinearSecondOrderSystem.zeroModeSpace`.

## Source correspondence

- `main.tex` (`arXiv:2406.00719v1`):
  - Section 1 (`main.tex:110-152`), eqs. `\eqref{mode}`, `\eqref{GNL}`, `\eqref{EL}`:
    `SatisfiesFirstOrderQuasilinear1D`, `SatisfiesFirstOrderBalance1D`, `IsEquilibrium1D`,
    `IsFirstOrderMode1D`, `IsGenuinelyNonlinear1D`.
  - Section 2 (`main.tex:168-236`), eqs. `\eqref{sos}`, `\eqref{drsos}`, `\eqref{fos}`,
    `\eqref{fosm}`, `\eqref{fosb}`: `LinearSecondOrderSystem`, `SatisfiesSecondOrderLinear`,
    `pencil`, `dispersionPoly`, `amplitudeSpace`, `IsSemiStrictlyDefinitelyHyperbolic`, `A0`,
    `Ak`, `linearLiftSolution`, `SatisfiesFirstOrderLinear`, `firstOrderDirMat`,
    `firstOrderPencil`, `firstOrderDispersionPoly`, `liftedAmplitudeSpace`.
-/

public section

namespace Papers.arxiv_2406_00719

open Matrix Polynomial

/-! ### Section 1: 1D First-Order Systems and Genuine Nonlinearity -/

section FirstOrder1D

variable {n : ℕ}

/-- Classical solution predicate for the 1D quasilinear first-order system
$V_t + A(V) V_x = 0$ on $\Omega \subseteq \mathbb{R}^n$ over an open spacetime set
$D \subseteq \mathbb{R} \times \mathbb{R}$. -/
def SatisfiesFirstOrderQuasilinear1D (Ω : Set (Fin n → ℝ))
    (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (D : Set (ℝ × ℝ))
    (V : ℝ → ℝ → Fin n → ℝ) : Prop :=
  ∀ p ∈ D, V p.1 p.2 ∈ Ω ∧ ∀ i : Fin n,
    DifferentiableAt ℝ (fun t ↦ V t p.2 i) p.1 ∧
    DifferentiableAt ℝ (fun x ↦ V p.1 x i) p.2 ∧
    deriv (fun t ↦ V t p.2 i) p.1 +
      (A (V p.1 p.2)).mulVec (fun j ↦ deriv (fun x ↦ V p.1 x j) p.2) i = 0

@[simp]
lemma satisfiesFirstOrderQuasilinear1D_iff {Ω : Set (Fin n → ℝ)}
    {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {D : Set (ℝ × ℝ)}
    {V : ℝ → ℝ → Fin n → ℝ} :
    SatisfiesFirstOrderQuasilinear1D Ω A D V ↔
      ∀ p ∈ D, V p.1 p.2 ∈ Ω ∧ ∀ i : Fin n,
        DifferentiableAt ℝ (fun t ↦ V t p.2 i) p.1 ∧
        DifferentiableAt ℝ (fun x ↦ V p.1 x i) p.2 ∧
        deriv (fun t ↦ V t p.2 i) p.1 +
          (A (V p.1 p.2)).mulVec (fun j ↦ deriv (fun x ↦ V p.1 x j) p.2) i = 0 := Iff.rfl

/-- Classical solution predicate for the 1D inhomogeneous balance system
$V_t + A(V) V_x = G(V)$ on $\Omega \subseteq \mathbb{R}^n$ over $D \subseteq \mathbb{R}^2$. -/
def SatisfiesFirstOrderBalance1D (Ω : Set (Fin n → ℝ))
    (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (G : (Fin n → ℝ) → Fin n → ℝ)
    (D : Set (ℝ × ℝ)) (V : ℝ → ℝ → Fin n → ℝ) : Prop :=
  ∀ p ∈ D, V p.1 p.2 ∈ Ω ∧ ∀ i : Fin n,
    DifferentiableAt ℝ (fun t ↦ V t p.2 i) p.1 ∧
    DifferentiableAt ℝ (fun x ↦ V p.1 x i) p.2 ∧
    deriv (fun t ↦ V t p.2 i) p.1 +
      (A (V p.1 p.2)).mulVec (fun j ↦ deriv (fun x ↦ V p.1 x j) p.2) i = G (V p.1 p.2) i

@[simp]
lemma satisfiesFirstOrderBalance1D_iff {Ω : Set (Fin n → ℝ)}
    {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {G : (Fin n → ℝ) → Fin n → ℝ}
    {D : Set (ℝ × ℝ)} {V : ℝ → ℝ → Fin n → ℝ} :
    SatisfiesFirstOrderBalance1D Ω A G D V ↔
      ∀ p ∈ D, V p.1 p.2 ∈ Ω ∧ ∀ i : Fin n,
        DifferentiableAt ℝ (fun t ↦ V t p.2 i) p.1 ∧
        DifferentiableAt ℝ (fun x ↦ V p.1 x i) p.2 ∧
        deriv (fun t ↦ V t p.2 i) p.1 +
          (A (V p.1 p.2)).mulVec (fun j ↦ deriv (fun x ↦ V p.1 x j) p.2) i =
          G (V p.1 p.2) i := Iff.rfl

/-- Equilibrium predicate $G(V^*) = 0$ at a reference state $V^* \in \Omega$ for the 1D
balance system $V_t + A(V) V_x = G(V)$. -/
def IsEquilibrium1D (Ω : Set (Fin n → ℝ)) (G : (Fin n → ℝ) → Fin n → ℝ)
    (Vstar : Fin n → ℝ) : Prop :=
  Vstar ∈ Ω ∧ G Vstar = 0

@[simp]
lemma isEquilibrium1D_iff {Ω : Set (Fin n → ℝ)} {G : (Fin n → ℝ) → Fin n → ℝ}
    {Vstar : Fin n → ℝ} :
    IsEquilibrium1D Ω G Vstar ↔ Vstar ∈ Ω ∧ G Vstar = 0 := Iff.rfl

/-- A smooth eigenpair mode $(\lambda, R)$ of $V_t + A(V) V_x = 0$ on an open neighborhood
$\Omega^* \subseteq \Omega$: $(-\lambda(V) I + A(V)) R(V) = 0$ and $R(V) \neq 0$ on $\Omega^*$,
with $\lambda, R$ differentiable on $\Omega^*$. -/
def IsFirstOrderMode1D (Ω Ωs : Set (Fin n → ℝ))
    (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (lam : (Fin n → ℝ) → ℝ) (R : (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  IsOpen Ωs ∧ Ωs ⊆ Ω ∧
    (∀ V ∈ Ωs, DifferentiableAt ℝ lam V ∧ DifferentiableAt ℝ R V) ∧
    ∀ V ∈ Ωs, R V ≠ 0 ∧ (-lam V • (1 : Matrix (Fin n) (Fin n) ℝ) + A V).mulVec (R V) = 0

@[simp]
lemma isFirstOrderMode1D_iff {Ω Ωs : Set (Fin n → ℝ)}
    {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {lam : (Fin n → ℝ) → ℝ} {R : (Fin n → ℝ) → Fin n → ℝ} :
    IsFirstOrderMode1D Ω Ωs A lam R ↔
      IsOpen Ωs ∧ Ωs ⊆ Ω ∧
        (∀ V ∈ Ωs, DifferentiableAt ℝ lam V ∧ DifferentiableAt ℝ R V) ∧
        ∀ V ∈ Ωs, R V ≠ 0 ∧
          (-lam V • (1 : Matrix (Fin n) (Fin n) ℝ) + A V).mulVec (R V) = 0 := Iff.rfl

/-- Lax genuine nonlinearity of $(\lambda, R)$ at a reference state $V^* \in \Omega^*$:
$(R(V) \cdot \nabla \lambda(V))|_{V = V^*} \neq 0$. -/
def IsGenuinelyNonlinear1D (Ωs : Set (Fin n → ℝ))
    (lam : (Fin n → ℝ) → ℝ) (R : (Fin n → ℝ) → Fin n → ℝ) (Vstar : Fin n → ℝ) : Prop :=
  Vstar ∈ Ωs ∧ DifferentiableAt ℝ lam Vstar ∧ fderiv ℝ lam Vstar (R Vstar) ≠ 0

@[simp]
lemma isGenuinelyNonlinear1D_iff {Ωs : Set (Fin n → ℝ)}
    {lam : (Fin n → ℝ) → ℝ} {R : (Fin n → ℝ) → Fin n → ℝ} {Vstar : Fin n → ℝ} :
    IsGenuinelyNonlinear1D Ωs lam R Vstar ↔
      Vstar ∈ Ωs ∧ DifferentiableAt ℝ lam Vstar ∧ fderiv ℝ lam Vstar (R Vstar) ≠ 0 := Iff.rfl

/-- Flux Jacobian $A(V) = (V_0)$ of the 1D inviscid Burgers equation $u_t + u u_x = 0$. -/
def burgersA1D (V : Fin 1 → ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ V 0

@[simp]
lemma burgersA1D_apply (V : Fin 1 → ℝ) (i j : Fin 1) :
    burgersA1D V i j = V 0 := by rfl

/-- The eigenpair $(\lambda(V), R(V)) = (V_0, 1)$ is a smooth 1D mode of `burgersA1D` on
$\mathbb{R}$. -/
theorem isFirstOrderMode1D_burgers :
    IsFirstOrderMode1D Set.univ Set.univ burgersA1D
      (fun V : Fin 1 → ℝ ↦ V 0) (fun _ : Fin 1 → ℝ ↦ fun _ ↦ 1) := by
  let L : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  refine ⟨isOpen_univ, Set.Subset.rfl, fun V _ ↦ ?_, fun V _ ↦ ?_⟩
  · exact ⟨L.differentiableAt, differentiableAt_const _⟩
  · refine ⟨fun h ↦ by simpa using congrFun h 0, ?_⟩
    ext i
    fin_cases i
    simp [Matrix.mulVec, dotProduct]

/-- The Burgers mode $(\lambda(V), R(V)) = (V_0, 1)$ is genuinely nonlinear at every reference
state $V^* \in \mathbb{R}$. -/
theorem isGenuinelyNonlinear1D_burgers (Vstar : Fin 1 → ℝ) :
    IsGenuinelyNonlinear1D Set.univ (fun V : Fin 1 → ℝ ↦ V 0)
      (fun _ : Fin 1 → ℝ ↦ fun _ ↦ 1) Vstar := by
  let L : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hlam : (fun V : Fin 1 → ℝ ↦ V 0) = ⇑L := rfl
  rw [isGenuinelyNonlinear1D_iff, hlam, L.fderiv]
  exact ⟨Set.mem_univ _, L.differentiableAt, by simp [L]⟩

/-- Any constant-speed mode $\lambda(V) \equiv c$ fails Lax genuine nonlinearity at every
reference state $V^*$. -/
theorem not_isGenuinelyNonlinear1D_const (c : ℝ) (R : (Fin n → ℝ) → Fin n → ℝ)
    (Vstar : Fin n → ℝ) :
    ¬ IsGenuinelyNonlinear1D Set.univ (fun _ : Fin n → ℝ ↦ c) R Vstar := by
  intro h
  exact h.2.2 (by simp)

end FirstOrder1D

/-! ### Section 2: Constant-Coefficient Second-Order Systems and Hyperbolicity -/

/-- Constant-coefficient linear second-order system
$B^{00} U_{tt} + C^j U_{tx^j} + B^{jk} U_{x^j x^k} = 0$ in $d$ spatial dimensions with
$n$ components. -/
@[ext]
structure LinearSecondOrderSystem (d n : ℕ) where
  /-- Coefficient matrix $B^{00}$ of $U_{tt}$. -/
  B00 : Matrix (Fin n) (Fin n) ℝ
  /-- Coefficient matrices $C^j$ ($j = 1, \dots, d$) of $U_{tx^j}$. -/
  C : Fin d → Matrix (Fin n) (Fin n) ℝ
  /-- Coefficient matrices $B^{jk}$ ($j, k = 1, \dots, d$) of $U_{x^j x^k}$. -/
  B : Fin d → Fin d → Matrix (Fin n) (Fin n) ℝ

section LinearSecondOrderAPI

variable {d n : ℕ} (S : LinearSecondOrderSystem d n)

/-- Classical $C^2$ solution predicate for the constant-coefficient linear second-order PDE
$B^{00} U_{tt} + C^j U_{tx^j} + B^{jk} U_{x^j x^k} = 0$ on an open spacetime set
$D \subseteq \mathbb{R} \times \mathbb{R}^d$. -/
def LinearSecondOrderSystem.SatisfiesSecondOrderLinear
    (D : Set (ℝ × (Fin d → ℝ))) (U : (ℝ × (Fin d → ℝ)) → Fin n → ℝ) : Prop :=
  IsOpen D ∧ ∀ p ∈ D, ContDiffAt ℝ 2 U p ∧
    S.B00.mulVec (fderiv ℝ (fun q ↦ fderiv ℝ U q (1, 0)) p (1, 0)) +
      ∑ j : Fin d, (S.C j).mulVec
        (fderiv ℝ (fun q ↦ fderiv ℝ U q (0, Pi.single j 1)) p (1, 0)) +
      ∑ j : Fin d, ∑ k : Fin d, (S.B j k).mulVec
        (fderiv ℝ (fun q ↦ fderiv ℝ U q (0, Pi.single j 1)) p (0, Pi.single k 1)) = 0

@[simp]
lemma LinearSecondOrderSystem.satisfiesSecondOrderLinear_iff
    {D : Set (ℝ × (Fin d → ℝ))} {U : (ℝ × (Fin d → ℝ)) → Fin n → ℝ} :
    S.SatisfiesSecondOrderLinear D U ↔
      IsOpen D ∧ ∀ p ∈ D, ContDiffAt ℝ 2 U p ∧
        S.B00.mulVec (fderiv ℝ (fun q ↦ fderiv ℝ U q (1, 0)) p (1, 0)) +
          ∑ j : Fin d, (S.C j).mulVec
            (fderiv ℝ (fun q ↦ fderiv ℝ U q (0, Pi.single j 1)) p (1, 0)) +
          ∑ j : Fin d, ∑ k : Fin d, (S.B j k).mulVec
            (fderiv ℝ (fun q ↦ fderiv ℝ U q (0, Pi.single j 1)) p (0, Pi.single k 1)) =
          0 := Iff.rfl

/-- Spatial first-order mixed symbol $C(\boldsymbol{\xi}) = \sum_{j=1}^d \xi_j C^j$. -/
def LinearSecondOrderSystem.CMat (ξ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ j : Fin d, ξ j • S.C j

lemma LinearSecondOrderSystem.CMat_def :
    S.CMat = fun ξ ↦ ∑ j : Fin d, ξ j • S.C j := by rfl

@[simp]
lemma LinearSecondOrderSystem.CMat_apply (ξ : EuclideanSpace ℝ (Fin d)) :
    S.CMat ξ = ∑ j : Fin d, ξ j • S.C j := by rfl

/-- Spatial second-order symbol $B(\boldsymbol{\xi}) = \sum_{j,k=1}^d \xi_j \xi_k B^{jk}$. -/
def LinearSecondOrderSystem.BMat (ξ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ j : Fin d, ∑ k : Fin d, (ξ j * ξ k) • S.B j k

lemma LinearSecondOrderSystem.BMat_def :
    S.BMat = fun ξ ↦ ∑ j : Fin d, ∑ k : Fin d, (ξ j * ξ k) • S.B j k := by rfl

@[simp]
lemma LinearSecondOrderSystem.BMat_apply (ξ : EuclideanSpace ℝ (Fin d)) :
    S.BMat ξ = ∑ j : Fin d, ∑ k : Fin d, (ξ j * ξ k) • S.B j k := by rfl

/-- Quadratic matrix pencil $B(\xi_0, \boldsymbol{\xi}) :=
\xi_0^2 B^{00} + \xi_0 C(\boldsymbol{\xi}) + B(\boldsymbol{\xi})$. -/
def LinearSecondOrderSystem.pencil (ξ₀ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin n) (Fin n) ℝ :=
  (ξ₀ ^ 2) • S.B00 + ξ₀ • S.CMat ξ + S.BMat ξ

lemma LinearSecondOrderSystem.pencil_def :
    S.pencil = fun ξ₀ ξ ↦ (ξ₀ ^ 2) • S.B00 + ξ₀ • S.CMat ξ + S.BMat ξ := by rfl

@[simp]
lemma LinearSecondOrderSystem.pencil_apply (ξ₀ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    S.pencil ξ₀ ξ = (ξ₀ ^ 2) • S.B00 + ξ₀ • S.CMat ξ + S.BMat ξ := by rfl

/-- Polynomial matrix pencil $\xi_0 \mapsto \xi_0^2 B^{00} + \xi_0 C(\boldsymbol{\xi}) +
B(\boldsymbol{\xi})$ over $\mathbb{R}[X]$. -/
noncomputable def LinearSecondOrderSystem.polyPencil (ξ : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin n) (Fin n) (Polynomial ℝ) :=
  Matrix.of fun i j ↦
    Polynomial.C (S.B00 i j) * Polynomial.X ^ 2 +
      Polynomial.C (S.CMat ξ i j) * Polynomial.X +
      Polynomial.C (S.BMat ξ i j)

lemma LinearSecondOrderSystem.polyPencil_def :
    S.polyPencil = fun ξ ↦
      Matrix.of fun i j ↦
        Polynomial.C (S.B00 i j) * Polynomial.X ^ 2 +
          Polynomial.C (S.CMat ξ i j) * Polynomial.X +
          Polynomial.C (S.BMat ξ i j) := by rfl

@[simp]
lemma LinearSecondOrderSystem.polyPencil_apply (ξ : EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    S.polyPencil ξ i j =
      Polynomial.C (S.B00 i j) * Polynomial.X ^ 2 +
        Polynomial.C (S.CMat ξ i j) * Polynomial.X +
        Polynomial.C (S.BMat ξ i j) := by rfl

/-- Dispersion polynomial $p^{\boldsymbol{\xi}}(\xi_0) := \det B(\xi_0, \boldsymbol{\xi})$. -/
noncomputable def LinearSecondOrderSystem.dispersionPoly (ξ : EuclideanSpace ℝ (Fin d)) :
    Polynomial ℝ :=
  (S.polyPencil ξ).det

lemma LinearSecondOrderSystem.dispersionPoly_def :
    S.dispersionPoly = fun ξ ↦ (S.polyPencil ξ).det := by rfl

/-- Evaluating `dispersionPoly` at $\xi_0$ computes $\det B(\xi_0, \boldsymbol{\xi})$. -/
@[simp]
lemma LinearSecondOrderSystem.eval_dispersionPoly (ξ₀ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    (S.dispersionPoly ξ).eval ξ₀ = (S.pencil ξ₀ ξ).det := by
  rw [LinearSecondOrderSystem.dispersionPoly_def]
  change Polynomial.evalRingHom ξ₀ (S.polyPencil ξ).det = (S.pencil ξ₀ ξ).det
  rw [RingHom.map_det]
  congr 1
  ext i j
  change Polynomial.evalRingHom ξ₀ (S.polyPencil ξ i j) = S.pencil ξ₀ ξ i j
  simp only [LinearSecondOrderSystem.polyPencil_apply, LinearSecondOrderSystem.pencil_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, LinearSecondOrderSystem.CMat_apply,
    LinearSecondOrderSystem.BMat_apply, Matrix.sum_apply, map_add, map_mul, map_pow, map_sum]
  simp
  ring

/-- Amplitude space $X(\xi_0, \boldsymbol{\xi}) = \ker B(\xi_0, \boldsymbol{\xi})$. -/
def LinearSecondOrderSystem.amplitudeSpace (ξ₀ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    Submodule ℝ (Fin n → ℝ) :=
  LinearMap.ker (S.pencil ξ₀ ξ).mulVecLin

lemma LinearSecondOrderSystem.amplitudeSpace_def :
    S.amplitudeSpace = fun ξ₀ ξ ↦ LinearMap.ker (S.pencil ξ₀ ξ).mulVecLin := by rfl

@[simp]
lemma LinearSecondOrderSystem.mem_amplitudeSpace_iff {ξ₀ : ℝ} {ξ : EuclideanSpace ℝ (Fin d)}
    {x : Fin n → ℝ} :
    x ∈ S.amplitudeSpace ξ₀ ξ ↔ (S.pencil ξ₀ ξ).mulVec x = 0 := by
  simp only [LinearSecondOrderSystem.amplitudeSpace, LinearMap.mem_ker, Matrix.mulVecLin_apply]

/-- Multiset of root multiplicities of a polynomial `p : ℝ[X]` (each distinct root contributes
its multiplicity). -/
noncomputable def polyRootMultiplicities (p : Polynomial ℝ) : Multiset ℕ :=
  p.roots.dedup.map p.rootMultiplicity

lemma polyRootMultiplicities_def :
    polyRootMultiplicities = fun p : Polynomial ℝ ↦ p.roots.dedup.map p.rootMultiplicity := by
  rfl

/-- Semi-strict definite hyperbolicity of a constant-coefficient linear second-order system:
1. $B^{00} < 0$ (symmetric negative definite, `(-S.B00).PosDef`),
2. for every $\boldsymbol{\xi} \in S^{d-1}$, $p^{\boldsymbol{\xi}}$ has degree $2n$ and splits
   over $\mathbb{R}$ with exclusively non-vanishing zeroes (`eval 0 ≠ 0`),
3. root multiplicities of $p^{\boldsymbol{\xi}}$ are independent of
   $\boldsymbol{\xi} \in S^{d-1}$, and
4. for each root $\xi_0$ of multiplicity $\nu$, $\dim X(\xi_0, \boldsymbol{\xi}) = \nu$. -/
def LinearSecondOrderSystem.IsSemiStrictlyDefinitelyHyperbolic : Prop :=
  (-S.B00).PosDef ∧
    (∀ ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (S.dispersionPoly ξ).natDegree = 2 * n ∧
      (S.dispersionPoly ξ).Splits ∧
      (S.dispersionPoly ξ).eval 0 ≠ 0) ∧
    (∀ ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ η ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      polyRootMultiplicities (S.dispersionPoly ξ) =
        polyRootMultiplicities (S.dispersionPoly η)) ∧
    ∀ ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ∀ ξ₀ : ℝ,
      (S.dispersionPoly ξ).IsRoot ξ₀ →
        Module.finrank ℝ (S.amplitudeSpace ξ₀ ξ) = (S.dispersionPoly ξ).rootMultiplicity ξ₀

lemma LinearSecondOrderSystem.isSemiStrictlyDefinitelyHyperbolic_iff :
    S.IsSemiStrictlyDefinitelyHyperbolic ↔
      (-S.B00).PosDef ∧
        (∀ ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (S.dispersionPoly ξ).natDegree = 2 * n ∧
          (S.dispersionPoly ξ).Splits ∧
          (S.dispersionPoly ξ).eval 0 ≠ 0) ∧
        (∀ ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ∀ η ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          polyRootMultiplicities (S.dispersionPoly ξ) =
            polyRootMultiplicities (S.dispersionPoly η)) ∧
        ∀ ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ∀ ξ₀ : ℝ,
          (S.dispersionPoly ξ).IsRoot ξ₀ →
            Module.finrank ℝ (S.amplitudeSpace ξ₀ ξ) =
              (S.dispersionPoly ξ).rootMultiplicity ξ₀ := Iff.rfl

section SSDHProjections

variable {S} (hS : S.IsSemiStrictlyDefinitelyHyperbolic)
include hS

lemma LinearSecondOrderSystem.IsSemiStrictlyDefinitelyHyperbolic.posDef_neg_B00 :
    (-S.B00).PosDef := hS.1

lemma LinearSecondOrderSystem.IsSemiStrictlyDefinitelyHyperbolic.det_B00_ne_zero :
    S.B00.det ≠ 0 := by
  have hpos : 0 < (-S.B00).det := hS.1.det_pos
  intro h0
  rw [Matrix.det_neg, h0, mul_zero] at hpos
  exact lt_irrefl 0 hpos

lemma LinearSecondOrderSystem.IsSemiStrictlyDefinitelyHyperbolic.natDegree_eq
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (S.dispersionPoly ξ).natDegree = 2 * n := (hS.2.1 ξ hξ).1

lemma LinearSecondOrderSystem.IsSemiStrictlyDefinitelyHyperbolic.splits
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (S.dispersionPoly ξ).Splits := (hS.2.1 ξ hξ).2.1

lemma LinearSecondOrderSystem.IsSemiStrictlyDefinitelyHyperbolic.eval_zero_ne_zero
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (S.dispersionPoly ξ).eval 0 ≠ 0 := (hS.2.1 ξ hξ).2.2

lemma LinearSecondOrderSystem.IsSemiStrictlyDefinitelyHyperbolic.det_BMat_ne_zero
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (S.BMat ξ).det ≠ 0 := by
  have hne := hS.eval_zero_ne_zero hξ
  simpa [LinearSecondOrderSystem.pencil] using hne

lemma LinearSecondOrderSystem.IsSemiStrictlyDefinitelyHyperbolic.rootMultiplicities_eq
    {ξ η : EuclideanSpace ℝ (Fin d)}
    (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hη : η ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    polyRootMultiplicities (S.dispersionPoly ξ) = polyRootMultiplicities (S.dispersionPoly η) :=
  hS.2.2.1 ξ hξ η hη

lemma LinearSecondOrderSystem.IsSemiStrictlyDefinitelyHyperbolic.finrank_amplitudeSpace_eq
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {ξ₀ : ℝ} (hr : (S.dispersionPoly ξ).IsRoot ξ₀) :
    Module.finrank ℝ (S.amplitudeSpace ξ₀ ξ) = (S.dispersionPoly ξ).rootMultiplicity ξ₀ :=
  hS.2.2.2 ξ hξ ξ₀ hr

lemma LinearSecondOrderSystem.IsSemiStrictlyDefinitelyHyperbolic.root_ne_zero
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {ξ₀ : ℝ} (hr : (S.dispersionPoly ξ).IsRoot ξ₀) : ξ₀ ≠ 0 := by
  intro h0
  subst h0
  exact hS.eval_zero_ne_zero hξ hr

end SSDHProjections

/-! ### Section 2: First-Order Reformulation $A^0 V_t + A^k V_{x^k} = 0$ -/

/-- Block index type `Fin n ⊕ (Fin d × Fin n)` corresponding to
$(P, Q_1, \dots, Q_d) \in \mathbb{R}^{(d+1)n}$. -/
abbrev FirstOrderIdx (d n : ℕ) : Type := Fin n ⊕ (Fin d × Fin n)

/-- State space $\mathbb{R}^n \times (\mathbb{R}^n)^d$ of the first-order system
$A^0 V_t + A^k V_{x^k} = 0$. -/
abbrev FirstOrderState (d n : ℕ) : Type := FirstOrderIdx d n → ℝ

/-- Canonical linear equivalence identifying `FirstOrderState d n` with
`(Fin n → ℝ) × (Fin d → Fin n → ℝ)`. -/
def firstOrderStateEquiv (d n : ℕ) :
    FirstOrderState d n ≃ₗ[ℝ] (Fin n → ℝ) × (Fin d → Fin n → ℝ) where
  toFun v := (fun i ↦ v (Sum.inl i), fun j i ↦ v (Sum.inr (j, i)))
  invFun p := Sum.elim p.1 (Function.uncurry p.2)
  left_inv v := by ext x; cases x <;> rfl
  right_inv p := by ext <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma firstOrderStateEquiv_apply_fst (d n : ℕ) (v : FirstOrderState d n) :
    (firstOrderStateEquiv d n v).1 = fun i ↦ v (Sum.inl i) := by rfl

@[simp]
lemma firstOrderStateEquiv_apply_snd (d n : ℕ) (v : FirstOrderState d n) :
    (firstOrderStateEquiv d n v).2 = fun j i ↦ v (Sum.inr (j, i)) := by rfl

@[simp]
lemma firstOrderStateEquiv_symm_inl (d n : ℕ) (p : Fin n → ℝ) (q : Fin d → Fin n → ℝ)
    (i : Fin n) :
    (firstOrderStateEquiv d n).symm (p, q) (Sum.inl i) = p i := by rfl

@[simp]
lemma firstOrderStateEquiv_symm_inr (d n : ℕ) (p : Fin n → ℝ) (q : Fin d → Fin n → ℝ)
    (j : Fin d) (i : Fin n) :
    (firstOrderStateEquiv d n).symm (p, q) (Sum.inr (j, i)) = q j i := by rfl

/-- Block-diagonal matrix $A^0 = \mathrm{diag}(B^{00}, I, \dots, I)$. -/
def LinearSecondOrderSystem.A0 :
    Matrix (FirstOrderIdx d n) (FirstOrderIdx d n) ℝ :=
  Matrix.fromBlocks S.B00 0 0 1

lemma LinearSecondOrderSystem.A0_def :
    S.A0 = Matrix.fromBlocks S.B00 0 0 1 := by rfl

/-- Top-right block of $A^k$: row $i$, column $(j, l)$ is $B^{jk}_{i,l}$. -/
def LinearSecondOrderSystem.AkTopRight (k : Fin d) :
    Matrix (Fin n) (Fin d × Fin n) ℝ :=
  Matrix.of fun i jl ↦ S.B jl.1 k i jl.2

lemma LinearSecondOrderSystem.AkTopRight_def (k : Fin d) :
    S.AkTopRight k = Matrix.of fun i jl ↦ S.B jl.1 k i jl.2 := by rfl

@[simp]
lemma LinearSecondOrderSystem.AkTopRight_apply (k : Fin d) (i : Fin n) (jl : Fin d × Fin n) :
    S.AkTopRight k i jl = S.B jl.1 k i jl.2 := by rfl

/-- Bottom-left block of $A^k$: row $(j, i)$, column $l$ is $-\delta_j^k \delta_{i,l}$. -/
def negKroneckerBotLeft (d n : ℕ) (k : Fin d) :
    Matrix (Fin d × Fin n) (Fin n) ℝ :=
  Matrix.of fun ji l ↦ if ji.1 = k ∧ ji.2 = l then (-1 : ℝ) else 0

lemma negKroneckerBotLeft_def (d n : ℕ) (k : Fin d) :
    negKroneckerBotLeft d n k =
      Matrix.of fun ji l ↦ if ji.1 = k ∧ ji.2 = l then (-1 : ℝ) else 0 := by rfl

@[simp]
lemma negKroneckerBotLeft_apply (d n : ℕ) (k : Fin d) (ji : Fin d × Fin n) (l : Fin n) :
    negKroneckerBotLeft d n k ji l = if ji.1 = k ∧ ji.2 = l then (-1 : ℝ) else 0 := by rfl

/-- Spatial coefficient matrix $A^k$ ($k = 1, \dots, d$) of the first-order system
$A^0 V_t + A^k V_{x^k} = 0$. -/
def LinearSecondOrderSystem.Ak (k : Fin d) :
    Matrix (FirstOrderIdx d n) (FirstOrderIdx d n) ℝ :=
  Matrix.fromBlocks (S.C k) (S.AkTopRight k) (negKroneckerBotLeft d n k) 0

lemma LinearSecondOrderSystem.Ak_def (k : Fin d) :
    S.Ak k = Matrix.fromBlocks (S.C k) (S.AkTopRight k) (negKroneckerBotLeft d n k) 0 := by rfl

/-- Lifted $(d+1)n$-component field $V = (U_t, U_{x^1}, \dots, U_{x^d})$ associated to a
spacetime field $U : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}^n$. -/
noncomputable def linearLiftSolution (U : (ℝ × (Fin d → ℝ)) → Fin n → ℝ)
    (p : ℝ × (Fin d → ℝ)) : FirstOrderState d n :=
  Sum.elim (fderiv ℝ U p (1, 0))
    (Function.uncurry fun j ↦ fderiv ℝ U p (0, Pi.single j 1))

@[simp]
lemma linearLiftSolution_inl (U : (ℝ × (Fin d → ℝ)) → Fin n → ℝ)
    (p : ℝ × (Fin d → ℝ)) (i : Fin n) :
    linearLiftSolution U p (Sum.inl i) = fderiv ℝ U p (1, 0) i := by rfl

@[simp]
lemma linearLiftSolution_inr (U : (ℝ × (Fin d → ℝ)) → Fin n → ℝ)
    (p : ℝ × (Fin d → ℝ)) (j : Fin d) (i : Fin n) :
    linearLiftSolution U p (Sum.inr (j, i)) =
      fderiv ℝ U p (0, Pi.single j 1) i := by rfl

/-- Classical first-order solution predicate for the constant-coefficient linear system
$A^0 V_t + A^k V_{x^k} = 0$ on an open spacetime set $D \subseteq \mathbb{R} \times \mathbb{R}^d$.
-/
def LinearSecondOrderSystem.SatisfiesFirstOrderLinear
    (D : Set (ℝ × (Fin d → ℝ))) (V : (ℝ × (Fin d → ℝ)) → FirstOrderState d n) : Prop :=
  IsOpen D ∧ ∀ p ∈ D, DifferentiableAt ℝ V p ∧
    S.A0.mulVec (fderiv ℝ V p (1, 0)) +
      ∑ k : Fin d, (S.Ak k).mulVec (fderiv ℝ V p (0, Pi.single k 1)) = 0

@[simp]
lemma LinearSecondOrderSystem.satisfiesFirstOrderLinear_iff
    {D : Set (ℝ × (Fin d → ℝ))} {V : (ℝ × (Fin d → ℝ)) → FirstOrderState d n} :
    S.SatisfiesFirstOrderLinear D V ↔
      IsOpen D ∧ ∀ p ∈ D, DifferentiableAt ℝ V p ∧
        S.A0.mulVec (fderiv ℝ V p (1, 0)) +
          ∑ k : Fin d, (S.Ak k).mulVec (fderiv ℝ V p (0, Pi.single k 1)) = 0 := Iff.rfl

/-- Directional matrix $A(\boldsymbol{\xi}) = \sum_{k=1}^d \xi_k A^k$. -/
def LinearSecondOrderSystem.firstOrderDirMat (ξ : EuclideanSpace ℝ (Fin d)) :
    Matrix (FirstOrderIdx d n) (FirstOrderIdx d n) ℝ :=
  ∑ k : Fin d, ξ k • S.Ak k

lemma LinearSecondOrderSystem.firstOrderDirMat_def :
    S.firstOrderDirMat = fun ξ ↦ ∑ k : Fin d, ξ k • S.Ak k := by rfl

@[simp]
lemma LinearSecondOrderSystem.firstOrderDirMat_apply (ξ : EuclideanSpace ℝ (Fin d)) :
    S.firstOrderDirMat ξ = ∑ k : Fin d, ξ k • S.Ak k := by rfl

/-- First-order pencil $\xi_0 A^0 + A(\boldsymbol{\xi})$ corresponding to
$-\lambda A^0 + A(\boldsymbol{\xi})$ with $\lambda = -\xi_0$. -/
def LinearSecondOrderSystem.firstOrderPencil (ξ₀ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    Matrix (FirstOrderIdx d n) (FirstOrderIdx d n) ℝ :=
  ξ₀ • S.A0 + S.firstOrderDirMat ξ

lemma LinearSecondOrderSystem.firstOrderPencil_def :
    S.firstOrderPencil = fun ξ₀ ξ ↦ ξ₀ • S.A0 + S.firstOrderDirMat ξ := by rfl

@[simp]
lemma LinearSecondOrderSystem.firstOrderPencil_apply (ξ₀ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    S.firstOrderPencil ξ₀ ξ = ξ₀ • S.A0 + S.firstOrderDirMat ξ := by rfl

/-- Polynomial version $\xi_0 \mapsto \det(\xi_0 A^0 + A(\boldsymbol{\xi}))$ of the
first-order dispersion function $q^{\boldsymbol{\xi}}(\xi_0)$. -/
noncomputable def LinearSecondOrderSystem.firstOrderDispersionPoly
    (ξ : EuclideanSpace ℝ (Fin d)) : Polynomial ℝ :=
  (Matrix.of fun i j ↦
    Polynomial.C (S.A0 i j) * Polynomial.X + Polynomial.C (S.firstOrderDirMat ξ i j)).det

lemma LinearSecondOrderSystem.firstOrderDispersionPoly_def :
    S.firstOrderDispersionPoly = fun ξ ↦
      (Matrix.of fun i j ↦
        Polynomial.C (S.A0 i j) * Polynomial.X + Polynomial.C (S.firstOrderDirMat ξ i j)).det := by
  rfl

@[simp]
lemma LinearSecondOrderSystem.eval_firstOrderDispersionPoly
    (ξ₀ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    (S.firstOrderDispersionPoly ξ).eval ξ₀ = (S.firstOrderPencil ξ₀ ξ).det := by
  rw [LinearSecondOrderSystem.firstOrderDispersionPoly_def]
  change Polynomial.evalRingHom ξ₀
      (Matrix.of fun i j ↦
        Polynomial.C (S.A0 i j) * Polynomial.X + Polynomial.C (S.firstOrderDirMat ξ i j)).det =
    (S.firstOrderPencil ξ₀ ξ).det
  rw [RingHom.map_det]
  congr 1
  ext i j
  change Polynomial.evalRingHom ξ₀
      (Polynomial.C (S.A0 i j) * Polynomial.X + Polynomial.C (S.firstOrderDirMat ξ i j)) =
    S.firstOrderPencil ξ₀ ξ i j
  simp only [LinearSecondOrderSystem.firstOrderPencil_apply,
    LinearSecondOrderSystem.firstOrderDirMat_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.sum_apply, map_add, map_mul, map_sum]
  simp
  ring

/-- Linear map lifting $x \in \mathbb{R}^n$ to $(\xi_0 x, \xi_1 x, \dots, \xi_d x)$ in
`FirstOrderState d n`. -/
def liftAmplitudeLin (ξ₀ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    (Fin n → ℝ) →ₗ[ℝ] FirstOrderState d n where
  toFun x := Sum.elim (ξ₀ • x) (fun ji ↦ ξ ji.1 * x ji.2)
  map_add' x y := by
    ext a
    cases a with
    | inl i => simp [smul_add]
    | inr ji => simp [mul_add]
  map_smul' c x := by
    ext a
    cases a with
    | inl i => simp [Pi.smul_apply, smul_eq_mul, mul_left_comm]
    | inr ji => simp [Pi.smul_apply, smul_eq_mul, mul_left_comm]

@[simp]
lemma liftAmplitudeLin_inl (ξ₀ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) (x : Fin n → ℝ) (i : Fin n) :
    liftAmplitudeLin ξ₀ ξ x (Sum.inl i) = ξ₀ * x i := by rfl

@[simp]
lemma liftAmplitudeLin_inr (ξ₀ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) (x : Fin n → ℝ)
    (j : Fin d) (i : Fin n) :
    liftAmplitudeLin ξ₀ ξ x (Sum.inr (j, i)) = ξ j * x i := by rfl

/-- Lifted amplitude space
$\bar X(\xi_0, \boldsymbol{\xi}) = \{(\xi_0 x, \xi_1 x, \dots, \xi_d x)^T :
x \in X(\xi_0, \boldsymbol{\xi})\}$. -/
def LinearSecondOrderSystem.liftedAmplitudeSpace (ξ₀ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    Submodule ℝ (FirstOrderState d n) :=
  (S.amplitudeSpace ξ₀ ξ).map (liftAmplitudeLin ξ₀ ξ)

lemma LinearSecondOrderSystem.liftedAmplitudeSpace_def :
    S.liftedAmplitudeSpace = fun ξ₀ ξ ↦
      (S.amplitudeSpace ξ₀ ξ).map (liftAmplitudeLin ξ₀ ξ) := by rfl

@[simp]
lemma LinearSecondOrderSystem.mem_liftedAmplitudeSpace_iff
    {ξ₀ : ℝ} {ξ : EuclideanSpace ℝ (Fin d)} {v : FirstOrderState d n} :
    v ∈ S.liftedAmplitudeSpace ξ₀ ξ ↔
      ∃ x ∈ S.amplitudeSpace ξ₀ ξ, liftAmplitudeLin ξ₀ ξ x = v := by
  simp only [LinearSecondOrderSystem.liftedAmplitudeSpace, Submodule.mem_map]

/-- Predicate asserting that $(\lambda, R)$ is a non-zero mode of the first-order system
$A^0 V_t + A^k V_{x^k} = 0$ in direction $\boldsymbol{\xi}$: $\lambda \neq 0$ and
$\{0\} \neq R = \ker(-\lambda A^0 + A(\boldsymbol{\xi}))$. -/
def LinearSecondOrderSystem.IsFirstOrderNonzeroMode (ξ : EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (R : Submodule ℝ (FirstOrderState d n)) : Prop :=
  lam ≠ 0 ∧ R ≠ ⊥ ∧ R = LinearMap.ker ((-lam) • S.A0 + S.firstOrderDirMat ξ).mulVecLin

@[simp]
lemma LinearSecondOrderSystem.isFirstOrderNonzeroMode_iff
    {ξ : EuclideanSpace ℝ (Fin d)} {lam : ℝ} {R : Submodule ℝ (FirstOrderState d n)} :
    S.IsFirstOrderNonzeroMode ξ lam R ↔
      lam ≠ 0 ∧ R ≠ ⊥ ∧ R = LinearMap.ker ((-lam) • S.A0 + S.firstOrderDirMat ξ).mulVecLin :=
  Iff.rfl

/-- Zero-mode amplitude space $R_0(\boldsymbol{\xi}) = \ker A(\boldsymbol{\xi})$ of the
first-order formulation $A^0 V_t + A^k V_{x^k} = 0$. -/
def LinearSecondOrderSystem.zeroModeSpace (ξ : EuclideanSpace ℝ (Fin d)) :
    Submodule ℝ (FirstOrderState d n) :=
  LinearMap.ker (S.firstOrderDirMat ξ).mulVecLin

lemma LinearSecondOrderSystem.zeroModeSpace_def :
    S.zeroModeSpace = fun ξ ↦ LinearMap.ker (S.firstOrderDirMat ξ).mulVecLin := by rfl

@[simp]
lemma LinearSecondOrderSystem.mem_zeroModeSpace_iff
    {ξ : EuclideanSpace ℝ (Fin d)} {v : FirstOrderState d n} :
    v ∈ S.zeroModeSpace ξ ↔ (S.firstOrderDirMat ξ).mulVec v = 0 := by
  simp only [LinearSecondOrderSystem.zeroModeSpace, LinearMap.mem_ker, Matrix.mulVecLin_apply]

end LinearSecondOrderAPI

end Papers.arxiv_2406_00719
