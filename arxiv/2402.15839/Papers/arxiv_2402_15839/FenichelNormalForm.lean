module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel A. Serino, Allen Alvarez Loya,
   Joshua W. Burby, Ioannis G. Kevrekidis, Qi Tang, "Fast-Slow Neural Networks for Learning
   Singularly Perturbed Dynamical Systems", arXiv:2402.15839, https://arxiv.org/abs/2402.15839.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.RealSchurForm
public import PaperLib.Dynamics.SingularPerturbation.Persistence
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fast-Slow Systems, Slow Manifolds, and Fenichel Normal Form

This module formalizes the foundational fast-slow ODE definitions, slow-manifold persistence,
Fenichel normal form, and Hadamard–Taylor decomposition from Section 2 of *Fast-Slow Neural
Networks for Learning Singularly Perturbed Dynamical Systems* (`arXiv:2402.15839`, May 2025
version):

1. **Fast-slow ODEs, coordinate splits, and normal stability**:
   - `FastSlowSystem`, `FastSlowSystem.slowField`, `FastSlowSystem.fastField`,
     `FastSlowSystem.IsSlowTrajectory`, `FastSlowSystem.IsFastTrajectory`,
     `FastSlowSystem.isSlowTrajectory_iff_isFastTrajectory_comp_mul`,
     `FastSlowSystem.fastJacobian`, `FastSlowSystem.fastJacobianMatrix`,
     `FastSlowSystem.IsFastSlowOn`.
   - `OriginalSingularSystem`, `FastSlowSplitTransform`,
     `OriginalSingularSystem.ExhibitsFastSlowSplit`.
   - `FastSlowSystem.IsNormallyStableOn`, `FastSlowSystem.IsNormallyStableOn.isFastSlowOn`,
     `FastSlowSystem.fastJacobianMatrix_isHurwitzStable_iff_complexifiedSpectrum`.
2. **Slow manifold persistence and Fenichel normal form**:
   - `slowManifoldGraph`, `FastSlowSystem.IsLocallyInvariantGraph`,
     `FastSlowSystem.isFastTrajectory_on_slowManifoldGraph`,
     `FastSlowSystem.exists_slowManifold_locallyInvariant` (via
     `Dynamics.fenichel_slowManifold_attracting`).
   - `FenichelNormalFormData`, `FenichelNormalFormData.IsFastTrajectory`,
     `FastSlowSystem.exists_fenichelNormalForm` (proved constructively from slow-manifold
     persistence via parametric Hadamard integration).
3. **Hadamard–Taylor expansion and non-vacuity witness**:
   - `taylorExpansion_fenichel_matrix`: $C^r$ decomposition
     $A(\tilde{x}, \tilde{y}, \epsilon)\tilde{y} = A(\tilde{x}, 0, 0)\tilde{y} +
     B(\tilde{x}, \tilde{y}, \epsilon)(\tilde{y}, \tilde{y}) +
     \epsilon C(\tilde{x}, \tilde{y}, \epsilon)\tilde{y}$.
   - `exists_normallyStableFastSlow_witness`: concrete globally normally stable fast-slow witness.
   - `exists_exhibitsFastSlowSplit_witness`: concrete witness exercising
     `OriginalSingularSystem.ExhibitsFastSlowSplit`.

## Source correspondence

* Source file: `main.tex` (`arXiv:2402.15839`).
* `\label{def:fastslow}`, `\label{eq:fastslow}`: `FastSlowSystem`, `FastSlowSystem.IsFastSlowOn`,
  `FastSlowSystem.isSlowTrajectory_iff_isFastTrajectory_comp_mul`.
* `\label{def:invertibletrans}`, `\label{eq:original}`: `OriginalSingularSystem`,
  `FastSlowSplitTransform`, `OriginalSingularSystem.ExhibitsFastSlowSplit`.
* `\label{def:normfastslow}`: `FastSlowSystem.IsNormallyStableOn`.
* `\label{lem:slowmanifold}`: `slowManifoldGraph`, `FastSlowSystem.IsLocallyInvariantGraph`,
  `FastSlowSystem.exists_slowManifold_locallyInvariant`.
* `\label{lem:fenichelnormal}`, `\label{eq:fenichelnormal}`: `FenichelNormalFormData`,
  `FastSlowSystem.exists_fenichelNormalForm`.
* `\label{eq:taylorexpansion}`: `taylorExpansion_fenichel_matrix`.

## Formalization notes

None in this module (see `Papers.«arxiv-2402.15839».SchurNormalForm` for the smooth real-Schur
factor and basin-radius notes on Section 2).
-/

@[expose] public section

namespace Papers.arxiv_2402_15839

open Filter Matrix MeasureTheory Metric Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### 1. Fast-Slow Systems, Coordinate Splits, and Normal Stability -/

section FastSlowDefinitions

/-- Smooth fast-slow ODE data on slow state $x \in \mathbb{R}^{N_x}$ and fast state
$y \in \mathbb{R}^{N_y}$ governed in slow time $\tau$ by $\epsilon \frac{dy}{d\tau} = f(x, y,
\epsilon)$ and $\frac{dx}{d\tau} = g(x, y, \epsilon)$. -/
structure FastSlowSystem (Nx Ny : ℕ) where
  /-- Fast vector field $f(x, y, \epsilon) \in \mathbb{R}^{N_y}$. -/
  f : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ny) → ℝ → EuclideanSpace ℝ (Fin Ny)
  /-- Slow vector field $g(x, y, \epsilon) \in \mathbb{R}^{N_x}$. -/
  g : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ny) → ℝ → EuclideanSpace ℝ (Fin Nx)

/-- Slow-timescale vector field $(x, y) \mapsto (g(x, y, \epsilon), \epsilon^{-1} f(x, y,
\epsilon))$ for $\epsilon \frac{dy}{d\tau} = f(x, y, \epsilon)$, $\frac{dx}{d\tau} = g(x, y,
\epsilon)$. -/
noncomputable def FastSlowSystem.slowField {Nx Ny : ℕ} (sys : FastSlowSystem Nx Ny) (ε : ℝ)
    (p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny)) :
    EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) :=
  (sys.g p.1 p.2 ε, ε⁻¹ • sys.f p.1 p.2 ε)

/-- Fast-timescale vector field $(x, y) \mapsto (\epsilon g(x, y, \epsilon), f(x, y, \epsilon))$
obtained under $\tau = \epsilon t$. -/
def FastSlowSystem.fastField {Nx Ny : ℕ} (sys : FastSlowSystem Nx Ny) (ε : ℝ)
    (p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny)) :
    EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) :=
  (ε • sys.g p.1 p.2 ε, sys.f p.1 p.2 ε)

/-- Predicate that $(x(\tau), y(\tau))$ solves the slow-timescale ODE
$\epsilon \frac{dy}{d\tau} = f(x, y, \epsilon)$, $\frac{dx}{d\tau} = g(x, y, \epsilon)$ on a time
set $S \subseteq \mathbb{R}$. -/
def FastSlowSystem.IsSlowTrajectory {Nx Ny : ℕ} (sys : FastSlowSystem Nx Ny) (ε : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin Nx)) (y : ℝ → EuclideanSpace ℝ (Fin Ny)) (S : Set ℝ) : Prop :=
  ∀ τ ∈ S, HasDerivAt x (sys.g (x τ) (y τ) ε) τ ∧
    ∃ dy : EuclideanSpace ℝ (Fin Ny), HasDerivAt y dy τ ∧ ε • dy = sys.f (x τ) (y τ) ε

/-- Predicate that $(x(t), y(t))$ solves the fast-timescale ODE $\frac{dy}{dt} = f(x, y, \epsilon)$,
$\frac{dx}{dt} = \epsilon g(x, y, \epsilon)$ on a time set $T \subseteq \mathbb{R}$. -/
def FastSlowSystem.IsFastTrajectory {Nx Ny : ℕ} (sys : FastSlowSystem Nx Ny) (ε : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin Nx)) (y : ℝ → EuclideanSpace ℝ (Fin Ny)) (T : Set ℝ) : Prop :=
  ∀ t ∈ T, HasDerivAt x (ε • sys.g (x t) (y t) ε) t ∧ HasDerivAt y (sys.f (x t) (y t) ε) t

/-- Exact timescale equivalence between slow time $\tau = \epsilon t$ and fast time $t$ for
$\epsilon \neq 0$: $(x(\tau), y(\tau))$ is a slow trajectory on $\epsilon \cdot T$ if and only if
$(x(\epsilon t), y(\epsilon t))$ is a fast trajectory on $T$. -/
theorem FastSlowSystem.isSlowTrajectory_iff_isFastTrajectory_comp_mul {Nx Ny : ℕ}
    (sys : FastSlowSystem Nx Ny) {ε : ℝ} (hε : ε ≠ 0)
    (x : ℝ → EuclideanSpace ℝ (Fin Nx)) (y : ℝ → EuclideanSpace ℝ (Fin Ny)) (T : Set ℝ) :
    sys.IsSlowTrajectory ε x y ((fun t ↦ ε * t) '' T) ↔
      sys.IsFastTrajectory ε (fun t ↦ x (ε * t)) (fun t ↦ y (ε * t)) T := by
  have hmul : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ ε * s) ε t := fun t ↦ by
    simpa using (hasDerivAt_id t).const_mul ε
  constructor
  · intro hslow t ht
    obtain ⟨hx, dy, hy, hdy⟩ := hslow (ε * t) ⟨t, ht, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa [Function.comp_def] using hx.scomp t (hmul t)
    · have hcomp := hy.scomp t (hmul t)
      simpa [Function.comp_def, hdy] using hcomp
  · intro hfast τ hτ
    rcases hτ with ⟨t, ht, rfl⟩
    obtain ⟨hx, hy⟩ := hfast t ht
    have hinv : HasDerivAt (fun u : ℝ ↦ ε⁻¹ * u) ε⁻¹ (ε * t) := by
      simpa using (hasDerivAt_id (ε * t)).const_mul ε⁻¹
    have ht_eq : ε⁻¹ * (ε * t) = t := inv_mul_cancel_left₀ hε t
    have hx0 : HasDerivAt (fun s ↦ x (ε * s))
        (ε • sys.g (x (ε * t)) (y (ε * t)) ε) (ε⁻¹ * (ε * t)) := ht_eq.symm ▸ hx
    have hy0 : HasDerivAt (fun s ↦ y (ε * s))
        (sys.f (x (ε * t)) (y (ε * t)) ε) (ε⁻¹ * (ε * t)) := ht_eq.symm ▸ hy
    have hx' := hx0.scomp (ε * t) hinv
    have hy' := hy0.scomp (ε * t) hinv
    have hxeq : ((fun s ↦ x (ε * s)) ∘ fun u ↦ ε⁻¹ * u) = x := by
      ext u; simp [mul_inv_cancel_left₀ hε]
    have hyeq : ((fun s ↦ y (ε * s)) ∘ fun u ↦ ε⁻¹ * u) = y := by
      ext u; simp [mul_inv_cancel_left₀ hε]
    rw [hxeq, inv_smul_smul₀ hε] at hx'
    rw [hyeq] at hy'
    exact ⟨hx', ε⁻¹ • sys.f (x (ε * t)) (y (ε * t)) ε, hy', smul_inv_smul₀ hε _⟩

/-- Fast Fréchet derivative $D_y f(x, y, 0) : \mathbb{R}^{N_y} \to_L \mathbb{R}^{N_y}$ at $\epsilon
= 0$. -/
noncomputable def FastSlowSystem.fastJacobian {Nx Ny : ℕ} (sys : FastSlowSystem Nx Ny)
    (x : EuclideanSpace ℝ (Fin Nx)) (y : EuclideanSpace ℝ (Fin Ny)) :
    EuclideanSpace ℝ (Fin Ny) →L[ℝ] EuclideanSpace ℝ (Fin Ny) :=
  fderiv ℝ (fun y' ↦ sys.f x y' 0) y

/-- Matrix representation $D_y f(x, y, 0) \in \mathbb{R}^{N_y \times N_y}$ in the standard
Euclidean basis. -/
noncomputable def FastSlowSystem.fastJacobianMatrix {Nx Ny : ℕ} (sys : FastSlowSystem Nx Ny)
    (x : EuclideanSpace ℝ (Fin Nx)) (y : EuclideanSpace ℝ (Fin Ny)) :
    Matrix (Fin Ny) (Fin Ny) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin Ny) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin Ny) ℝ).toBasis (sys.fastJacobian x y).toLinearMap

/-- Entrywise evaluation of `FastSlowSystem.fastJacobianMatrix`. -/
theorem FastSlowSystem.fastJacobianMatrix_apply {Nx Ny : ℕ} (sys : FastSlowSystem Nx Ny)
    (x : EuclideanSpace ℝ (Fin Nx)) (y : EuclideanSpace ℝ (Fin Ny)) (i j : Fin Ny) :
    sys.fastJacobianMatrix x y i j =
      (sys.fastJacobian x y (EuclideanSpace.single j 1)).ofLp i := by
  simp [FastSlowSystem.fastJacobianMatrix, LinearMap.toMatrix_apply]

/-- Multiplication by `FastSlowSystem.fastJacobianMatrix` matches applying
`FastSlowSystem.fastJacobian`. -/
theorem FastSlowSystem.fastJacobianMatrix_mulVec {Nx Ny : ℕ} (sys : FastSlowSystem Nx Ny)
    (x : EuclideanSpace ℝ (Fin Nx)) (y v : EuclideanSpace ℝ (Fin Ny)) :
    sys.fastJacobianMatrix x y *ᵥ v.ofLp = (sys.fastJacobian x y v).ofLp := by
  ext i
  simp only [mulVec, dotProduct, sys.fastJacobianMatrix_apply]
  have hv_sum : v = ∑ j : Fin Ny, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
  have hlin : (sys.fastJacobian x y v).ofLp i =
      EuclideanSpace.proj i (sys.fastJacobian x y v) := rfl
  rw [hlin, congrArg (sys.fastJacobian x y) hv_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_smul, smul_eq_mul, mul_comm]
  rfl

/-- Equivalence between `Matrix.IsHurwitzStable` of `sys.fastJacobianMatrix x y` and negative real
part of all eigenvalues in `Dynamics.complexifiedSpectrum (sys.fastJacobian x y)`. -/
theorem FastSlowSystem.fastJacobianMatrix_isHurwitzStable_iff_complexifiedSpectrum {Nx Ny : ℕ}
    (sys : FastSlowSystem Nx Ny) (x : EuclideanSpace ℝ (Fin Nx)) (y : EuclideanSpace ℝ (Fin Ny)) :
    (sys.fastJacobianMatrix x y).IsHurwitzStable ↔
      ∀ z ∈ Dynamics.complexifiedSpectrum (sys.fastJacobian x y).toLinearMap, z.re < 0 := by
  rw [Matrix.isHurwitzStable_iff]
  have hchar : (sys.fastJacobianMatrix x y).charpoly =
      (sys.fastJacobian x y).toLinearMap.charpoly :=
    LinearMap.charpoly_toMatrix (f := (sys.fastJacobian x y).toLinearMap)
      (EuclideanSpace.basisFun (Fin Ny) ℝ).toBasis
  simp only [hchar, Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly]

/-- Predicate that `sys` is a $C^{r+2}$ fast-slow system on $U_x \times U_y \times I$ ($r \ge 1$,
$0 \in I$): $f$ and $g$ are $C^{r+2}$ on the open product domain, and $D_y f(x, y, 0)$ is
invertible whenever $(x, y) \in U_x \times U_y$ satisfies $f(x, y, 0) = 0$. -/
def FastSlowSystem.IsFastSlowOn {Nx Ny : ℕ} (sys : FastSlowSystem Nx Ny)
    (Ux : Set (EuclideanSpace ℝ (Fin Nx))) (Uy : Set (EuclideanSpace ℝ (Fin Ny)))
    (I : Set ℝ) (r : ℕ) : Prop :=
  1 ≤ r ∧ IsOpen Ux ∧ IsOpen Uy ∧ IsOpen I ∧ (0 : ℝ) ∈ I ∧
    ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
        sys.f q.1 q.2.1 q.2.2) (Ux ×ˢ Uy ×ˢ I) ∧
    ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
        sys.g q.1 q.2.1 q.2.2) (Ux ×ˢ Uy ×ˢ I) ∧
    ∀ x ∈ Ux, ∀ y ∈ Uy, sys.f x y 0 = 0 → IsUnit (sys.fastJacobianMatrix x y)

/-- Predicate that `sys` is a normally stable fast-slow system on $U_x \times U_y \times I$:
smoothness of class $C^{r+2}$ holds and whenever $f(x, y, 0) = 0$ on $U_x \times U_y$, all complex
eigenvalues of $D_y f(x, y, 0)$ lie strictly in the open left half-plane. -/
def FastSlowSystem.IsNormallyStableOn {Nx Ny : ℕ} (sys : FastSlowSystem Nx Ny)
    (Ux : Set (EuclideanSpace ℝ (Fin Nx))) (Uy : Set (EuclideanSpace ℝ (Fin Ny)))
    (I : Set ℝ) (r : ℕ) : Prop :=
  1 ≤ r ∧ IsOpen Ux ∧ IsOpen Uy ∧ IsOpen I ∧ (0 : ℝ) ∈ I ∧
    ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
        sys.f q.1 q.2.1 q.2.2) (Ux ×ˢ Uy ×ˢ I) ∧
    ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
        sys.g q.1 q.2.1 q.2.2) (Ux ×ˢ Uy ×ˢ I) ∧
    ∀ x ∈ Ux, ∀ y ∈ Uy, sys.f x y 0 = 0 → (sys.fastJacobianMatrix x y).IsHurwitzStable

/-- Every normally stable fast-slow system is a fast-slow system (`D_y f(x, y, 0)` is
automatically invertible wherever `f(x, y, 0) = 0`). -/
theorem FastSlowSystem.IsNormallyStableOn.isFastSlowOn {Nx Ny : ℕ} {sys : FastSlowSystem Nx Ny}
    {Ux : Set (EuclideanSpace ℝ (Fin Nx))} {Uy : Set (EuclideanSpace ℝ (Fin Ny))}
    {I : Set ℝ} {r : ℕ} (h : sys.IsNormallyStableOn Ux Uy I r) :
    sys.IsFastSlowOn Ux Uy I r := by
  rcases h with ⟨hr, hUx, hUy, hI, h0I, hf, hg, hhurw⟩
  exact ⟨hr, hUx, hUy, hI, h0I, hf, hg, fun x hx y hy hf0 ↦ (hhurw x hx y hy hf0).isUnit⟩

/-- Unsplit singularly perturbed ODE $\epsilon \frac{dz}{d\tau} = U(z, \epsilon)$ (equivalently
$\frac{dz}{dt} = U(z, \epsilon)$ in fast time $t$) on $z \in \mathbb{R}^N$. -/
structure OriginalSingularSystem (N : ℕ) where
  /-- Right-hand side vector field $U(z, \epsilon) \in \mathbb{R}^N$. -/
  U : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)

/-- Fast-timescale trajectory $\frac{dz}{dt} = U(z, \epsilon)$ of an unsplit singularly perturbed
system on a time set $T \subseteq \mathbb{R}$. -/
def OriginalSingularSystem.IsFastTrajectory {N : ℕ} (orig : OriginalSingularSystem N) (ε : ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin N)) (T : Set ℝ) : Prop :=
  ∀ t ∈ T, HasDerivAt z (orig.U (z t) ε) t

/-- An $\epsilon$-dependent $C^k$ invertible coordinate transformation between an open state domain
$U_z \subseteq \mathbb{R}^N$ and a split domain $W \subseteq \mathbb{R}^{N_x} \times
\mathbb{R}^{N_y}$ over parameter interval $I_\epsilon \subseteq \mathbb{R}$. -/
structure FastSlowSplitTransform (N Nx Ny : ℕ)
    (Uz : Set (EuclideanSpace ℝ (Fin N)))
    (W : Set (EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny)))
    (Iε : Set ℝ) (k : ℕ) where
  /-- Dimension compatibility $N = N_x + N_y$. -/
  dim_eq : N = Nx + Ny
  /-- Forward coordinate map $z \mapsto (x, y)$ at parameter $\epsilon$. -/
  toSplit : EuclideanSpace ℝ (Fin N) → ℝ →
    EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny)
  /-- Inverse coordinate map $(x, y) \mapsto z$ at parameter $\epsilon$. -/
  fromSplit : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) → ℝ →
    EuclideanSpace ℝ (Fin N)
  /-- Forward image lands in $W$. -/
  toSplit_mem : ∀ z ∈ Uz, ∀ ε ∈ Iε, toSplit z ε ∈ W
  /-- Inverse image lands in $U_z$. -/
  fromSplit_mem : ∀ p ∈ W, ∀ ε ∈ Iε, fromSplit p ε ∈ Uz
  /-- Left inverse identity on $U_z \times I_\epsilon$. -/
  left_inv : ∀ z ∈ Uz, ∀ ε ∈ Iε, fromSplit (toSplit z ε) ε = z
  /-- Right inverse identity on $W \times I_\epsilon$. -/
  right_inv : ∀ p ∈ W, ∀ ε ∈ Iε, toSplit (fromSplit p ε) ε = p
  /-- Joint $C^k$ smoothness of `toSplit`. -/
  contDiffOn_toSplit : ContDiffOn ℝ ((k : ℕ) : WithTop ℕ∞)
    (fun q : EuclideanSpace ℝ (Fin N) × ℝ ↦ toSplit q.1 q.2) (Uz ×ˢ Iε)
  /-- Joint $C^k$ smoothness of `fromSplit`. -/
  contDiffOn_fromSplit : ContDiffOn ℝ ((k : ℕ) : WithTop ℕ∞)
    (fun q : (EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny)) × ℝ ↦
      fromSplit q.1 q.2) (W ×ˢ Iε)

/-- Predicate that $\epsilon \frac{dz}{d\tau} = U(z, \epsilon)$ exhibits a fast-slow split into
$(x, y) \in \mathbb{R}^{N_x} \times \mathbb{R}^{N_y}$ ($N = N_x + N_y$) governed by `sys` over
$U_z \leftrightarrow U_x \times U_y$ and $\epsilon \in I_\epsilon$. -/
def OriginalSingularSystem.ExhibitsFastSlowSplit {N : ℕ} (orig : OriginalSingularSystem N)
    (Nx Ny : ℕ) (Uz : Set (EuclideanSpace ℝ (Fin N)))
    (Ux : Set (EuclideanSpace ℝ (Fin Nx))) (Uy : Set (EuclideanSpace ℝ (Fin Ny)))
    (I Iε : Set ℝ) (r : ℕ) (sys : FastSlowSystem Nx Ny)
    (tr : FastSlowSplitTransform N Nx Ny Uz (Ux ×ˢ Uy) Iε (r + 1)) : Prop :=
  IsOpen Uz ∧ Iε ⊆ I ∧ sys.IsFastSlowOn Ux Uy I r ∧
    ∀ ε ∈ Iε, ∀ z : ℝ → EuclideanSpace ℝ (Fin N), ∀ T : Set ℝ,
      (∀ t ∈ T, z t ∈ Uz) →
      (orig.IsFastTrajectory ε z T ↔
        sys.IsFastTrajectory ε (fun t ↦ (tr.toSplit (z t) ε).1)
          (fun t ↦ (tr.toSplit (z t) ε).2) T)

end FastSlowDefinitions

/-! ### 2. Slow Manifold Persistence and Fenichel Normal Form -/

section SlowManifoldAndFenichel

/-- The slow manifold graph $M_\epsilon = \{(x, y) \in V_x \times \mathbb{R}^{N_y} \mid y =
y^*(x, \epsilon)\}$. -/
def slowManifoldGraph {Nx Ny : ℕ} (Vx : Set (EuclideanSpace ℝ (Fin Nx)))
    (yStar : EuclideanSpace ℝ (Fin Nx) → ℝ → EuclideanSpace ℝ (Fin Ny)) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny)) :=
  {p | p.1 ∈ Vx ∧ p.2 = yStar p.1 ε}

/-- Membership characterization for `slowManifoldGraph`. -/
@[simp]
theorem mem_slowManifoldGraph_iff {Nx Ny : ℕ} {Vx : Set (EuclideanSpace ℝ (Fin Nx))}
    {yStar : EuclideanSpace ℝ (Fin Nx) → ℝ → EuclideanSpace ℝ (Fin Ny)} {ε : ℝ}
    {p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny)} :
    p ∈ slowManifoldGraph Vx yStar ε ↔ p.1 ∈ Vx ∧ p.2 = yStar p.1 ε :=
  Iff.rfl

/-- Local invariance of the graph $M_\epsilon = \{(x, y) : x \in V_x, y = y^*(x, \epsilon)\}$ under
`sys` via the tangency invariance PDE $\epsilon D_x y^*(x, \epsilon)[g(x, y^*(x, \epsilon),
\epsilon)] = f(x, y^*(x, \epsilon), \epsilon)$ on $V_x$. -/
def FastSlowSystem.IsLocallyInvariantGraph {Nx Ny : ℕ} (sys : FastSlowSystem Nx Ny)
    (Vx : Set (EuclideanSpace ℝ (Fin Nx))) (Uy : Set (EuclideanSpace ℝ (Fin Ny)))
    (yStar : EuclideanSpace ℝ (Fin Nx) → ℝ → EuclideanSpace ℝ (Fin Ny)) (ε : ℝ) : Prop :=
  (∀ x ∈ Vx, yStar x ε ∈ Uy) ∧
    ∀ x ∈ Vx, ε • fderiv ℝ (fun x' ↦ yStar x' ε) x (sys.g x (yStar x ε) ε) =
      sys.f x (yStar x ε) ε

/-- Any trajectory $(x(t), y^*(x(t), \epsilon))$ whose slow coordinate solves the reduced ODE
$\frac{dx}{dt} = \epsilon g(x, y^*(x, \epsilon), \epsilon)$ in $V_x$ for $C^1$ locally invariant
$y^*$ is an exact fast-time trajectory of `sys`. -/
theorem FastSlowSystem.isFastTrajectory_on_slowManifoldGraph {Nx Ny : ℕ}
    (sys : FastSlowSystem Nx Ny) {Vx : Set (EuclideanSpace ℝ (Fin Nx))}
    {Uy : Set (EuclideanSpace ℝ (Fin Ny))}
    {yStar : EuclideanSpace ℝ (Fin Nx) → ℝ → EuclideanSpace ℝ (Fin Ny)} {ε : ℝ}
    (hVx : IsOpen Vx)
    (hy_diff : ContDiffOn ℝ 1 (fun x ↦ yStar x ε) Vx)
    (hinv : sys.IsLocallyInvariantGraph Vx Uy yStar ε)
    {x : ℝ → EuclideanSpace ℝ (Fin Nx)} {T : Set ℝ}
    (hx_mem : ∀ t ∈ T, x t ∈ Vx)
    (hx_ode : ∀ t ∈ T, HasDerivAt x (ε • sys.g (x t) (yStar (x t) ε) ε) t) :
    sys.IsFastTrajectory ε x (fun t ↦ yStar (x t) ε) T := by
  intro t ht
  refine ⟨hx_ode t ht, ?_⟩
  have hdiff_at : DifferentiableAt ℝ (fun x' ↦ yStar x' ε) (x t) :=
    (hy_diff.contDiffAt (hVx.mem_nhds (hx_mem t ht))).differentiableAt one_ne_zero
  have hchain : HasDerivAt (fun s ↦ yStar (x s) ε)
      (fderiv ℝ (fun x' ↦ yStar x' ε) (x t) (ε • sys.g (x t) (yStar (x t) ε) ε)) t :=
    hdiff_at.hasFDerivAt.comp_hasDerivAt t (hx_ode t ht)
  rw [map_smul, hinv.2 (x t) (hx_mem t ht)] at hchain
  exact hchain

/-- **Slow Manifold Persistence for Normally Stable Fast-Slow Systems**: given a normally stable
$C^{r+2}$ fast-slow system on $U_x \times U_y \times I$ possessing a $C^{r+2}$ critical-manifold
graph $y = y_0(x)$ over $U_x$ and a compact subset $K_x \subseteq U_x$, there exist an open
neighborhood $K_x \subseteq V_x \subseteq U_x$, a threshold $\epsilon_0 > 0$, constants $C_0 \ge 0$,
$\mu > 0$, $C_{\mathrm{attr}} \ge 1$, $\delta > 0$, and a $C^{r+1}$ slow-manifold function
$y^*(x, \epsilon)$ such that $M_\epsilon = \{(x, y) : y = y^*(x, \epsilon)\}$ is locally invariant
and $C^{r+1}$-invariant as a submanifold for all $|\epsilon| < \epsilon_0$, agrees with $y_0$ at
$\epsilon = 0$ to $O(|\epsilon|)$, and attracts nearby trajectories exponentially in fast time. -/
theorem FastSlowSystem.exists_slowManifold_locallyInvariant {Nx Ny : ℕ}
    (sys : FastSlowSystem Nx Ny)
    {Ux Ks : Set (EuclideanSpace ℝ (Fin Nx))} {Uy : Set (EuclideanSpace ℝ (Fin Ny))}
    {I : Set ℝ} {y0 : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ny)} {r : ℕ}
    (hns : sys.IsNormallyStableOn Ux Uy I r)
    (hKs_comp : IsCompact Ks) (hKs_sub : Ks ⊆ Ux)
    (hy0_cd : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞) y0 Ux)
    (hy0_mem : ∀ x ∈ Ux, y0 x ∈ Uy)
    (hy0_crit : ∀ x ∈ Ux, sys.f x (y0 x) 0 = 0) :
    ∃ (Vx : Set (EuclideanSpace ℝ (Fin Nx))) (ε₀ C₀ μ Cattr δ : ℝ)
      (yStar : EuclideanSpace ℝ (Fin Nx) → ℝ → EuclideanSpace ℝ (Fin Ny)),
      IsOpen Vx ∧ Ks ⊆ Vx ∧ Vx ⊆ Ux ∧ 0 < ε₀ ∧ Metric.ball (0 : ℝ) ε₀ ⊆ I ∧
      0 ≤ C₀ ∧ 0 < μ ∧ 1 ≤ Cattr ∧ 0 < δ ∧
      ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
        (fun p : EuclideanSpace ℝ (Fin Nx) × ℝ ↦ yStar p.1 p.2) (Vx ×ˢ Metric.ball 0 ε₀) ∧
      (∀ x ∈ Vx, yStar x 0 = y0 x) ∧
      (∀ x ∈ Vx, ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, ‖yStar x ε - y0 x‖ ≤ C₀ * |ε|) ∧
      (∀ ε ∈ Metric.ball (0 : ℝ) ε₀, sys.IsLocallyInvariantGraph Vx Uy yStar ε) ∧
      (∀ ε ∈ Metric.ball (0 : ℝ) ε₀,
        Dynamics.IsCkInvariantSubmanifold (r + 1 : ℕ∞) (Uy ×ˢ Vx)
          (Dynamics.partialGraphSet Vx (fun x ↦ yStar x ε)) Nx
          (Dynamics.slowFastRescale (fun y x ε' ↦ sys.f x y ε')
            (fun y x ε' ↦ sys.g x y ε') ε)) ∧
      (∀ ε ∈ Metric.ball (0 : ℝ) ε₀,
        ∀ {x : ℝ → EuclideanSpace ℝ (Fin Nx)} {y : ℝ → EuclideanSpace ℝ (Fin Ny)} {T : ℝ},
          (∀ t ∈ Set.Icc 0 T,
            HasDerivAt x (ε • sys.g (x t) (y t) ε) t ∧
            HasDerivAt y (sys.f (x t) (y t) ε) t ∧
            x t ∈ Vx ∧ y t ∈ Uy ∧ ‖y t - yStar (x t) ε‖ ≤ δ) →
          ∀ t ∈ Set.Icc 0 T,
            ‖y t - yStar (x t) ε‖ ≤ Cattr * Real.exp (-μ * t) * ‖y 0 - yStar (x 0) ε‖) := by
  rcases hns with ⟨hr, hUx, hUy, hI, h0I, hf_cd, hg_cd, hhurw⟩
  let fF : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx) → ℝ →
      EuclideanSpace ℝ (Fin Ny) := fun y x ε ↦ sys.f x y ε
  let gF : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx) → ℝ →
      EuclideanSpace ℝ (Fin Nx) := fun y x ε ↦ sys.g x y ε
  let swap3 : EuclideanSpace ℝ (Fin Ny) × EuclideanSpace ℝ (Fin Nx) × ℝ →
      EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ :=
    fun q ↦ (q.2.1, q.1, q.2.2)
  have hswap_cd : ContDiff ℝ ⊤ swap3 :=
    (contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  have hswap_maps : MapsTo swap3 (Uy ×ˢ Ux ×ˢ I) (Ux ×ˢ Uy ×ˢ I) :=
    fun _ hq ↦ ⟨hq.2.1, hq.1, hq.2.2⟩
  have hfF : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin Ny) × EuclideanSpace ℝ (Fin Nx) × ℝ ↦
        fF q.1 q.2.1 q.2.2) (Uy ×ˢ Ux ×ˢ I) :=
    hf_cd.comp (hswap_cd.of_le le_top).contDiffOn hswap_maps
  have hgF : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin Ny) × EuclideanSpace ℝ (Fin Nx) × ℝ ↦
        gF q.1 q.2.1 q.2.2) (Uy ×ˢ Ux ×ˢ I) :=
    hg_cd.comp (hswap_cd.of_le le_top).contDiffOn hswap_maps
  have hP_open : IsOpen (Ux ×ˢ Uy ×ˢ I) := hUx.prod (hUy.prod hI)
  have hattr : Dynamics.IsAttractingSlowFastCritical fF Uy Ux y0 := by
    refine ⟨⟨hUy, hUx, hy0_mem, hy0_crit⟩, fun x hx ↦ ⟨?_, ?_⟩⟩
    · have hpt : (x, y0 x, (0 : ℝ)) ∈ Ux ×ˢ Uy ×ˢ I := ⟨hx, hy0_mem x hx, h0I⟩
      have hd3 : DifferentiableAt ℝ
          (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
            sys.f q.1 q.2.1 q.2.2) (x, y0 x, (0 : ℝ)) :=
        (hf_cd.contDiffAt (hP_open.mem_nhds hpt)).differentiableAt (by positivity)
      have hinj : ContDiff ℝ ⊤
          (fun y : EuclideanSpace ℝ (Fin Ny) ↦ (x, y, (0 : ℝ))) :=
        contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
      exact hd3.comp (y0 x) ((hinj.differentiable (by simp)) (y0 x))
    · exact (sys.fastJacobianMatrix_isHurwitzStable_iff_complexifiedSpectrum x (y0 x)).mp
        (hhurw x hx (y0 x) (hy0_mem x hx) (hy0_crit x hx))
  obtain ⟨Vx, ε₀, C₀, μ, Cattr, δ, yStar, hpers, hdecay⟩ :=
    Dynamics.fenichel_slowManifold_attracting hr hUy hUx hI h0I hKs_comp hKs_sub
      hfF hgF hy0_cd hattr
  rcases hpers with ⟨hVx_open, hKs_subV, hVx_subU, hε₀_pos, hε₀_subI, hC₀_nn,
    hyS_cd, hyS_zero, hyS_mem, hyS_pde, hyS_dist⟩
  rcases hdecay with ⟨hμ_pos, hCattr_ge, hδ_pos, hdecay_traj⟩
  have hk : (1 : ℕ∞) ≤ (r + 1 : ℕ∞) := by simp
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin Nx)) = Nx := by
    simp [finrank_euclideanSpace]
  refine ⟨Vx, ε₀, C₀, μ, Cattr, δ, yStar, hVx_open, hKs_subV, hVx_subU, hε₀_pos, hε₀_subI,
    hC₀_nn, hμ_pos, hCattr_ge, hδ_pos, hyS_cd, hyS_zero, hyS_dist, ?_, ?_, ?_⟩
  · intro ε hε
    refine ⟨fun x hx ↦ hyS_mem x hx ε hε, fun x hx ↦ ?_⟩
    exact Dynamics.invarianceResidualPDE_eq_zero_iff.mp (hyS_pde x hx ε hε)
  · intro ε hε
    have hpair : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin Nx) ↦ (x, ε)) :=
      contDiff_id.prodMk contDiff_const
    have hslice : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) (fun x ↦ yStar x ε) Vx :=
      hyS_cd.comp (hpair.of_le le_top).contDiffOn (fun x hx ↦ ⟨hx, hε⟩)
    have hslice' : ContDiffOn ℝ (r + 1 : ℕ∞) (fun x ↦ yStar x ε) Vx :=
      hslice.of_le (le_of_eq (by push_cast; rfl))
    have hsub := (Dynamics.isCkInvariantSubmanifold_slowFastRescale_iff hk hUy hVx_open ε hslice'
      (fun x hx ↦ hyS_mem x hx ε hε)).mpr (fun x hx ↦ hyS_pde x hx ε hε)
    rwa [hfinrank] at hsub
  · intro ε hε x y T htraj t ht
    refine hdecay_traj ε hε (x := y) (y := x) (fun τ hτ ↦ ?_) t ht
    obtain ⟨hx_d, hy_d, hx_m, hy_m, hnorm⟩ := htraj τ hτ
    exact ⟨hy_d.prodMk hx_d, hy_m, hx_m, hnorm⟩

private lemma scalar_hadamard_fast {Nx Ny r : ℕ}
    {Vx : Set (EuclideanSpace ℝ (Fin Nx))} (hVx : IsOpen Vx)
    {Δ ε₀ : ℝ} (hΔ : 0 < Δ) (hε₀ : 0 < ε₀)
    {φ : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ → ℝ}
    (hφ : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) φ
      (Vx ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin Ny)) Δ ×ˢ Metric.ball (0 : ℝ) ε₀)) :
    ∃ G : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ →
        (EuclideanSpace ℝ (Fin Ny) →L[ℝ] ℝ),
      ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞) G
        (Vx ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin Ny)) Δ ×ˢ Metric.ball (0 : ℝ) ε₀) ∧
      (∀ x ∈ Vx, ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin Ny)) Δ,
        ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, φ (x, y, ε) - φ (x, 0, ε) = G (x, y, ε) y) ∧
      (∀ x ∈ Vx, G (x, 0, 0) = fderiv ℝ (fun y' ↦ φ (x, y', 0)) 0) := by
  let U := Vx ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin Ny)) Δ ×ˢ Metric.ball (0 : ℝ) ε₀
  have hU_open : IsOpen U := hVx.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)
  let inY : EuclideanSpace ℝ (Fin Ny) →L[ℝ]
      EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ :=
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin Nx))
      (EuclideanSpace ℝ (Fin Ny) × ℝ)).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin Ny)) ℝ)
  let postLM : (EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ →L[ℝ] ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin Ny) →L[ℝ] ℝ) :=
    { toFun := fun L ↦ L.comp inY
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let post := postLM.toContinuousLinearMap
  let dφY : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ →
      (EuclideanSpace ℝ (Fin Ny) →L[ℝ] ℝ) :=
    fun q ↦ post (fderiv ℝ φ q)
  have hdφ : ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞) (fderiv ℝ φ) U := by
    have hfw := hφ.fderivWithin hU_open.uniqueDiffOn (m := (r : ℕ∞)) (by norm_cast)
    exact hfw.congr fun q hq ↦ (fderivWithin_of_isOpen hU_open hq).symm
  have hdφY : ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞) dφY U :=
    post.contDiff.contDiffOn.comp hdφ (mapsTo_univ _ _)
  let seg : (EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ) × ℝ →
      EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ :=
    fun ps ↦ (ps.1.1, ps.2 • ps.1.2.1, ps.1.2.2)
  have hseg_cd : ContDiff ℝ ⊤ seg :=
    (contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.smul (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).prodMk
        (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))
  have hseg_maps : MapsTo seg (U ×ˢ uIcc (0 : ℝ) 1) U := by
    rintro ⟨⟨x, y, ε⟩, s⟩ ⟨⟨hx, hy, hε⟩, hs⟩
    rw [uIcc_of_le zero_le_one] at hs
    refine ⟨hx, ?_, hε⟩
    rw [Metric.mem_ball, dist_zero_right] at hy ⊢
    calc ‖s • y‖ = |s| * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)
          (norm_nonneg y)
      _ < Δ := by simpa using hy
  let F_int : (EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ) → ℝ →
      (EuclideanSpace ℝ (Fin Ny) →L[ℝ] ℝ) :=
    fun p s ↦ dφY (p.1, s • p.2.1, p.2.2)
  have hF_cd : ContDiffOn ℝ (r : ℕ∞) F_int.uncurry (U ×ˢ uIcc (0 : ℝ) 1) := by
    have h1 : ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞) (dφY ∘ seg) (U ×ˢ uIcc (0 : ℝ) 1) :=
      hdφY.comp (hseg_cd.of_le le_top).contDiffOn hseg_maps
    exact h1.of_le (le_of_eq (by push_cast; rfl))
  let G : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ →
      (EuclideanSpace ℝ (Fin Ny) →L[ℝ] ℝ) :=
    fun p ↦ ∫ s in (0 : ℝ)..1, F_int p s
  have hG_cd : ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞) G U :=
    (hF_cd.parametric_intervalIntegral hU_open).of_le (le_of_eq (by push_cast; rfl))
  have hdφY_eq : ∀ x ∈ Vx, ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin Ny)) Δ,
      ∀ ε ∈ Metric.ball (0 : ℝ) ε₀,
      dφY (x, y, ε) = fderiv ℝ (fun y' ↦ φ (x, y', ε)) y := by
    intro x hx y hy ε hε
    have hpt : (x, y, ε) ∈ U := ⟨hx, hy, hε⟩
    have hd_at : DifferentiableAt ℝ φ (x, y, ε) :=
      (hφ.contDiffAt (hU_open.mem_nhds hpt)).differentiableAt (by positivity)
    have hinj : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin Ny) ↦ (x, y', ε)) inY y :=
      ((hasFDerivAt_const x y).prodMk
        ((hasFDerivAt_id y).prodMk (hasFDerivAt_const ε y))).congr_fderiv (by ext v <;> rfl)
    exact ((hd_at.hasFDerivAt.comp y hinj).fderiv).symm
  refine ⟨G, hG_cd, ?_, ?_⟩
  · intro x hx y hy ε hε
    have hp : (x, y, ε) ∈ U := ⟨hx, hy, hε⟩
    have hint_cont : ContinuousOn (fun s : ℝ ↦ F_int (x, y, ε) s) (uIcc 0 1) := by
      have hp_map : Continuous (fun s : ℝ ↦ ((x, y, ε), s)) :=
        continuous_const.prodMk continuous_id
      exact hF_cd.continuousOn.comp hp_map.continuousOn (fun s hs ↦ ⟨hp, hs⟩)
    have hint : IntervalIntegrable (fun s : ℝ ↦ F_int (x, y, ε) s) volume 0 1 :=
      hint_cont.intervalIntegrable
    rw [show G (x, y, ε) y = ∫ s in (0 : ℝ)..1, F_int (x, y, ε) s y from
      ContinuousLinearMap.intervalIntegral_apply hint y]
    have hderiv_s : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ φ (x, t • y, ε)) (F_int (x, y, ε) s y) s := by
      intro s hs
      have hps : (x, s • y, ε) ∈ U := hseg_maps (x := ((x, y, ε), s)) ⟨hp, hs⟩
      have hd_at : DifferentiableAt ℝ φ (x, s • y, ε) :=
        (hφ.contDiffAt (hU_open.mem_nhds hps)).differentiableAt (by positivity)
      have hlin : HasDerivAt (fun t : ℝ ↦ s • y + (t - s) • y) y s := by
        simpa using ((hasDerivAt_id s).sub_const s).smul_const y |>.const_add (s • y)
      have hsm : HasDerivAt (fun t : ℝ ↦ t • y) y s := by
        refine hlin.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
        dsimp; rw [sub_smul, add_sub_cancel]
      have hinj_s : HasDerivAt (fun t : ℝ ↦ (x, t • y, ε)) (inY y) s :=
        (hasDerivAt_const s x).prodMk (hsm.prodMk (hasDerivAt_const s ε))
      exact hd_at.hasFDerivAt.comp_hasDerivAt s hinj_s
    have hint_val : IntervalIntegrable (fun s : ℝ ↦ F_int (x, y, ε) s y) volume 0 1 :=
      ((ContinuousLinearMap.apply ℝ ℝ y).continuous.comp_continuousOn hint_cont).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_s hint_val
    simpa using hftc.symm
  · intro x hx
    have h0y : (0 : EuclideanSpace ℝ (Fin Ny)) ∈ Metric.ball 0 Δ := Metric.mem_ball_self hΔ
    have h0e : (0 : ℝ) ∈ Metric.ball 0 ε₀ := Metric.mem_ball_self hε₀
    change (∫ s in (0 : ℝ)..1, dφY (x, s • (0 : EuclideanSpace ℝ (Fin Ny)), 0)) = _
    simp only [smul_zero, intervalIntegral.integral_const, sub_zero, one_smul]
    exact hdφY_eq x hx 0 h0y 0 h0e

private lemma scalar_hadamard_eps {Nx r : ℕ}
    {Vx : Set (EuclideanSpace ℝ (Fin Nx))} (hVx : IsOpen Vx)
    {ε₀ : ℝ}
    {ψ : EuclideanSpace ℝ (Fin Nx) × ℝ → ℝ}
    (hψ : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) ψ (Vx ×ˢ Metric.ball (0 : ℝ) ε₀)) :
    ∃ H : EuclideanSpace ℝ (Fin Nx) × ℝ → ℝ,
      ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞) H (Vx ×ˢ Metric.ball (0 : ℝ) ε₀) ∧
      ∀ x ∈ Vx, ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, ψ (x, ε) - ψ (x, 0) = ε * H (x, ε) := by
  let W := Vx ×ˢ Metric.ball (0 : ℝ) ε₀
  have hW_open : IsOpen W := hVx.prod Metric.isOpen_ball
  let eEps : EuclideanSpace ℝ (Fin Nx) × ℝ := ((0 : EuclideanSpace ℝ (Fin Nx)), (1 : ℝ))
  let dψE : EuclideanSpace ℝ (Fin Nx) × ℝ → ℝ := fun q ↦ fderiv ℝ ψ q eEps
  have hdψ : ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞) (fderiv ℝ ψ) W :=
    (hψ.fderivWithin hW_open.uniqueDiffOn (m := (r : ℕ∞)) (by norm_cast)).congr
      fun q hq ↦ (fderivWithin_of_isOpen hW_open hq).symm
  have hdψE : ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞) dψE W :=
    (ContinuousLinearMap.apply ℝ ℝ eEps).contDiff.contDiffOn.comp hdψ (mapsTo_univ _ _)
  let seg : (EuclideanSpace ℝ (Fin Nx) × ℝ) × ℝ → EuclideanSpace ℝ (Fin Nx) × ℝ :=
    fun ps ↦ (ps.1.1, ps.2 * ps.1.2)
  have hseg_cd : ContDiff ℝ ⊤ seg :=
    (contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_snd.mul (contDiff_snd.comp contDiff_fst))
  have hseg_maps : MapsTo seg (W ×ˢ uIcc (0 : ℝ) 1) W := by
    rintro ⟨⟨x, ε⟩, s⟩ ⟨⟨hx, hε⟩, hs⟩
    rw [uIcc_of_le zero_le_one] at hs
    refine ⟨hx, ?_⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε ⊢
    calc |s * ε| = |s| * |ε| := abs_mul s ε
      _ ≤ 1 * |ε| :=
          mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩) (abs_nonneg ε)
      _ < ε₀ := by simpa using hε
  let F_int : EuclideanSpace ℝ (Fin Nx) × ℝ → ℝ → ℝ :=
    fun p s ↦ dψE (p.1, s * p.2)
  have hF_cd : ContDiffOn ℝ (r : ℕ∞) F_int.uncurry (W ×ˢ uIcc (0 : ℝ) 1) :=
    (hdψE.comp (hseg_cd.of_le le_top).contDiffOn hseg_maps).of_le
      (le_of_eq (by push_cast; rfl))
  let H : EuclideanSpace ℝ (Fin Nx) × ℝ → ℝ := fun p ↦ ∫ s in (0 : ℝ)..1, F_int p s
  have hH_cd : ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞) H W :=
    (hF_cd.parametric_intervalIntegral hW_open).of_le (le_of_eq (by push_cast; rfl))
  refine ⟨H, hH_cd, fun x hx ε hε ↦ ?_⟩
  have hp : (x, ε) ∈ W := ⟨hx, hε⟩
  have hint_cont : ContinuousOn (fun s : ℝ ↦ F_int (x, ε) s) (uIcc 0 1) :=
    hF_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs ↦ ⟨hp, hs⟩)
  have hderiv_s : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ ψ (x, t * ε)) (ε * F_int (x, ε) s) s := by
    intro s hs
    have hps : (x, s * ε) ∈ W := hseg_maps (x := ((x, ε), s)) ⟨hp, hs⟩
    have hd_at : DifferentiableAt ℝ ψ (x, s * ε) :=
      (hψ.contDiffAt (hW_open.mem_nhds hps)).differentiableAt (by positivity)
    have hmul : HasDerivAt (fun t : ℝ ↦ t * ε) ε s := by
      simpa using (hasDerivAt_id s).mul_const ε
    have hpair : HasDerivAt (fun t : ℝ ↦ (x, t * ε))
        ((0 : EuclideanSpace ℝ (Fin Nx)), ε) s :=
      (hasDerivAt_const s x).prodMk hmul
    have hc := hd_at.hasFDerivAt.comp_hasDerivAt s hpair
    have hsm : ((0 : EuclideanSpace ℝ (Fin Nx)), ε) = ε • eEps := by simp [eEps]
    rw [hsm, map_smul, smul_eq_mul] at hc
    exact hc
  have hint_mul : IntervalIntegrable (fun s : ℝ ↦ ε * F_int (x, ε) s) volume 0 1 :=
    hint_cont.intervalIntegrable.const_mul ε
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_s hint_mul
  rw [intervalIntegral.integral_const_mul] at hftc
  simpa [H] using hftc.symm

/-- Fenichel normal form data on $(\tilde{x}, \tilde{y}) \in \mathbb{R}^{N_x} \times
\mathbb{R}^{N_y}$ governing $\frac{d\tilde{y}}{dt} = A(\tilde{x}, \tilde{y}, \epsilon)\tilde{y}$
and $\frac{d\tilde{x}}{dt} = \epsilon \tilde{g}(\tilde{x}, \tilde{y}, \epsilon)$. -/
structure FenichelNormalFormData (Nx Ny : ℕ) where
  /-- Fast linear-factor matrix field $A(\tilde{x}, \tilde{y}, \epsilon) \in \mathbb{R}^{N_y
  \times N_y}$. -/
  A : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ny) → ℝ → Matrix (Fin Ny) (Fin Ny) ℝ
  /-- Slow drift field $\tilde{g}(\tilde{x}, \tilde{y}, \epsilon) \in \mathbb{R}^{N_x}$. -/
  gTilde : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ny) → ℝ →
    EuclideanSpace ℝ (Fin Nx)

/-- Fast-timescale trajectory predicate for `FenichelNormalFormData`. -/
def FenichelNormalFormData.IsFastTrajectory {Nx Ny : ℕ} (fnf : FenichelNormalFormData Nx Ny)
    (ε : ℝ) (xT : ℝ → EuclideanSpace ℝ (Fin Nx)) (yT : ℝ → EuclideanSpace ℝ (Fin Ny))
    (T : Set ℝ) : Prop :=
  ∀ t ∈ T, HasDerivAt xT (ε • fnf.gTilde (xT t) (yT t) ε) t ∧
    HasDerivAt yT (WithLp.toLp 2 (fnf.A (xT t) (yT t) ε *ᵥ (yT t).ofLp)) t

/-- **Fenichel Normal Form Lemma**: around any compact subset $K_x \subseteq U_x$ of a normally
stable $C^{r+3}$ fast-slow system with critical manifold $y = y_0(x)$, there exist an open
neighborhood $K_x \subseteq V_x \subseteq U_x$, radii $\Delta > 0$ and $\epsilon_1 > 0$, a
$C^{r+2}$ slow-manifold graph $y^*(x, \epsilon)$, and $C^r$ Fenichel normal form data $(A,
\tilde{g})$ on $V_x \times B(0, \Delta) \times B(0, \epsilon_1)$ such that $A(\tilde{x}, 0, 0)$ is
Hurwitz stable for all $\tilde{x} \in V_x$ and $(\tilde{x}, \tilde{y}) = (x, y - y^*(x, \epsilon))$
conjugates `sys.IsFastTrajectory` to `fnf.IsFastTrajectory`. -/
theorem FastSlowSystem.exists_fenichelNormalForm {Nx Ny : ℕ} (sys : FastSlowSystem Nx Ny)
    {Ux Ks : Set (EuclideanSpace ℝ (Fin Nx))} {Uy : Set (EuclideanSpace ℝ (Fin Ny))}
    {I : Set ℝ} {y0 : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ny)} {r : ℕ}
    (hns : sys.IsNormallyStableOn Ux Uy I (r + 1))
    (hKs_comp : IsCompact Ks) (hKs_sub : Ks ⊆ Ux)
    (hy0_cd : ContDiffOn ℝ ((r + 3 : ℕ) : WithTop ℕ∞) y0 Ux)
    (hy0_mem : ∀ x ∈ Ux, y0 x ∈ Uy)
    (hy0_crit : ∀ x ∈ Ux, sys.f x (y0 x) 0 = 0) :
    ∃ (Vx : Set (EuclideanSpace ℝ (Fin Nx))) (Δ ε₁ : ℝ)
      (yStar : EuclideanSpace ℝ (Fin Nx) → ℝ → EuclideanSpace ℝ (Fin Ny))
      (fnf : FenichelNormalFormData Nx Ny),
      IsOpen Vx ∧ Ks ⊆ Vx ∧ Vx ⊆ Ux ∧ 0 < Δ ∧ 0 < ε₁ ∧ Metric.ball (0 : ℝ) ε₁ ⊆ I ∧
      ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
        (fun p : EuclideanSpace ℝ (Fin Nx) × ℝ ↦ yStar p.1 p.2) (Vx ×ˢ Metric.ball 0 ε₁) ∧
      (∀ i j : Fin Ny, ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
          fnf.A q.1 q.2.1 q.2.2 i j)
        (Vx ×ˢ Metric.ball 0 Δ ×ˢ Metric.ball 0 ε₁)) ∧
      ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
          fnf.gTilde q.1 q.2.1 q.2.2)
        (Vx ×ˢ Metric.ball 0 Δ ×ˢ Metric.ball 0 ε₁) ∧
      (∀ x ∈ Vx, (fnf.A x 0 0).IsHurwitzStable) ∧
      (∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
        ∀ (x : ℝ → EuclideanSpace ℝ (Fin Nx)) (y : ℝ → EuclideanSpace ℝ (Fin Ny)) (T : Set ℝ),
          (∀ t ∈ T, x t ∈ Vx ∧ y t - yStar (x t) ε ∈ Metric.ball 0 Δ) →
          (sys.IsFastTrajectory ε x y T ↔
            fnf.IsFastTrajectory ε x (fun t ↦ y t - yStar (x t) ε) T)) := by
  obtain ⟨Vx₀, ε₀, C₀, _, _, _, yStar, hVx₀_open, hKs_subV₀, hVx₀_subU, hε₀_pos, hε₀_subI,
    hC₀_nn, _, _, _, hyS_cd, hyS_zero, hyS_dist, hyS_inv, _, _⟩ :=
    sys.exists_slowManifold_locallyInvariant hns hKs_comp hKs_sub hy0_cd hy0_mem hy0_crit
  rcases hns with ⟨_, hUx, hUy, hI, _, hf_cd, hg_cd, hhurw⟩
  have hy0_K_comp : IsCompact (y0 '' Ks) :=
    hKs_comp.image_of_continuousOn (hy0_cd.mono hKs_sub).continuousOn
  have hy0_K_sub : y0 '' Ks ⊆ Uy := by rintro _ ⟨x, hx, rfl⟩; exact hy0_mem x (hKs_sub hx)
  obtain ⟨ρ, hρ_pos, hthick⟩ := hy0_K_comp.exists_thickening_subset_open hUy hy0_K_sub
  let Vx' : Set (EuclideanSpace ℝ (Fin Nx)) :=
    Vx₀ ∩ (y0 ⁻¹' Metric.thickening (ρ / 2) (y0 '' Ks))
  have hVx'_open : IsOpen Vx' := by
    have hy0_cont : ContinuousOn y0 Vx₀ := (hy0_cd.mono hVx₀_subU).continuousOn
    exact hy0_cont.isOpen_inter_preimage hVx₀_open Metric.isOpen_thickening
  have hKs_subV' : Ks ⊆ Vx' := fun x hx ↦
    ⟨hKs_subV₀ hx, Metric.self_subset_thickening (by linarith) _ (mem_image_of_mem y0 hx)⟩
  have hVx'_subV₀ : Vx' ⊆ Vx₀ := inter_subset_left
  let Δ : ℝ := ρ / 4
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; linarith
  let ε₁ : ℝ := min ε₀ ((ρ / 4) / (C₀ + 1))
  have hε₁_pos : 0 < ε₁ := lt_min hε₀_pos (div_pos (by linarith) (by linarith))
  have hε₁_le : ε₁ ≤ ε₀ := min_le_left _ _
  have hball_e : Metric.ball (0 : ℝ) ε₁ ⊆ Metric.ball (0 : ℝ) ε₀ := Metric.ball_subset_ball hε₁_le
  have hshift_mem : ∀ x ∈ Vx', ∀ yT ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin Ny)) Δ,
      ∀ ε ∈ Metric.ball (0 : ℝ) ε₁, yT + yStar x ε ∈ Uy := by
    intro x hx yT hyT ε hε
    obtain ⟨z, hz_mem, hz_dist⟩ := Metric.mem_thickening_iff.mp hx.2
    have hyS_d : ‖yStar x ε - y0 x‖ ≤ C₀ * |ε| := hyS_dist x hx.1 ε (hball_e hε)
    have hCε : C₀ * |ε| < ρ / 4 := by
      have habs : |ε| < (ρ / 4) / (C₀ + 1) := by
        have hlt : |ε| < ε₁ := by simpa [Metric.mem_ball, dist_zero_right] using hε
        exact hlt.trans_le (min_le_right _ _)
      have hpos1 : 0 < C₀ + 1 := by linarith
      calc C₀ * |ε| ≤ (C₀ + 1) * |ε| := by nlinarith [abs_nonneg ε]
        _ < (C₀ + 1) * ((ρ / 4) / (C₀ + 1)) := mul_lt_mul_of_pos_left habs hpos1
        _ = ρ / 4 := mul_div_cancel₀ _ hpos1.ne'
    have hyT_lt : ‖yT‖ < ρ / 4 := by simpa [Metric.mem_ball, dist_zero_right, Δ] using hyT
    have htot : dist (yT + yStar x ε) z < ρ := by
      calc dist (yT + yStar x ε) z
          ≤ dist (yT + yStar x ε) (y0 x) + dist (y0 x) z := dist_triangle _ _ _
        _ = ‖yT + (yStar x ε - y0 x)‖ + dist (y0 x) z := by
            rw [dist_eq_norm]; congr 2; abel
        _ ≤ ‖yT‖ + ‖yStar x ε - y0 x‖ + dist (y0 x) z := by
            linarith [norm_add_le yT (yStar x ε - y0 x)]
        _ < ρ / 4 + ρ / 4 + ρ / 2 := by linarith
        _ = ρ := by ring
    exact hthick (Metric.mem_thickening_iff.mpr ⟨z, hz_mem, htot⟩)
  let Udom := Vx' ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin Ny)) Δ ×ˢ Metric.ball (0 : ℝ) ε₁
  have hyS_cd' : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin Nx) × ℝ ↦ yStar p.1 p.2) (Vx' ×ˢ Metric.ball 0 ε₁) :=
    hyS_cd.mono (Set.prod_mono hVx'_subV₀ hball_e)
  let shiftMap : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ →
      EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ :=
    fun q ↦ (q.1, q.2.1 + yStar q.1 q.2.2, q.2.2)
  have hshift_cd : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞) shiftMap Udom := by
    have hproj_xe : ContDiff ℝ ⊤
        (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦ (q.1, q.2.2)) :=
      contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
    have hyS_q : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦ yStar q.1 q.2.2)
        Udom :=
      hyS_cd'.comp (hproj_xe.of_le le_top).contDiffOn (fun _ hq ↦ ⟨hq.1, hq.2.2⟩)
    exact contDiffOn_fst.prodMk
      (((contDiff_fst.comp contDiff_snd).of_le le_top).contDiffOn.add hyS_q |>.prodMk
        ((contDiff_snd.comp contDiff_snd).of_le le_top).contDiffOn)
  have hshift_maps : MapsTo shiftMap Udom (Ux ×ˢ Uy ×ˢ I) :=
    fun q hq ↦ ⟨hVx₀_subU hq.1.1, hshift_mem q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2,
      hε₀_subI (hball_e hq.2.2)⟩
  let gTilde : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ny) → ℝ →
      EuclideanSpace ℝ (Fin Nx) :=
    fun x yT ε ↦ sys.g x (yT + yStar x ε) ε
  have hgT_cd : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
        gTilde q.1 q.2.1 q.2.2) Udom :=
    (hg_cd.of_le (by norm_cast; omega)).comp hshift_cd hshift_maps
  have hf_shift_cd : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
        sys.f q.1 (q.2.1 + yStar q.1 q.2.2) q.2.2) Udom :=
    (hf_cd.of_le (by norm_cast; omega)).comp hshift_cd hshift_maps
  let W' := Vx' ×ˢ Metric.ball (0 : ℝ) ε₁
  have hW'_open : IsOpen W' := hVx'_open.prod Metric.isOpen_ball
  let inX : EuclideanSpace ℝ (Fin Nx) →L[ℝ] EuclideanSpace ℝ (Fin Nx) × ℝ :=
    ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin Nx)) ℝ
  let postXLM : (EuclideanSpace ℝ (Fin Nx) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin Ny)) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin Nx) →L[ℝ] EuclideanSpace ℝ (Fin Ny)) :=
    { toFun := fun L ↦ L.comp inX
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let postX := postXLM.toContinuousLinearMap
  let dyStarX : EuclideanSpace ℝ (Fin Nx) × ℝ →
      (EuclideanSpace ℝ (Fin Nx) →L[ℝ] EuclideanSpace ℝ (Fin Ny)) :=
    fun p ↦ postX (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin Nx) × ℝ ↦ yStar q.1 q.2) p)
  have hdyS_cd : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) dyStarX W' := by
    have hfw := hyS_cd'.fderivWithin hW'_open.uniqueDiffOn (m := ((r + 1 : ℕ) : ℕ∞)) (by norm_cast)
    have hfd : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
        (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin Nx) × ℝ ↦ yStar q.1 q.2)) W' :=
      hfw.congr fun q hq ↦ (fderivWithin_of_isOpen hW'_open hq).symm
    exact postX.contDiff.contDiffOn.comp hfd (mapsTo_univ _ _)
  have hdyStarX_eq : ∀ x ∈ Vx', ∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
      dyStarX (x, ε) = fderiv ℝ (fun x' ↦ yStar x' ε) x := by
    intro x hx ε hε
    have hp : (x, ε) ∈ W' := ⟨hx, hε⟩
    have hd : DifferentiableAt ℝ
        (fun q : EuclideanSpace ℝ (Fin Nx) × ℝ ↦ yStar q.1 q.2) (x, ε) :=
      (hyS_cd'.contDiffAt (hW'_open.mem_nhds hp)).differentiableAt (by positivity)
    have hinj : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin Nx) ↦ (x', ε)) inX x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const ε x)
    exact ((hd.hasFDerivAt.comp x hinj).fderiv).symm
  let Ffast : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ →
      EuclideanSpace ℝ (Fin Ny) :=
    fun q ↦ sys.f q.1 (q.2.1 + yStar q.1 q.2.2) q.2.2 -
      q.2.2 • dyStarX (q.1, q.2.2) (gTilde q.1 q.2.1 q.2.2)
  have hFfast_cd : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) Ffast Udom := by
    have hproj_xe : ContDiff ℝ ⊤
        (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦ (q.1, q.2.2)) :=
      contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
    have hdy_q : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
          dyStarX (q.1, q.2.2)) Udom :=
      hdyS_cd.comp (hproj_xe.of_le le_top).contDiffOn (fun _ hq ↦ ⟨hq.1, hq.2.2⟩)
    have happ : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
          dyStarX (q.1, q.2.2) (gTilde q.1 q.2.1 q.2.2)) Udom :=
      hdy_q.clm_apply (hgT_cd.of_le (by norm_cast; omega))
    have heps : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦ q.2.2) Udom :=
      ((contDiff_snd.comp contDiff_snd).of_le le_top).contDiffOn
    exact (hf_shift_cd.of_le (by norm_cast; omega)).sub (heps.smul happ)
  have hFfast_zero : ∀ x ∈ Vx', ∀ ε ∈ Metric.ball (0 : ℝ) ε₁, Ffast (x, 0, ε) = 0 := by
    intro x hx ε hε
    dsimp [Ffast, gTilde]
    rw [zero_add, hdyStarX_eq x hx ε hε,
      (hyS_inv ε (hball_e hε)).2 x hx.1, sub_self]
  have hcoord : ∀ i : Fin Ny,
      ∃ Gi : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ →
          (EuclideanSpace ℝ (Fin Ny) →L[ℝ] ℝ),
        ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞) Gi Udom ∧
        (∀ x ∈ Vx', ∀ yT ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin Ny)) Δ,
          ∀ ε ∈ Metric.ball (0 : ℝ) ε₁, (Ffast (x, yT, ε)).ofLp i = Gi (x, yT, ε) yT) ∧
        (∀ x ∈ Vx', Gi (x, 0, 0) = fderiv ℝ (fun y' ↦ (Ffast (x, y', 0)).ofLp i) 0) := by
    intro i
    let proj_i : EuclideanSpace ℝ (Fin Ny) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hφi : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) (fun q ↦ proj_i (Ffast q)) Udom :=
      proj_i.contDiff.contDiffOn.comp hFfast_cd (mapsTo_univ _ _)
    obtain ⟨Gi, hGi_cd, hGi_sub, hGi_0⟩ := scalar_hadamard_fast hVx'_open hΔ_pos hε₁_pos hφi
    refine ⟨Gi, hGi_cd, fun x hx yT hyT ε hε ↦ ?_, fun x hx ↦ hGi_0 x hx⟩
    have h0 : proj_i (Ffast (x, 0, ε)) = 0 := by rw [hFfast_zero x hx ε hε, map_zero]
    have hs := hGi_sub x hx yT hyT ε hε
    rw [h0, sub_zero] at hs
    exact hs
  choose Gcoord hG_cd hG_eq hG_zero using hcoord
  let Amat : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ny) → ℝ →
      Matrix (Fin Ny) (Fin Ny) ℝ :=
    fun x yT ε ↦ Matrix.of fun i j ↦ Gcoord i (x, yT, ε) (EuclideanSpace.single j 1)
  let fnf : FenichelNormalFormData Nx Ny := ⟨Amat, gTilde⟩
  refine ⟨Vx', Δ, ε₁, yStar, fnf, hVx'_open, hKs_subV', hVx'_subV₀.trans hVx₀_subU,
    hΔ_pos, hε₁_pos, hball_e.trans hε₀_subI, hyS_cd', ?_, hgT_cd, ?_, ?_⟩
  · intro i j
    let ev_j := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))
    exact ev_j.contDiff.contDiffOn.comp (hG_cd i) (mapsTo_univ _ _)
  · intro x hx
    have hA0_eq : fnf.A x 0 0 = sys.fastJacobianMatrix x (y0 x) := by
      ext i j
      change Gcoord i (x, 0, 0) (EuclideanSpace.single j 1) =
        (sys.fastJacobian x (y0 x) (EuclideanSpace.single j 1)).ofLp i
      rw [hG_zero i x hx]
      have hfun : (fun y' : EuclideanSpace ℝ (Fin Ny) ↦ (Ffast (x, y', 0)).ofLp i) =
          fun y' ↦ (EuclideanSpace.proj i) (sys.f x (y' + y0 x) 0) := by
        ext y'; simp [Ffast, hyS_zero x hx.1]
      rw [hfun]
      have hpt : (x, y0 x, (0 : ℝ)) ∈ Ux ×ˢ Uy ×ˢ I :=
        ⟨hVx₀_subU hx.1, hy0_mem x (hVx₀_subU hx.1), hε₀_subI (Metric.mem_ball_self hε₀_pos)⟩
      have hP_open : IsOpen (Ux ×ˢ Uy ×ˢ I) := hUx.prod (hUy.prod hI)
      have hdf_at : DifferentiableAt ℝ
          (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
            sys.f q.1 q.2.1 q.2.2) (x, y0 x, (0 : ℝ)) :=
        (hf_cd.contDiffAt (hP_open.mem_nhds hpt)).differentiableAt (by positivity)
      have hinj : DifferentiableAt ℝ (fun y' : EuclideanSpace ℝ (Fin Ny) ↦ (x, y', (0 : ℝ)))
          (y0 x) :=
        ((contDiff_const.prodMk (contDiff_id.prodMk contDiff_const) :
          ContDiff ℝ ⊤ _).differentiable (by simp)) (y0 x)
      have hdf_y : DifferentiableAt ℝ (fun y' ↦ sys.f x y' 0) (y0 x) := by
        simpa [Function.comp_def] using hdf_at.comp (y0 x) hinj
      have hdf_y0 : HasFDerivAt (fun y' ↦ sys.f x y' 0) (sys.fastJacobian x (y0 x))
          ((0 : EuclideanSpace ℝ (Fin Ny)) + y0 x) := by
        rw [zero_add]
        exact hdf_y.hasFDerivAt
      have htr : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin Ny) ↦ y' + y0 x)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin Ny))) 0 :=
        (hasFDerivAt_id 0).add_const (y0 x)
      have hcomp := (EuclideanSpace.proj i).hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin Ny))
        (hdf_y0.comp (0 : EuclideanSpace ℝ (Fin Ny)) htr)
      change (fderiv ℝ (⇑(EuclideanSpace.proj i) ∘ (fun y' ↦ sys.f x y' 0) ∘
        fun y' ↦ y' + y0 x) 0) (EuclideanSpace.single j 1) = _
      rw [hcomp.fderiv]
      rfl
    rw [hA0_eq]
    exact hhurw x (hVx₀_subU hx.1) (y0 x) (hy0_mem x (hVx₀_subU hx.1))
      (hy0_crit x (hVx₀_subU hx.1))
  · intro ε hε x y T hmem
    have hAmul : ∀ x₀ ∈ Vx', ∀ yT ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin Ny)) Δ,
        WithLp.toLp 2 (fnf.A x₀ yT ε *ᵥ yT.ofLp) = Ffast (x₀, yT, ε) := by
      intro x₀ hx₀ yT hyT
      ext i
      change (∑ j : Fin Ny, Gcoord i (x₀, yT, ε) (EuclideanSpace.single j 1) * yT.ofLp j) =
        (Ffast (x₀, yT, ε)).ofLp i
      rw [hG_eq i x₀ hx₀ yT hyT ε hε]
      have hy_sum : yT = ∑ j : Fin Ny, yT.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
        ext k; simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
      rw [congrArg (Gcoord i (x₀, yT, ε)) hy_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    constructor
    · intro hsys t ht
      obtain ⟨hx_t, hy_t⟩ := hmem t ht
      obtain ⟨hx_d, hy_d⟩ := hsys t ht
      have hshift_eq : y t = (y t - yStar (x t) ε) + yStar (x t) ε := (sub_add_cancel _ _).symm
      refine ⟨?_, ?_⟩
      · simpa [fnf, gTilde, ← hshift_eq] using hx_d
      · have hp : (x t, ε) ∈ W' := ⟨hx_t, hε⟩
        have hd_yx : DifferentiableAt ℝ (fun x' ↦ yStar x' ε) (x t) := by
          have hd2 : DifferentiableAt ℝ
              (fun q : EuclideanSpace ℝ (Fin Nx) × ℝ ↦ yStar q.1 q.2) (x t, ε) :=
            (hyS_cd'.contDiffAt (hW'_open.mem_nhds hp)).differentiableAt (by positivity)
          have hinj : DifferentiableAt ℝ
              (fun x' : EuclideanSpace ℝ (Fin Nx) ↦ (x', ε)) (x t) :=
            ((contDiff_id.prodMk contDiff_const : ContDiff ℝ ⊤ _).differentiable (by simp)) (x t)
          exact hd2.comp (x t) hinj
        have hyS_d : HasDerivAt (fun s ↦ yStar (x s) ε)
            (ε • dyStarX (x t, ε) (sys.g (x t) (y t) ε)) t := by
          have hc := hd_yx.hasFDerivAt.comp_hasDerivAt t hx_d
          rw [map_smul, ← hdyStarX_eq (x t) hx_t ε hε] at hc
          exact hc
        rw [hAmul (x t) hx_t (y t - yStar (x t) ε) hy_t]
        refine ((hy_d.sub hyS_d).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
        simp [Ffast, gTilde, ← hshift_eq]
    · intro hfnf t ht
      obtain ⟨hx_t, hy_t⟩ := hmem t ht
      obtain ⟨hx_d, hyT_d⟩ := hfnf t ht
      have hshift_eq : (y t - yStar (x t) ε) + yStar (x t) ε = y t := sub_add_cancel _ _
      refine ⟨?_, ?_⟩
      · simpa [fnf, gTilde, hshift_eq] using hx_d
      · rw [hAmul (x t) hx_t (y t - yStar (x t) ε) hy_t] at hyT_d
        have hp : (x t, ε) ∈ W' := ⟨hx_t, hε⟩
        have hd_yx : DifferentiableAt ℝ (fun x' ↦ yStar x' ε) (x t) := by
          have hd2 : DifferentiableAt ℝ
              (fun q : EuclideanSpace ℝ (Fin Nx) × ℝ ↦ yStar q.1 q.2) (x t, ε) :=
            (hyS_cd'.contDiffAt (hW'_open.mem_nhds hp)).differentiableAt (by positivity)
          have hinj : DifferentiableAt ℝ
              (fun x' : EuclideanSpace ℝ (Fin Nx) ↦ (x', ε)) (x t) :=
            ((contDiff_id.prodMk contDiff_const : ContDiff ℝ ⊤ _).differentiable (by simp)) (x t)
          exact hd2.comp (x t) hinj
        have hyS_d : HasDerivAt (fun s ↦ yStar (x s) ε)
            (ε • dyStarX (x t, ε) (gTilde (x t) (y t - yStar (x t) ε) ε)) t := by
          have hc := hd_yx.hasFDerivAt.comp_hasDerivAt t hx_d
          rw [map_smul, ← hdyStarX_eq (x t) hx_t ε hε] at hc
          exact hc
        refine ((hyT_d.add hyS_d).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ (sub_add_cancel (y s) (yStar (x s) ε)).symm)).congr_deriv ?_
        simp [Ffast, gTilde, hshift_eq]

end SlowManifoldAndFenichel

/-! ### 3. Hadamard–Taylor Decomposition and Non-Vacuity Witness -/

section TaylorAndWitness

/-- **Hadamard–Taylor Decomposition of Fenichel's Fast Matrix**: for any $C^{r+1}$ matrix family
$A(\tilde{x}, \tilde{y}, \epsilon)$ on $V_x \times B(0, \Delta) \times B(0, \epsilon_0)$, there
exist a $C^r$ continuous bilinear remainder $B(\tilde{x}, \tilde{y}, \epsilon)$ and a $C^r$ matrix
remainder $C(\tilde{x}, \tilde{y}, \epsilon)$ such that
$A(\tilde{x}, \tilde{y}, \epsilon)\tilde{y} = A(\tilde{x}, 0, 0)\tilde{y} +
B(\tilde{x}, \tilde{y}, \epsilon)(\tilde{y}, \tilde{y}) + \epsilon C(\tilde{x}, \tilde{y},
\epsilon)\tilde{y}$. -/
theorem taylorExpansion_fenichel_matrix {Nx Ny r : ℕ}
    {Vx : Set (EuclideanSpace ℝ (Fin Nx))} (hVx : IsOpen Vx)
    {Δ ε₀ : ℝ} (hΔ : 0 < Δ) (hε₀ : 0 < ε₀)
    {A : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ny) → ℝ → Matrix (Fin Ny) (Fin Ny) ℝ}
    (hA : ∀ i j : Fin Ny, ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦ A q.1 q.2.1 q.2.2 i j)
      (Vx ×ˢ Metric.ball 0 Δ ×ˢ Metric.ball 0 ε₀)) :
    ∃ (B : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ny) → ℝ →
        (EuclideanSpace ℝ (Fin Ny) →L[ℝ] EuclideanSpace ℝ (Fin Ny) →L[ℝ]
          EuclideanSpace ℝ (Fin Ny)))
      (C : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ny) → ℝ →
        Matrix (Fin Ny) (Fin Ny) ℝ),
      ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦ B q.1 q.2.1 q.2.2)
        (Vx ×ˢ Metric.ball 0 Δ ×ˢ Metric.ball 0 ε₀) ∧
      (∀ i j : Fin Ny, ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
          C q.1 q.2.1 q.2.2 i j)
        (Vx ×ˢ Metric.ball 0 Δ ×ˢ Metric.ball 0 ε₀)) ∧
      ∀ x ∈ Vx, ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin Ny)) Δ,
        ∀ ε ∈ Metric.ball (0 : ℝ) ε₀,
        WithLp.toLp 2 (A x y ε *ᵥ y.ofLp) =
          WithLp.toLp 2 (A x 0 0 *ᵥ y.ofLp) + B x y ε y y +
            ε • WithLp.toLp 2 (C x y ε *ᵥ y.ofLp) := by
  let Udom := Vx ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin Ny)) Δ ×ˢ Metric.ball (0 : ℝ) ε₀
  have hY : ∀ p : Fin Ny × Fin Ny,
      ∃ G : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ →
          (EuclideanSpace ℝ (Fin Ny) →L[ℝ] ℝ),
        ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞) G Udom ∧
        ∀ x ∈ Vx, ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin Ny)) Δ,
          ∀ ε ∈ Metric.ball (0 : ℝ) ε₀,
          A x y ε p.1 p.2 - A x 0 ε p.1 p.2 = G (x, y, ε) y := by
    intro ⟨i, j⟩
    obtain ⟨G, hG_cd, hG_eq, -⟩ := scalar_hadamard_fast hVx hΔ hε₀ (hA i j)
    exact ⟨G, hG_cd, hG_eq⟩
  choose GY hGY_cd hGY_eq using hY
  have hE : ∀ p : Fin Ny × Fin Ny,
      ∃ H : EuclideanSpace ℝ (Fin Nx) × ℝ → ℝ,
        ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞) H (Vx ×ˢ Metric.ball (0 : ℝ) ε₀) ∧
        ∀ x ∈ Vx, ∀ ε ∈ Metric.ball (0 : ℝ) ε₀,
          A x 0 ε p.1 p.2 - A x 0 0 p.1 p.2 = ε * H (x, ε) := by
    intro ⟨i, j⟩
    have hinj : ContDiff ℝ ⊤
        (fun q : EuclideanSpace ℝ (Fin Nx) × ℝ ↦
          (q.1, (0 : EuclideanSpace ℝ (Fin Ny)), q.2)) :=
      contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
    have hA0 : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin Nx) × ℝ ↦ A q.1 0 q.2 i j)
        (Vx ×ˢ Metric.ball (0 : ℝ) ε₀) :=
      (hA i j).comp (hinj.of_le le_top).contDiffOn
        (fun _ hq ↦ ⟨hq.1, Metric.mem_ball_self hΔ, hq.2⟩)
    exact scalar_hadamard_eps hVx hA0
  choose HE hHE_cd hHE_eq using hE
  let vec_ij (i j : Fin Ny) : EuclideanSpace ℝ (Fin Ny) →L[ℝ] EuclideanSpace ℝ (Fin Ny) :=
    (EuclideanSpace.proj j).smulRight (EuclideanSpace.single i (1 : ℝ))
  let atomBLM (i j : Fin Ny) : (EuclideanSpace ℝ (Fin Ny) →L[ℝ] ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin Ny) →L[ℝ] EuclideanSpace ℝ (Fin Ny) →L[ℝ]
        EuclideanSpace ℝ (Fin Ny)) :=
    { toFun := fun G ↦ G.smulRight (vec_ij i j)
      map_add' := fun _ _ ↦ by ext u v k; simp [add_smul]
      map_smul' := fun _ _ ↦ by ext u v k; simp [mul_smul] }
  let atomB (i j : Fin Ny) := (atomBLM i j).toContinuousLinearMap
  let B : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ny) → ℝ →
      (EuclideanSpace ℝ (Fin Ny) →L[ℝ] EuclideanSpace ℝ (Fin Ny) →L[ℝ]
        EuclideanSpace ℝ (Fin Ny)) :=
    fun x y ε ↦ ∑ i : Fin Ny, ∑ j : Fin Ny, atomB i j (GY (i, j) (x, y, ε))
  let C : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ny) → ℝ →
      Matrix (Fin Ny) (Fin Ny) ℝ :=
    fun x _ ε ↦ Matrix.of fun i j ↦ HE (i, j) (x, ε)
  refine ⟨B, C, ?_, ?_, ?_⟩
  · refine ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ ?_
    exact (atomB i j).contDiff.contDiffOn.comp (hGY_cd (i, j)) (mapsTo_univ _ _)
  · intro i j
    have hproj_xe : ContDiff ℝ ⊤
        (fun q : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦ (q.1, q.2.2)) :=
      contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
    exact (hHE_cd (i, j)).comp (hproj_xe.of_le le_top).contDiffOn (fun _ hq ↦ ⟨hq.1, hq.2.2⟩)
  · intro x hx y hy ε hε
    ext i
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, mulVec, dotProduct,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, B, C, of_apply, sum_apply]
    have hB_i : ((∑ i' : Fin Ny, ∑ j : Fin Ny, atomB i' j (GY (i', j) (x, y, ε)) y y)).ofLp i =
        ∑ j : Fin Ny, (GY (i, j) (x, y, ε) y) * y.ofLp j := by
      have hlin : ∀ v : EuclideanSpace ℝ (Fin Ny), v.ofLp i = EuclideanSpace.proj i v :=
        fun _ ↦ rfl
      rw [hlin, map_sum, Finset.sum_eq_single i]
      · rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [atomB, atomBLM, vec_ij, EuclideanSpace.proj, mul_comm]
      · intro i' _ hi'
        rw [map_sum]
        exact Finset.sum_eq_zero fun j _ ↦ by
          simp [atomB, atomBLM, vec_ij, EuclideanSpace.proj, hi'.symm]
      · exact fun h ↦ absurd (Finset.mem_univ i) h
    change (∑ j : Fin Ny, A x y ε i j * y.ofLp j) =
      (∑ j : Fin Ny, A x 0 0 i j * y.ofLp j) +
        ((∑ i' : Fin Ny, ∑ j : Fin Ny, atomB i' j (GY (i', j) (x, y, ε)) y y)).ofLp i +
        ε * (∑ j : Fin Ny, HE (i, j) (x, ε) * y.ofLp j)
    rw [hB_i, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : GY (i, j) (x, y, ε) y = A x y ε i j - A x 0 ε i j :=
      (hGY_eq (i, j) x hx y hy ε hε).symm
    have h2 : ε * HE (i, j) (x, ε) = A x 0 ε i j - A x 0 0 i j :=
      (hHE_eq (i, j) x hx ε hε).symm
    have h2' : ε * (HE (i, j) (x, ε) * y.ofLp j) = (ε * HE (i, j) (x, ε)) * y.ofLp j := by ring
    rw [h1, h2', h2]
    ring

/-- Non-vacuity witness for `FastSlowSystem.IsNormallyStableOn`: the planar system
$\epsilon \frac{dy}{d\tau} = x - y$, $\frac{dx}{d\tau} = -x$ is globally normally stable on
$\mathbb{R}^1 \times \mathbb{R}^1 \times \mathbb{R}$. -/
theorem exists_normallyStableFastSlow_witness :
    ∃ sys : FastSlowSystem 1 1,
      sys.IsNormallyStableOn Set.univ Set.univ Set.univ 1 := by
  let sys : FastSlowSystem 1 1 :=
    { f := fun x y _ ↦ x - y
      g := fun x _ _ ↦ -x }
  refine ⟨sys, le_rfl, isOpen_univ, isOpen_univ, isOpen_univ, trivial, ?_, ?_, ?_⟩
  · exact contDiff_fst.sub (contDiff_fst.comp contDiff_snd) |>.of_le le_top |>.contDiffOn
  · exact contDiff_fst.neg.of_le le_top |>.contDiffOn
  · intro x _ y _ _
    have hJ : sys.fastJacobianMatrix x y = (-1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j
      fin_cases i; fin_cases j
      rw [FastSlowSystem.fastJacobianMatrix_apply]
      have hd : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 1) ↦ x - y')
          (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) y :=
        (hasFDerivAt_id y).const_sub x
      change (fderiv ℝ (fun y' ↦ x - y') y (EuclideanSpace.single 0 1)).ofLp 0 = -1
      rw [hd.fderiv]
      simp
    rw [hJ]
    exact Matrix.isHurwitzStable_neg_one

/-- Concrete witness exercising `OriginalSingularSystem.ExhibitsFastSlowSplit` for a 2D
singularly perturbed system splitting into 1D slow and 1D fast coordinates. -/
theorem exists_exhibitsFastSlowSplit_witness :
    ∃ (orig : OriginalSingularSystem 2) (sys : FastSlowSystem 1 1)
      (tr : FastSlowSplitTransform 2 1 1 Set.univ (Set.univ ×ˢ Set.univ) Set.univ (1 + 1)),
      orig.ExhibitsFastSlowSplit 1 1 Set.univ Set.univ Set.univ Set.univ Set.univ 1 sys tr := by
  let e1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let e2_0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e2_1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let orig : OriginalSingularSystem 2 :=
    { U := fun z ε ↦ (ε * (-(z.ofLp 0))) • e2_0 + (z.ofLp 0 - z.ofLp 1) • e2_1 }
  let sys : FastSlowSystem 1 1 :=
    { f := fun x y _ ↦ x - y
      g := fun x _ _ ↦ -x }
  have hns : sys.IsNormallyStableOn Set.univ Set.univ Set.univ 1 := by
    refine ⟨le_rfl, isOpen_univ, isOpen_univ, isOpen_univ, trivial, ?_, ?_, ?_⟩
    · exact contDiff_fst.sub (contDiff_fst.comp contDiff_snd) |>.of_le le_top |>.contDiffOn
    · exact contDiff_fst.neg.of_le le_top |>.contDiffOn
    · intro x _ y _ _
      have hJ : sys.fastJacobianMatrix x y = (-1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext i j
        fin_cases i; fin_cases j
        rw [FastSlowSystem.fastJacobianMatrix_apply]
        have hd : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 1) ↦ x - y')
            (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) y :=
          (hasFDerivAt_id y).const_sub x
        change (fderiv ℝ (fun y' ↦ x - y') y (EuclideanSpace.single 0 1)).ofLp 0 = -1
        rw [hd.fderiv]
        simp
      rw [hJ]
      exact Matrix.isHurwitzStable_neg_one
  let tr : FastSlowSplitTransform 2 1 1 Set.univ (Set.univ ×ˢ Set.univ) Set.univ (1 + 1) :=
    { dim_eq := rfl
      toSplit := fun z _ ↦ ((z.ofLp 0) • e1, (z.ofLp 1) • e1)
      fromSplit := fun p _ ↦ (p.1.ofLp 0) • e2_0 + (p.2.ofLp 0) • e2_1
      toSplit_mem := fun _ _ _ _ ↦ ⟨trivial, trivial⟩
      fromSplit_mem := fun _ _ _ _ ↦ trivial
      left_inv := fun z _ _ _ ↦ by ext i; fin_cases i <;> simp [e1, e2_0, e2_1]
      right_inv := fun p _ _ _ ↦
        Prod.ext (by ext i; fin_cases i; simp [e1, e2_0, e2_1])
          (by ext i; fin_cases i; simp [e1, e2_0, e2_1])
      contDiffOn_toSplit :=
        (((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp
          contDiff_fst).smul contDiff_const).prodMk
          (((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp
            contDiff_fst).smul contDiff_const) |>.of_le le_top |>.contDiffOn
      contDiffOn_fromSplit :=
        (((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.comp
          (contDiff_fst.comp contDiff_fst)).smul contDiff_const).add
          (((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.comp
            (contDiff_snd.comp contDiff_fst)).smul contDiff_const) |>.of_le le_top |>.contDiffOn }
  refine ⟨orig, sys, tr, isOpen_univ, Subset.rfl, hns.isFastSlowOn, fun ε _ z T _ ↦ ?_⟩
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.proj (0 : Fin 2)).smulRight e1
  let L₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).smulRight e1
  let M : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ((EuclideanSpace.proj (0 : Fin 1)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))).smulRight
      e2_0 +
    ((EuclideanSpace.proj (0 : Fin 1)).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))).smulRight
      e2_1
  constructor
  · intro horig t ht
    have hz := horig t ht
    refine ⟨?_, ?_⟩
    · refine (L₁.hasFDerivAt.comp_hasDerivAt t hz).congr_deriv ?_
      ext i; fin_cases i; simp [L₁, e1, e2_0, e2_1, orig, sys, tr]
    · refine (L₂.hasFDerivAt.comp_hasDerivAt t hz).congr_deriv ?_
      ext i; fin_cases i; simp [L₂, e1, e2_0, e2_1, orig, sys, tr]
  · intro hsys t ht
    obtain ⟨hx, hy⟩ := hsys t ht
    have hm := (M.hasFDerivAt.comp t (hx.hasFDerivAt.prodMk hy.hasFDerivAt)).hasDerivAt
    have hfun : ∀ s, M ((tr.toSplit (z s) ε).1, (tr.toSplit (z s) ε).2) = z s := by
      intro s; ext i; fin_cases i <;> simp [M, tr, e1, e2_0, e2_1]
    refine (hm.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (hfun s).symm)).congr_deriv ?_
    ext i
    fin_cases i <;> simp [M, tr, e1, e2_0, e2_1, orig, sys]

end TaylorAndWitness

end Papers.arxiv_2402_15839
