module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Herty, Kai Hinzmann, Siegfried
   Müller, and Ferdinand Thein, "Numerical Boundary Control of Multi-Dimensional Hyperbolic
   Equations", arXiv:2410.21890 (v1), https://arxiv.org/abs/2410.21890. Original paper copyright
   (c) 2024 Michael Herty, Kai Hinzmann, Siegfried Müller, and Ferdinand Thein, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.GaussGreen
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Continuous Multi-Dimensional Hyperbolic IBVP, $L^2$ Stability, and Lyapunov Functional

This module formalizes the continuous linear diagonal hyperbolic initial-boundary value problem,
exponential stability in $L^2(\Omega)$, and the exponentially weighted $L^2$ Lyapunov functional
from `arXiv:2410.21890v1` (Section 2):

1. **General Hyperbolic Initial-Boundary Value Problem**: diagonal advection matrix families
   $\mathbf{A}^{(k)}(\mathbf{x})$ and characteristic velocity vectors $\mathbf{a}_i(\mathbf{x})$,
   inflow and outflow boundary partitions $\Gamma_i^-, \Gamma_i^+$ on De Giorgi's reduced
   boundary $\partial^*\Omega \subseteq \partial\Omega$, classical $C^1$ IBVP solutions, and
   compatibility with spatial Sobolev spaces $H^s(\Omega) = W^{s,2}(\Omega)$.
2. **Exponential Stability in $L^2(\Omega)$**: spatial $L^2(\Omega; \mathbb{R}^m)$ norm and squared
   norm, exponential stability on $[0, T)$, and equivalence between norm and squared-norm decay.
3. **Exponentially Weighted Lyapunov Functional and Weight Matrix Condition**: the diagonal
   exponential weight matrix $\mathcal{E}(\mu(\mathbf{x})) =
   \mathrm{diag}(\exp(\mu_i(\mathbf{x})))$, the spatial derivative matrix
   $\mathcal{M}^{(k)}(\mathbf{x})$, the weighted $L^2$ Lyapunov functional $L(t)$, and the
   equivalence between the matrix and rowwise forms of the spatial Lyapunov weight condition.

## Main declarations

* `Papers.arxiv_2410_21890.advectionDiagMatrix`, `Papers.arxiv_2410_21890.diagVelocity`:
  conversion between componentwise characteristic velocity fields and diagonal advection matrices.
* `Papers.arxiv_2410_21890.inflowBoundaryOn`, `Papers.arxiv_2410_21890.outflowBoundaryOn`,
  `Papers.arxiv_2410_21890.inflowBoundary`, `Papers.arxiv_2410_21890.outflowBoundary`:
  inflow ($\Gamma_i^-$) and outflow ($\Gamma_i^+$) boundary sets and their measurable partition
  properties.
* `Papers.arxiv_2410_21890.IsHyperbolicIBVPSolution`: solution predicate for the linear diagonal
  hyperbolic initial-boundary value problem on $[0, T) \times \Omega$.
* `Papers.arxiv_2410_21890.l2NormSq`, `Papers.arxiv_2410_21890.l2Norm`,
  `Papers.arxiv_2410_21890.IsL2ExpStable`, `Papers.arxiv_2410_21890.isL2ExpStable_iff_sq`:
  spatial $L^2(\Omega; \mathbb{R}^m)$ norm and exponential stability on $[0, T)$.
* `Papers.arxiv_2410_21890.lyapunovWeight`, `Papers.arxiv_2410_21890.weightDerivMatrix`,
  `Papers.arxiv_2410_21890.lyapunovFunctional`,
  `Papers.arxiv_2410_21890.lyapunovFunctional_eq_quadratic`,
  `Papers.arxiv_2410_21890.matrix_lyapunov_condition_iff`: exponential Lyapunov weight matrix
  $\mathcal{E}(\mu(\mathbf{x}))$, derivative matrix $\mathcal{M}^{(k)}(\mathbf{x})$, functional
  $L(t)$, and matrix-to-rowwise condition equivalence.

## Source correspondence

* `AIMS_HHMT-arxiv-v1.tex` (`arXiv:2410.21890v1`):
  * Section 2, General IBVP (`\label{prob:IBVP}`, lines 265–300; component
    index $i \in \{1, \dots, m\}$ as clarified on line 291):
    `advectionDiagMatrix`, `diagVelocity`, `inflowBoundaryOn`, `outflowBoundaryOn`,
    `inflowBoundary`, `outflowBoundary`, `IsHyperbolicIBVPSolution`,
    `IsHyperbolicIBVPSolution.exists_wkp_slice`.
  * Definition 2.2 (`\label{def:exp-stab}`, lines 319–327):
    `l2NormSq`, `l2Norm`, `IsL2ExpStable`, `isL2ExpStable_iff_sq`.
  * Theorem 2.3 setup (`\label{eq:Lyapunov}`, lines 341–365):
    `lyapunovWeight`, `weightDerivMatrix`, `lyapunovFunctional`, `lyapunovFunctional_eq_quadratic`,
    `matrix_lyapunov_condition_iff`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2410_21890

open Filter InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Matrix NNReal Topology

/-! ### 1. Diagonal Advection Matrices, Inflow/Outflow Boundaries, and General IBVP -/

section ProblemSetup

variable {d m : ℕ}

/-- Diagonal $m \times m$ advection matrix $\mathbf{A}^{(k)}(\mathbf{x}) =
\mathrm{diag}(a_0^{(k)}(\mathbf{x}), \dots, a_{m-1}^{(k)}(\mathbf{x}))$ in spatial coordinate
direction $k$ assembled from componentwise characteristic velocity vectors
$\mathbf{a}_i : \mathbb{R}^d \to \mathbb{R}^d$. -/
def advectionDiagMatrix
    (a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun i ↦ a i x k

/-- Definitional unfolding of `advectionDiagMatrix`. -/
theorem advectionDiagMatrix_def
    (a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    advectionDiagMatrix a k x = Matrix.diagonal fun i ↦ a i x k := rfl

@[simp, grind =]
theorem advectionDiagMatrix_apply_same
    (a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    advectionDiagMatrix a k x i i = a i x k := by
  simp [advectionDiagMatrix]

/-- Every matrix `advectionDiagMatrix a k x` is diagonal. -/
theorem isDiag_advectionDiagMatrix
    (a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    (advectionDiagMatrix a k x).IsDiag :=
  Matrix.isDiag_diagonal _

/-- Characteristic velocity vector $\mathbf{a}_i(\mathbf{x}) =
(A^{(0)}_{ii}(\mathbf{x}), \dots, A^{(d-1)}_{ii}(\mathbf{x})) \in \mathbb{R}^d$ extracted from the
diagonal entries of a family of $m \times m$ advection matrices. -/
def diagVelocity
    (A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k ↦ A k x i i

/-- Definitional unfolding of `diagVelocity`. -/
theorem diagVelocity_def
    (A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin d)) :
    diagVelocity A i x = WithLp.toLp 2 fun k ↦ A k x i i := rfl

@[simp, grind =]
theorem diagVelocity_apply
    (A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    diagVelocity A i x k = A k x i i := rfl

@[simp]
theorem diagVelocity_advectionDiagMatrix
    (a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    diagVelocity (advectionDiagMatrix a) = a := by
  ext i x k
  simp

/-- Reconstructing `advectionDiagMatrix` from `diagVelocity A` recovers `A` whenever every
`A k x` is diagonal. -/
theorem advectionDiagMatrix_diagVelocity_of_isDiag
    {A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ k x, (A k x).IsDiag) :
    advectionDiagMatrix (diagVelocity A) = A := by
  ext k x i j
  by_cases hij : i = j
  · subst hij; simp
  · rw [advectionDiagMatrix_def, Matrix.diagonal_apply_ne _ hij, (hA k x) hij]

/-- Inflow part $\{x \in \Gamma : \langle \mathbf{a}_i(x), \mathbf{n}(x) \rangle < 0\}$ of a
boundary set $\Gamma \subseteq \mathbb{R}^d$ with respect to an outward normal field $\mathbf{n}$
for component $i$. -/
def inflowBoundaryOn
    (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (i : Fin m) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ Γ | ⟪a i x, n x⟫_ℝ < 0}

/-- Definitional unfolding of `inflowBoundaryOn`. -/
theorem inflowBoundaryOn_def
    (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    inflowBoundaryOn Γ a n i = {x ∈ Γ | ⟪a i x, n x⟫_ℝ < 0} := rfl

@[simp, grind =]
theorem mem_inflowBoundaryOn
    {Γ : Set (EuclideanSpace ℝ (Fin d))}
    {a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {i : Fin m} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ inflowBoundaryOn Γ a n i ↔ x ∈ Γ ∧ ⟪a i x, n x⟫_ℝ < 0 := Iff.rfl

/-- Outflow (uncontrollable) part
$\{x \in \Gamma : 0 \le \langle \mathbf{a}_i(x), \mathbf{n}(x) \rangle\}$ of a boundary set
$\Gamma \subseteq \mathbb{R}^d$ with respect to an outward normal field $\mathbf{n}$ for component
$i$. -/
def outflowBoundaryOn
    (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (i : Fin m) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ Γ | 0 ≤ ⟪a i x, n x⟫_ℝ}

/-- Definitional unfolding of `outflowBoundaryOn`. -/
theorem outflowBoundaryOn_def
    (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    outflowBoundaryOn Γ a n i = {x ∈ Γ | 0 ≤ ⟪a i x, n x⟫_ℝ} := rfl

@[simp, grind =]
theorem mem_outflowBoundaryOn
    {Γ : Set (EuclideanSpace ℝ (Fin d))}
    {a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {i : Fin m} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ outflowBoundaryOn Γ a n i ↔ x ∈ Γ ∧ 0 ≤ ⟪a i x, n x⟫_ℝ := Iff.rfl

/-- The inflow and outflow parts of any boundary set $\Gamma$ are disjoint. -/
theorem disjoint_inflowBoundaryOn_outflowBoundaryOn
    (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    Disjoint (inflowBoundaryOn Γ a n i) (outflowBoundaryOn Γ a n i) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ not_le_of_gt hx₁.2 hx₂.2

/-- The inflow and outflow parts partition the boundary set $\Gamma$. -/
@[simp]
theorem inflowBoundaryOn_union_outflowBoundaryOn
    (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    inflowBoundaryOn Γ a n i ∪ outflowBoundaryOn Γ a n i = Γ := by
  ext x
  simp only [mem_union, mem_inflowBoundaryOn, mem_outflowBoundaryOn]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦
    (lt_or_ge ⟪a i x, n x⟫_ℝ 0).elim (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr ⟨hx, h⟩)⟩

/-- Canonical inflow boundary $\Gamma_i^- = \{x \in \partial^*\Omega : \langle \mathbf{a}_i(x),
\boldsymbol{\nu}_\Omega(x) \rangle < 0\}$ of a domain $\Omega \subseteq \mathbb{R}^d$, defined on
De Giorgi's reduced boundary $\partial^*\Omega$ with measure-theoretic outer unit normal
$\boldsymbol{\nu}_\Omega$. -/
def inflowBoundary
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (i : Fin m) : Set (EuclideanSpace ℝ (Fin d)) :=
  inflowBoundaryOn (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω) a
    (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω) i

/-- Definitional unfolding of `inflowBoundary`. -/
theorem inflowBoundary_def
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    inflowBoundary Ω a i =
      inflowBoundaryOn (TauCeti.reducedBoundary volume (⊤ : Opens _) Ω) a
        (TauCeti.outerNormal volume (⊤ : Opens _) Ω) i := rfl

@[simp, grind =]
theorem mem_inflowBoundary
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {i : Fin m} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ inflowBoundary Ω a i ↔
      x ∈ TauCeti.reducedBoundary volume (⊤ : Opens _) Ω ∧
        ⟪a i x, TauCeti.outerNormal volume (⊤ : Opens _) Ω x⟫_ℝ < 0 := Iff.rfl

/-- Canonical outflow boundary $\Gamma_i^+ = \{x \in \partial^*\Omega : 0 \le \langle
\mathbf{a}_i(x), \boldsymbol{\nu}_\Omega(x) \rangle\}$ of a domain $\Omega \subseteq \mathbb{R}^d$
on De Giorgi's reduced boundary $\partial^*\Omega$. -/
def outflowBoundary
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (i : Fin m) : Set (EuclideanSpace ℝ (Fin d)) :=
  outflowBoundaryOn (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω) a
    (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω) i

/-- Definitional unfolding of `outflowBoundary`. -/
theorem outflowBoundary_def
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    outflowBoundary Ω a i =
      outflowBoundaryOn (TauCeti.reducedBoundary volume (⊤ : Opens _) Ω) a
        (TauCeti.outerNormal volume (⊤ : Opens _) Ω) i := rfl

@[simp, grind =]
theorem mem_outflowBoundary
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {i : Fin m} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ outflowBoundary Ω a i ↔
      x ∈ TauCeti.reducedBoundary volume (⊤ : Opens _) Ω ∧
        0 ≤ ⟪a i x, TauCeti.outerNormal volume (⊤ : Opens _) Ω x⟫_ℝ := Iff.rfl

/-- Disjointness of `inflowBoundary Ω a i` and `outflowBoundary Ω a i`. -/
theorem disjoint_inflowBoundary_outflowBoundary
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    Disjoint (inflowBoundary Ω a i) (outflowBoundary Ω a i) :=
  disjoint_inflowBoundaryOn_outflowBoundaryOn _ a _ i

/-- `inflowBoundary Ω a i` and `outflowBoundary Ω a i` partition the reduced boundary of $\Omega$.
-/
@[simp]
theorem inflowBoundary_union_outflowBoundary
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    inflowBoundary Ω a i ∪ outflowBoundary Ω a i =
      TauCeti.reducedBoundary volume (⊤ : Opens _) Ω :=
  inflowBoundaryOn_union_outflowBoundaryOn _ a _ i

/-- Every inflow boundary point lies in the topological frontier $\partial\Omega$. -/
theorem inflowBoundary_subset_frontier
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    inflowBoundary Ω a i ⊆ frontier Ω :=
  fun _ hx ↦ TauCeti.reducedBoundary_subset_frontier hx.1

/-- Every outflow boundary point lies in the topological frontier $\partial\Omega$. -/
theorem outflowBoundary_subset_frontier
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    outflowBoundary Ω a i ⊆ frontier Ω :=
  fun _ hx ↦ TauCeti.reducedBoundary_subset_frontier hx.1

private lemma measurable_indicator_of_isOpen_continuousOn {E F : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F] [Zero F]
    {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContinuousOn f U) :
    Measurable (U.indicator f) := by
  refine measurable_of_restrict_of_restrict_compl hU.measurableSet ?_ ?_
  · have heq : U.domRestrict (U.indicator f) = U.domRestrict f := by
      ext x; exact indicator_of_mem x.2 f
    rw [heq]; exact (continuousOn_iff_continuous_domRestrict.1 hf).measurable
  · have heq : Uᶜ.domRestrict (U.indicator f) = fun _ ↦ (0 : F) := by
      ext x; exact indicator_of_notMem x.2 f
    rw [heq]; exact measurable_const

/-- Borel measurability of `inflowBoundary Ω a i` when `a i` is continuous on an open neighborhood
of `closure Ω`. -/
theorem measurableSet_inflowBoundary
    {Ω U : Set (EuclideanSpace ℝ (Fin d))}
    {a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {i : Fin m} (hU : IsOpen U) (hcl : closure Ω ⊆ U) (ha : ContinuousOn (a i) U) :
    MeasurableSet (inflowBoundary Ω a i) := by
  have heq : inflowBoundary Ω a i =
      TauCeti.reducedBoundary volume (⊤ : Opens _) Ω ∩
        {x | ⟪U.indicator (a i) x, TauCeti.outerNormalBorel volume (⊤ : Opens _) Ω x⟫_ℝ < 0} := by
    ext x
    simp only [mem_inflowBoundary, mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun ⟨hxR, hlt⟩ ↦ ⟨hxR, ?_⟩, fun ⟨hxR, hlt⟩ ↦ ⟨hxR, ?_⟩⟩
    · have hxU := hcl (frontier_subset_closure (TauCeti.reducedBoundary_subset_frontier hxR))
      rwa [indicator_of_mem hxU, TauCeti.outerNormalBorel_of_mem hxR]
    · have hxU := hcl (frontier_subset_closure (TauCeti.reducedBoundary_subset_frontier hxR))
      rwa [indicator_of_mem hxU, TauCeti.outerNormalBorel_of_mem hxR] at hlt
  rw [heq]
  exact TauCeti.measurableSet_reducedBoundary_measurability.inter
    (measurableSet_lt (continuous_inner.measurable.comp
      ((measurable_indicator_of_isOpen_continuousOn hU ha).prodMk
        TauCeti.measurable_outerNormalBorel)) measurable_const)

/-- Borel measurability of `outflowBoundary Ω a i` when `a i` is continuous on an open neighborhood
of `closure Ω`. -/
theorem measurableSet_outflowBoundary
    {Ω U : Set (EuclideanSpace ℝ (Fin d))}
    {a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {i : Fin m} (hU : IsOpen U) (hcl : closure Ω ⊆ U) (ha : ContinuousOn (a i) U) :
    MeasurableSet (outflowBoundary Ω a i) := by
  have heq : outflowBoundary Ω a i =
      TauCeti.reducedBoundary volume (⊤ : Opens _) Ω ∩
        {x | 0 ≤ ⟪U.indicator (a i) x,
          TauCeti.outerNormalBorel volume (⊤ : Opens _) Ω x⟫_ℝ} := by
    ext x
    simp only [mem_outflowBoundary, mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun ⟨hxR, hle⟩ ↦ ⟨hxR, ?_⟩, fun ⟨hxR, hle⟩ ↦ ⟨hxR, ?_⟩⟩
    · have hxU := hcl (frontier_subset_closure (TauCeti.reducedBoundary_subset_frontier hxR))
      rwa [indicator_of_mem hxU, TauCeti.outerNormalBorel_of_mem hxR]
    · have hxU := hcl (frontier_subset_closure (TauCeti.reducedBoundary_subset_frontier hxR))
      rwa [indicator_of_mem hxU, TauCeti.outerNormalBorel_of_mem hxR] at hle
  rw [heq]
  exact TauCeti.measurableSet_reducedBoundary_measurability.inter
    (measurableSet_le measurable_const (continuous_inner.measurable.comp
      ((measurable_indicator_of_isOpen_continuousOn hU ha).prodMk
        TauCeti.measurable_outerNormalBorel)))

/-- Classical solution predicate for the linear diagonal hyperbolic initial-boundary value problem
on $[0, T) \times \Omega$:
1. $\mathbf{w}$ is $C^1$ on an open spacetime neighborhood of $[0, T) \times \overline{\Omega}$;
2. $\partial_t w_i(t, \mathbf{x}) + \sum_{k=1}^d a_i^{(k)}(\mathbf{x}) \partial_{x_k} w_i(t,
   \mathbf{x}) + (\mathbf{B}(\mathbf{x}) \mathbf{w}(t, \mathbf{x}))_i = 0$ on $[0, T) \times
   \Omega$;
3. $\mathbf{w}(0, \mathbf{x}) = \mathbf{w}_0(\mathbf{x})$ on $\Omega$;
4. $w_i(t, \mathbf{x}) = u_i(t, \mathbf{x})$ on the inflow boundary $\Gamma_i^-$ for $t \in [0, T)$.
-/
def IsHyperbolicIBVPSolution
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (u w : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) : Prop :=
  (∃ W : Set (ℝ × EuclideanSpace ℝ (Fin d)),
    IsOpen W ∧ Ico 0 T ×ˢ closure Ω ⊆ W ∧ ContDiffOn ℝ 1 (Function.uncurry w) W) ∧
  (∀ t ∈ Ico 0 T, ∀ x ∈ Ω, ∀ i : Fin m,
    deriv (fun τ ↦ w τ x i) t +
      ∑ k : Fin d, a i x k * fderiv ℝ (fun y ↦ w t y i) x (EuclideanSpace.single k 1) +
      ∑ j : Fin m, B x i j * w t x j = 0) ∧
  (∀ x ∈ Ω, w 0 x = w₀ x) ∧
  (∀ t ∈ Ico 0 T, ∀ i : Fin m, ∀ x ∈ inflowBoundary Ω a i, w t x i = u t x i)

/-- Characterization of `IsHyperbolicIBVPSolution`. -/
@[simp, grind =]
theorem isHyperbolicIBVPSolution_iff
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {w₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {u w : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} :
    IsHyperbolicIBVPSolution Ω T a B w₀ u w ↔
      (∃ W : Set (ℝ × EuclideanSpace ℝ (Fin d)),
        IsOpen W ∧ Ico 0 T ×ˢ closure Ω ⊆ W ∧ ContDiffOn ℝ 1 (Function.uncurry w) W) ∧
      (∀ t ∈ Ico 0 T, ∀ x ∈ Ω, ∀ i : Fin m,
        deriv (fun τ ↦ w τ x i) t +
          ∑ k : Fin d, a i x k * fderiv ℝ (fun y ↦ w t y i) x (EuclideanSpace.single k 1) +
          ∑ j : Fin m, B x i j * w t x j = 0) ∧
      (∀ x ∈ Ω, w 0 x = w₀ x) ∧
      (∀ t ∈ Ico 0 T, ∀ i : Fin m, ∀ x ∈ inflowBoundary Ω a i, w t x i = u t x i) := Iff.rfl

/-- Spacetime $C^1$ regularity neighborhood of an `IsHyperbolicIBVPSolution`. -/
theorem IsHyperbolicIBVPSolution.exists_open_contDiffOn
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {w₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {u w : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (h : IsHyperbolicIBVPSolution Ω T a B w₀ u w) :
    ∃ W : Set (ℝ × EuclideanSpace ℝ (Fin d)),
      IsOpen W ∧ Ico 0 T ×ˢ closure Ω ⊆ W ∧ ContDiffOn ℝ 1 (Function.uncurry w) W := h.1

/-- Pointwise PDE identity of an `IsHyperbolicIBVPSolution`. -/
theorem IsHyperbolicIBVPSolution.pde
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {w₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {u w : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (h : IsHyperbolicIBVPSolution Ω T a B w₀ u w)
    {t : ℝ} (ht : t ∈ Ico 0 T) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (i : Fin m) :
    deriv (fun τ ↦ w τ x i) t +
      ∑ k : Fin d, a i x k * fderiv ℝ (fun y ↦ w t y i) x (EuclideanSpace.single k 1) +
      ∑ j : Fin m, B x i j * w t x j = 0 := h.2.1 t ht x hx i

/-- Initial condition of an `IsHyperbolicIBVPSolution`. -/
theorem IsHyperbolicIBVPSolution.init
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {w₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {u w : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (h : IsHyperbolicIBVPSolution Ω T a B w₀ u w)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    w 0 x = w₀ x := h.2.2.1 x hx

/-- Inflow Dirichlet boundary condition of an `IsHyperbolicIBVPSolution`. -/
theorem IsHyperbolicIBVPSolution.inflow_bc
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {w₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {u w : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (h : IsHyperbolicIBVPSolution Ω T a B w₀ u w)
    {t : ℝ} (ht : t ∈ Ico 0 T) (i : Fin m)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ inflowBoundary Ω a i) :
    w t x i = u t x i := h.2.2.2 t ht i x hx

/-- Diagonal-matrix form of the PDE in `IsHyperbolicIBVPSolution` using `advectionDiagMatrix`. -/
theorem IsHyperbolicIBVPSolution.pde_matrix
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {w₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {u w : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (h : IsHyperbolicIBVPSolution Ω T a B w₀ u w)
    {t : ℝ} (ht : t ∈ Ico 0 T) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (i : Fin m) :
    deriv (fun τ ↦ w τ x i) t +
      ∑ k : Fin d, ((advectionDiagMatrix a k x) *ᵥ
        fun j ↦ fderiv ℝ (fun y ↦ w t y j) x (EuclideanSpace.single k 1)) i +
      ((B x) *ᵥ (w t x).ofLp) i = 0 := by
  simp only [advectionDiagMatrix_def, Matrix.mulVec_diagonal]
  simpa [Matrix.mulVec, dotProduct] using h.pde ht hx i

/-- Every spatial slice $x \mapsto w_i(t, x)$ ($t \in [0, T)$) of an IBVP solution that is $C^s$ on
an open neighborhood of $[0, T) \times \overline{\Omega}$ over a bounded open domain $\Omega$
defines an element of the Sobolev space $H^s(\Omega) = W^{s,2}(\Omega)$. -/
theorem IsHyperbolicIBVPSolution.exists_wkp_slice
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {T : ℝ} {a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {w₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {u w : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hsol : IsHyperbolicIBVPSolution Ω T a B w₀ u w)
    {s : ℕ} {W : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    (hW : IsOpen W) (hsub : Ico 0 T ×ˢ closure Ω ⊆ W)
    (hws : ContDiffOn ℝ s (Function.uncurry w) W)
    {t : ℝ} (ht : t ∈ Ico 0 T) (i : Fin m) :
    ∃ v : TauCeti.Wkp volume ⟨Ω, hΩ⟩ 2 s,
      ((TauCeti.Wkp.value s v : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω]
        fun x ↦ w t x i) ∧
      (∀ x ∈ inflowBoundary Ω a i, w t x i = u t x i) := by
  let U : Set (EuclideanSpace ℝ (Fin d)) := {x | (t, x) ∈ W}
  have hU : IsOpen U := hW.preimage (continuous_const.prodMk continuous_id)
  have hclU : closure Ω ⊆ U := fun x hx ↦ hsub ⟨ht, hx⟩
  have hslice : ContDiffOn ℝ s (fun x ↦ w t x i) U := by
    have h1 : ContDiffOn ℝ s (fun x ↦ Function.uncurry w (t, x)) U :=
      hws.comp (contDiff_const.prodMk contDiff_id).contDiffOn (s := U) fun x hx ↦ hx
    exact (EuclideanSpace.proj i).contDiff.comp_contDiffOn h1
  obtain ⟨v, hv⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (p := 2) (Omega := (⟨Ω, hΩ⟩ : Opens _)) s hU hslice
    hbdd.isCompact_closure subset_closure hclU
  exact ⟨v, hv, fun x hx ↦ hsol.inflow_bc ht i hx⟩

end ProblemSetup

/-! ### 2. Exponential Stability in $L^2(\Omega)$ -/

section L2Stability

variable {d m : ℕ}

/-- Squared spatial $L^2(\Omega; \mathbb{R}^m)$ norm $\int_\Omega \|\mathbf{v}(\mathbf{x})\|^2 \,
d\mathbf{x}$. -/
def l2NormSq (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ x in Ω, ‖v x‖ ^ 2

/-- Definitional unfolding of `l2NormSq`. -/
theorem l2NormSq_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) :
    l2NormSq Ω v = ∫ x in Ω, ‖v x‖ ^ 2 := rfl

/-- Componentwise sum representation $\int_\Omega \sum_{i=1}^m v_i(\mathbf{x})^2 \, d\mathbf{x}$ of
`l2NormSq`. -/
theorem l2NormSq_eq_integral_sum_sq (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) :
    l2NormSq Ω v = ∫ x in Ω, ∑ i : Fin m, (v x i) ^ 2 := by
  simp_rw [l2NormSq_def, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

/-- Nonnegativity of `l2NormSq`. -/
theorem l2NormSq_nonneg (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) :
    0 ≤ l2NormSq Ω v :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Spatial $L^2(\Omega; \mathbb{R}^m)$ norm $\sqrt{\int_\Omega \|\mathbf{v}(\mathbf{x})\|^2 \,
d\mathbf{x}}$. -/
def l2Norm (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.sqrt (l2NormSq Ω v)

/-- Definitional unfolding of `l2Norm`. -/
theorem l2Norm_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) :
    l2Norm Ω v = Real.sqrt (l2NormSq Ω v) := rfl

/-- Nonnegativity of `l2Norm`. -/
theorem l2Norm_nonneg (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) :
    0 ≤ l2Norm Ω v :=
  Real.sqrt_nonneg _

@[simp]
theorem sq_l2Norm (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) :
    (l2Norm Ω v) ^ 2 = l2NormSq Ω v :=
  Real.sq_sqrt (l2NormSq_nonneg Ω v)

/-- Exponential stability at zero in the $L^2(\Omega)$-sense on $[0, T)$: there exists $C > 0$ such
that $\|\mathbf{w}(t, \cdot)\|_{L^2(\Omega)} \le \exp(-C t) \|\mathbf{w}(0, \cdot)\|_{L^2(\Omega)}$
for all $t \in [0, T)$. -/
def IsL2ExpStable (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ C > 0, ∀ t ∈ Ico 0 T, l2Norm Ω (w t) ≤ Real.exp (-C * t) * l2Norm Ω (w 0)

/-- Characterization of `IsL2ExpStable`. -/
@[simp, grind =]
theorem isL2ExpStable_iff {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} :
    IsL2ExpStable Ω T w ↔
      ∃ C > 0, ∀ t ∈ Ico 0 T, l2Norm Ω (w t) ≤ Real.exp (-C * t) * l2Norm Ω (w 0) := Iff.rfl

/-- Equivalence between $L^2(\Omega)$-norm exponential stability and squared-$L^2(\Omega)$-norm
exponential decay on $[0, T)$. -/
theorem isL2ExpStable_iff_sq {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} :
    IsL2ExpStable Ω T w ↔
      ∃ C' > 0, ∀ t ∈ Ico 0 T, l2NormSq Ω (w t) ≤ Real.exp (-C' * t) * l2NormSq Ω (w 0) := by
  constructor
  · rintro ⟨C, hC, hdecay⟩
    refine ⟨2 * C, by positivity, fun t ht ↦ ?_⟩
    have hsq := pow_le_pow_left₀ (l2Norm_nonneg Ω (w t)) (hdecay t ht) 2
    rw [sq_l2Norm, mul_pow, sq_l2Norm, ← Real.exp_nat_mul] at hsq
    rwa [show -(2 * C) * t = ((2 : ℕ) : ℝ) * (-C * t) by push_cast; ring]
  · rintro ⟨C', hC', hdecay⟩
    refine ⟨C' / 2, half_pos hC', fun t ht ↦ ?_⟩
    have hrt := Real.sqrt_le_sqrt (hdecay t ht)
    rw [← l2Norm_def, Real.sqrt_mul (Real.exp_nonneg _), ← l2Norm_def] at hrt
    have hexp : Real.sqrt (Real.exp (-C' * t)) = Real.exp (-(C' / 2) * t) := by
      rw [← Real.sqrt_sq (Real.exp_nonneg (-(C' / 2) * t)), ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    rwa [hexp] at hrt

end L2Stability

/-! ### 3. Exponentially Weighted Lyapunov Functional and Matrix Condition -/

section LyapunovSetup

variable {d m : ℕ}

/-- Diagonal exponential weight matrix $\mathcal{E}(\mu(\mathbf{x})) =
\mathrm{diag}(\exp(\mu_0(\mathbf{x})), \dots, \exp(\mu_{m-1}(\mathbf{x})))$. -/
def lyapunovWeight
    (μ : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun i ↦ Real.exp (μ i x)

/-- Definitional unfolding of `lyapunovWeight`. -/
theorem lyapunovWeight_def
    (μ : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    lyapunovWeight μ x = Matrix.diagonal fun i ↦ Real.exp (μ i x) := rfl

@[simp, grind =]
theorem lyapunovWeight_apply_same
    (μ : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    lyapunovWeight μ x i i = Real.exp (μ i x) := by
  simp [lyapunovWeight]

/-- Diagonal spatial-derivative matrix $\mathcal{M}^{(k)}(\mathbf{x}) =
\mathrm{diag}(\partial_{x_k} \mu_0(\mathbf{x}), \dots, \partial_{x_k} \mu_{m-1}(\mathbf{x}))$. -/
def weightDerivMatrix
    (μ : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun i ↦ fderiv ℝ (μ i) x (EuclideanSpace.single k 1)

/-- Definitional unfolding of `weightDerivMatrix`. -/
theorem weightDerivMatrix_def
    (μ : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    weightDerivMatrix μ k x =
      Matrix.diagonal fun i ↦ fderiv ℝ (μ i) x (EuclideanSpace.single k 1) := rfl

/-- Exponentially weighted $L^2$ Lyapunov functional
$L(t) = \int_\Omega \sum_{i=1}^m w_i(t, \mathbf{x})^2 \exp(\mu_i(\mathbf{x})) \, d\mathbf{x}$. -/
def lyapunovFunctional
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) (t : ℝ) : ℝ :=
  ∫ x in Ω, ∑ i : Fin m, (w t x i) ^ 2 * Real.exp (μ i x)

/-- Definitional unfolding of `lyapunovFunctional`. -/
theorem lyapunovFunctional_def
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    lyapunovFunctional Ω μ w t =
      ∫ x in Ω, ∑ i : Fin m, (w t x i) ^ 2 * Real.exp (μ i x) := rfl

/-- Matrix quadratic-form representation $L(t) = \int_\Omega \mathbf{w}(t, \mathbf{x})^T
\mathcal{E}(\mu(\mathbf{x})) \mathbf{w}(t, \mathbf{x}) \, d\mathbf{x}$ of `lyapunovFunctional`. -/
theorem lyapunovFunctional_eq_quadratic
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    lyapunovFunctional Ω μ w t =
      ∫ x in Ω, dotProduct (w t x).ofLp ((lyapunovWeight μ x) *ᵥ (w t x).ofLp) := by
  rw [lyapunovFunctional_def]
  congr 1 with x
  simp only [lyapunovWeight_def, Matrix.mulVec_diagonal, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (w t x i) ^ 2 * Real.exp (μ i x) = w t x i * (Real.exp (μ i x) * w t x i)
  ring

/-- Nonnegativity of `lyapunovFunctional`. -/
theorem lyapunovFunctional_nonneg
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    0 ≤ lyapunovFunctional Ω μ w t :=
  integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)

/-! #### Coordinate-to-intrinsic differential calculus helpers -/

private lemma euclidean_eq_sum_single (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ k : Fin d, v k • EuclideanSpace.single k (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- Directional inner product with a gradient written in standard coordinate partials. -/
theorem inner_gradient_eq_sum_fderiv_single
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, ∇ g x⟫_ℝ = ∑ k : Fin d, v k * fderiv ℝ g x (EuclideanSpace.single k 1) := by
  rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
  conv_lhs => rw [euclidean_eq_sum_single v]
  simp [map_sum, map_smul, smul_eq_mul]

/-- Pointwise divergence written as the sum of coordinate partial derivatives. -/
theorem pointwiseDiv_eq_sum_fderiv_single
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hv : DifferentiableAt ℝ v x) :
    TauCeti.PDE.pointwiseDiv v x =
      ∑ k : Fin d, fderiv ℝ (fun y ↦ v y k) x (EuclideanSpace.single k 1) := by
  rw [TauCeti.PDE.pointwiseDiv_apply,
    LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hproj : HasFDerivAt (fun y ↦ v y k)
      ((EuclideanSpace.proj k).comp (fderiv ℝ v x)) x := by
    change HasFDerivAt ((EuclideanSpace.proj k) ∘ v) _ x
    exact (EuclideanSpace.proj k).hasFDerivAt.comp x hv.hasFDerivAt
  rw [hproj.fderiv]
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

/-- Product rule for `TauCeti.PDE.pointwiseDiv` applied to `f • v`. -/
theorem pointwiseDiv_smul
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hv : DifferentiableAt ℝ v x) :
    TauCeti.PDE.pointwiseDiv (fun y ↦ f y • v y) x =
      ⟪v x, ∇ f x⟫_ℝ + f x * TauCeti.PDE.pointwiseDiv v x := by
  rw [pointwiseDiv_eq_sum_fderiv_single (v := fun y ↦ f y • v y) (hf.smul hv),
    inner_gradient_eq_sum_fderiv_single, pointwiseDiv_eq_sum_fderiv_single hv,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hvk : DifferentiableAt ℝ (fun y ↦ v y k) x := by
    change DifferentiableAt ℝ ((EuclideanSpace.proj k) ∘ v) x
    exact (EuclideanSpace.proj k).differentiableAt.comp x hv
  have hmul : HasFDerivAt (fun y ↦ f y * v y k)
      (f x • fderiv ℝ (fun y ↦ v y k) x + v x k • fderiv ℝ f x) x :=
    hf.hasFDerivAt.fun_mul hvk.hasFDerivAt
  have heq : (fun y ↦ (f y • v y) k) = fun y ↦ f y * v y k := by ext y; simp
  rw [heq, hmul.fderiv]
  simp
  ring

/-- Chain-and-product rule for $\langle \mathbf{v}, \nabla (g^2 \exp(h))(\mathbf{x}) \rangle$. -/
theorem inner_gradient_sq_mul_exp
    {g h : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (v : EuclideanSpace ℝ (Fin d))
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    ⟪v, ∇ (fun y ↦ (g y) ^ 2 * Real.exp (h y)) x⟫_ℝ =
      2 * g x * ⟪v, ∇ g x⟫_ℝ * Real.exp (h x) +
        (g x) ^ 2 * ⟪v, ∇ h x⟫_ℝ * Real.exp (h x) := by
  have hg2 : HasFDerivAt (fun y ↦ (g y) ^ 2) ((2 * g x) • fderiv ℝ g x) x := by
    simpa [sq, two_mul, add_smul] using hg.hasFDerivAt.fun_mul hg.hasFDerivAt
  have hexp : HasFDerivAt (fun y ↦ Real.exp (h y)) (Real.exp (h x) • fderiv ℝ h x) x :=
    (Real.hasDerivAt_exp (h x)).comp_hasFDerivAt x hh.hasFDerivAt
  have hprod : HasFDerivAt (fun y ↦ (g y) ^ 2 * Real.exp (h y))
      ((g x) ^ 2 • (Real.exp (h x) • fderiv ℝ h x) +
        Real.exp (h x) • ((2 * g x) • fderiv ℝ g x)) x :=
    hg2.fun_mul hexp
  rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply, hprod.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hg_in : fderiv ℝ g x v = ⟪v, ∇ g x⟫_ℝ := by
    rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
  have hh_in : fderiv ℝ h x v = ⟪v, ∇ h x⟫_ℝ := by
    rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
  rw [hg_in, hh_in]; ring

/-- Equivalence between the $m \times m$ matrix Lyapunov weight equation
$\sum_{k=1}^d (\mathcal{M}^{(k)}(\mathbf{x}) \mathbf{A}^{(k)}(\mathbf{x}) +
\partial_{x_k} \mathbf{A}^{(k)}(\mathbf{x})) + \mathcal{D} = -\mathrm{diag}(C_L^{(i)})$ with
$C_L^{(i)} \ge C_L$ and the conjunction of diagonality of $\mathcal{D}$ with the rowwise inequality
$\langle \mathbf{a}_i(\mathbf{x}), \nabla \mu_i(\mathbf{x}) \rangle + \mathrm{div}\,\mathbf{a}_i
(\mathbf{x}) + \mathcal{D}_{ii} \le -C_L$. -/
theorem matrix_lyapunov_condition_iff
    {a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Matrix (Fin m) (Fin m) ℝ} {C_L : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (ha : ∀ i, DifferentiableAt ℝ (a i) x) :
    (∃ c : Fin m → ℝ, (∀ i, C_L ≤ c i) ∧
      ∑ k : Fin d,
        (weightDerivMatrix μ k x * advectionDiagMatrix a k x +
          Matrix.diagonal fun i ↦ fderiv ℝ (fun y ↦ a i y k) x (EuclideanSpace.single k 1)) +
        D = -Matrix.diagonal c) ↔
      (D.IsDiag ∧ ∀ i : Fin m,
        ⟪a i x, ∇ (μ i) x⟫_ℝ + TauCeti.PDE.pointwiseDiv (a i) x + D i i ≤ -C_L) := by
  constructor
  · rintro ⟨c, hc, hmat⟩
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · have hentry := congr_fun (congr_fun hmat i) j
      simp only [Matrix.add_apply, Matrix.sum_apply, weightDerivMatrix_def, advectionDiagMatrix_def,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ hij, Matrix.neg_apply] at hentry
      simpa using hentry
    · have hentry := congr_fun (congr_fun hmat i) i
      simp only [Matrix.add_apply, Matrix.sum_apply, weightDerivMatrix_def, advectionDiagMatrix_def,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq _ i, Matrix.neg_apply] at hentry
      rw [inner_gradient_eq_sum_fderiv_single (a i x), pointwiseDiv_eq_sum_fderiv_single (ha i)]
      have hsum : (∑ k : Fin d, a i x k * fderiv ℝ (μ i) x (EuclideanSpace.single k 1)) +
          (∑ k : Fin d, fderiv ℝ (fun y ↦ a i y k) x (EuclideanSpace.single k 1)) =
          ∑ k : Fin d, (fderiv ℝ (μ i) x (EuclideanSpace.single k 1) * a i x k +
            fderiv ℝ (fun y ↦ a i y k) x (EuclideanSpace.single k 1)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      linarith [hc i]
  · rintro ⟨hD, hrow⟩
    refine ⟨fun i ↦ -(⟪a i x, ∇ (μ i) x⟫_ℝ + TauCeti.PDE.pointwiseDiv (a i) x + D i i),
      fun i ↦ by linarith [hrow i], ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, Matrix.sum_apply, weightDerivMatrix_def, advectionDiagMatrix_def,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq _ i, Matrix.neg_apply]
      rw [inner_gradient_eq_sum_fderiv_single (a i x), pointwiseDiv_eq_sum_fderiv_single (ha i),
        ← Finset.sum_add_distrib]
      have hsum : ∑ k : Fin d, (fderiv ℝ (μ i) x (EuclideanSpace.single k 1) * a i x k +
            fderiv ℝ (fun y ↦ a i y k) x (EuclideanSpace.single k 1)) =
          ∑ k : Fin d, (a i x k * fderiv ℝ (μ i) x (EuclideanSpace.single k 1) +
            fderiv ℝ (fun y ↦ a i y k) x (EuclideanSpace.single k 1)) :=
        Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum]
      ring
    · simp [weightDerivMatrix_def, advectionDiagMatrix_def, Matrix.diagonal_mul_diagonal,
        Matrix.sum_apply, hij, hD hij]

end LyapunovSetup

end Papers.arxiv_2410_21890

end
