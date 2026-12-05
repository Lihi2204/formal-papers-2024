module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Mohammadi, Alvise Sommariva, Marco
   Vianello, "Unisolvence of Kansa collocation for elliptic equations by polyharmonic splines
   with random fictitious centers", arXiv:2410.03279, https://arxiv.org/abs/2410.03279. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.RandomCollocation

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Elliptic Operators, Polyharmonic Splines, and Kansa Collocation Matrices (`arXiv:2410.03279`)

This module formalizes the mathematical setup of Section 2 (`elliptic4.tex`, lines 87–164) of
Mohammadi, Sommariva, and Vianello, *"Unisolvence of Kansa collocation for elliptic equations by
polyharmonic splines with random fictitious centers"* (`arXiv:2410.03279`), under standard Lean
axioms:

1. **Second-order elliptic operator and mixed boundary conditions**:
   * `ellipticOp`: the non-divergence operator
     $\mathcal{L} u(P) = \sum_{i,j=1}^d c_{ij}(P) \partial^2_{x_i x_j} u(P) +
     \langle \nabla u(P), \vec{b}(P) \rangle + \rho(P) u(P)$.
   * `IsEllipticOn`: pointwise ellipticity $\sum_{i,j} c_{ij}(P) \xi_i \xi_j \neq 0$ for all
     $P \in \Omega$ and $\xi \neq 0$.
   * `normalDeriv`, `IsBoundaryPartition`, `boundaryOp`: the normal derivative
     $\partial_\nu u = \langle \nabla u, \vec{\nu} \rangle$, the disjoint partition
     $\partial \Omega = \Gamma_1 \cup \Gamma_2$, and the boundary operator
     $\mathcal{B} u = \chi_{\Gamma_1} u + \chi_{\Gamma_2} \partial_\nu u$, including purely
     Dirichlet ($\Gamma_2 = \emptyset$) and purely Neumann ($\Gamma_1 = \emptyset$) specializations.
2. **Polyharmonic splines (TPS & RP) and differential identities**:
   * `IsTPSOrder`, `IsRPOrder`, `tpsOrder`, `rpOrder`, and the equivalence
     `isTPSOrder_or_isRPOrder_iff` ($k \ge 3$).
   * `phsProfile`, `phsKernel`, symmetry, and off-center/off-diagonal real-analyticity
     (`analyticOnNhd_phsKernel_eval`, `analyticOnNhd_phsKernel_center`).
   * Exact coordinate second derivatives (`fderiv_fderiv_phsKernel_apply`), gradient
     (`gradient_phsKernel`), normal derivative (`normalDeriv_phsKernel`), elliptic operator
     evaluation (`ellipticOp_phsKernel`), and explicit TPS/RP closed-form coefficient identities.
3. **Kansa collocation matrix $K_N$ and sum-index bridge**:
   * `kansaMatrix`: the $(N_I + N_B) \times (N_I + N_B)$ collocation matrix with rows indexed by
     interior points $P_1, \dots, P_{N_I}$ and boundary points $Q_1, \dots, Q_{N_B}$.
   * `splitBoundaryEquiv`, `kansaMatrix_reindex_splitBoundaryEquiv`,
     `det_kansaMatrix_eq_polyharmonicKansaMatrix`, and
     `isUnit_kansaMatrix_iff_polyharmonicKansaMatrix`, bridging `kansaMatrix` to
     `RadialBasis.polyharmonicKansaMatrix`.

## Source correspondence

`elliptic4.tex` (Section 2, lines 87–164):
* Mixed elliptic BVP (`\label{cdr}`, lines 90–108): `ellipticOp`,
  `ellipticOp_eq_gradient`, `IsEllipticOn`, `normalDeriv`, `IsBoundaryPartition`, `boundaryOp`,
  `boundaryOp_of_mem_dirichlet`, `boundaryOp_of_mem_neumann`, `boundaryOp_of_pure_dirichlet`,
  `boundaryOp_of_pure_neumann`.
* Polyharmonic splines TPS & RP (`\label{phiA}`, lines 110–116): `IsTPSOrder`, `IsRPOrder`,
  `tpsOrder`, `rpOrder`, `rpOrder_eq_natCeil`, `isTPSOrder_or_isRPOrder_iff`, `phsProfile`,
  `phsProfile_mul_of_rp`, `phsProfile_mul_of_tps`, `phsKernel`, `phsKernel_eq_phsProfile`,
  `contDiff_phsKernel`, `analyticOnNhd_phsKernel_eval`, `analyticOnNhd_phsKernel_center`.
* Derivative identities (`\label{L}`, lines 118–137): `fderiv_fderiv_phsKernel_apply`,
  `fderiv_fderiv_phsKernel_apply_deriv`, `gradient_phsKernel`, `gradient_phsKernel_deriv`,
  `normalDeriv_phsKernel`, `normalDeriv_phsKernel_deriv`, `ellipticOp_phsKernel`,
  `deriv_phsProfile_div_eq_polyharmonicDivR`,
  `deriv_deriv_phsProfile_sub_div_eq_polyharmonicSecondDiff`,
  `polyharmonicDivR_of_tps`, `polyharmonicSecondDiff_of_tps`, `polyharmonicDivR_of_rp`,
  `polyharmonicSecondDiff_of_rp`.
* Kansa collocation matrix $K_N$ (lines 139–164): `kansaMatrix`, `splitBoundaryEquiv`,
  `kansaMatrix_reindex_splitBoundaryEquiv`, `det_kansaMatrix_eq_polyharmonicKansaMatrix`,
  `isUnit_kansaMatrix_iff_polyharmonicKansaMatrix`, `injective_splitBoundaryNodes`.

## Formalization Notes

None.
-/

@[expose] public section

open Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2410_03279

/-! ### 1. Second-Order Elliptic Operator and Mixed Boundary Conditions -/

/-- Second-order linear elliptic differential operator in non-divergence form:
$\mathcal{L} u(P) = \sum_{i,j=1}^d c_{ij}(P) \partial^2_{x_i x_j} u(P) +
\langle \nabla u(P), \vec{b}(P) \rangle + \rho(P) u(P)$. -/
noncomputable def ellipticOp {d : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.PDE.nonDivergenceOp c b ρ u P

/-- Definitional unfolding of `ellipticOp` to `TauCeti.PDE.nonDivergenceOp`. -/
theorem ellipticOp_def {d : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : EuclideanSpace ℝ (Fin d)) :
    ellipticOp c b ρ u P = TauCeti.PDE.nonDivergenceOp c b ρ u P :=
  rfl

/-- Pointwise evaluation formula for `ellipticOp`. -/
@[simp, grind =]
theorem ellipticOp_apply {d : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : EuclideanSpace ℝ (Fin d)) :
    ellipticOp c b ρ u P =
      ∑ i, ∑ j, c P i j *
          fderiv ℝ (fderiv ℝ u) P (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ u P (b P) + ρ P * u P := by
  rw [ellipticOp_def, TauCeti.PDE.nonDivergenceOp_apply]

/-- Gradient form of `ellipticOp`, matching
$\sum_{i,j=1}^d c_{ij}(P) \partial^2_{x_i x_j} u(P) + \langle \nabla u(P), \vec{b}(P) \rangle +
\rho(P) u(P)$ when `u` is differentiable at `P`. -/
theorem ellipticOp_eq_gradient {d : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : EuclideanSpace ℝ (Fin d))
    (hu : DifferentiableAt ℝ u P) :
    ellipticOp c b ρ u P =
      ∑ i, ∑ j, c P i j *
          fderiv ℝ (fderiv ℝ u) P (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ⟪gradient u P, b P⟫_ℝ + ρ P * u P := by
  rw [ellipticOp_apply, hu.hasGradientAt.fderiv_apply]

/-- Pointwise ellipticity condition on a set $\Omega \subseteq \mathbb{R}^d$:
$\sum_{i,j=1}^d c_{ij}(P) \xi_i \xi_j \neq 0$ for every $P \in \Omega$ and $\xi \neq 0$. -/
def IsEllipticOn {d : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ P ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
    (∑ i, ∑ j, c P i j * ξ i * ξ j) ≠ 0

/-- Definitional characterization of `IsEllipticOn`. -/
theorem isEllipticOn_def {d : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsEllipticOn c Ω ↔
      ∀ P ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
        (∑ i, ∑ j, c P i j * ξ i * ξ j) ≠ 0 :=
  Iff.rfl

/-- Simp characterization of `IsEllipticOn`. -/
@[simp, grind =]
theorem isEllipticOn_iff {d : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsEllipticOn c Ω ↔
      ∀ P ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
        (∑ i, ∑ j, c P i j * ξ i * ξ j) ≠ 0 :=
  Iff.rfl

/-- Pointwise specialization of `IsEllipticOn` at a point $P \in \Omega$ and nonzero direction
$\xi$. -/
theorem IsEllipticOn.apply {d : ℕ}
    {c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hc : IsEllipticOn c Ω)
    {P : EuclideanSpace ℝ (Fin d)} (hP : P ∈ Ω)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) :
    (∑ i, ∑ j, c P i j * ξ i * ξ j) ≠ 0 :=
  hc P hP ξ hξ

/-- Directional derivative along a vector field $\vec{\nu}$, representing the normal derivative
$\partial_\nu u(P) = \langle \nabla u(P), \vec{\nu}(P) \rangle$. -/
noncomputable def normalDeriv {d : ℕ}
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪gradient u P, ν P⟫_ℝ

/-- Definitional formula for `normalDeriv`. -/
theorem normalDeriv_def {d : ℕ}
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : EuclideanSpace ℝ (Fin d)) :
    normalDeriv ν u P = ⟪gradient u P, ν P⟫_ℝ :=
  rfl

/-- Pointwise evaluation formula for `normalDeriv`. -/
@[simp, grind =]
theorem normalDeriv_apply {d : ℕ}
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : EuclideanSpace ℝ (Fin d)) :
    normalDeriv ν u P = ⟪gradient u P, ν P⟫_ℝ :=
  rfl

/-- Partition of the topological boundary $\partial \Omega = \Gamma_1 \cup \Gamma_2$ into
disjoint Dirichlet ($\Gamma_1$) and Neumann ($\Gamma_2$) portions. -/
def IsBoundaryPartition {d : ℕ} (Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  frontier Ω = Γ₁ ∪ Γ₂ ∧ Disjoint Γ₁ Γ₂

/-- Definitional characterization of `IsBoundaryPartition`. -/
theorem isBoundaryPartition_def {d : ℕ} (Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))) :
    IsBoundaryPartition Ω Γ₁ Γ₂ ↔ frontier Ω = Γ₁ ∪ Γ₂ ∧ Disjoint Γ₁ Γ₂ :=
  Iff.rfl

/-- Equivalence characterization of `IsBoundaryPartition`. -/
theorem isBoundaryPartition_iff {d : ℕ} (Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))) :
    IsBoundaryPartition Ω Γ₁ Γ₂ ↔ frontier Ω = Γ₁ ∪ Γ₂ ∧ Disjoint Γ₁ Γ₂ :=
  Iff.rfl

/-- Under `IsBoundaryPartition Ω Γ₁ Γ₂`, `frontier Ω` equals `Γ₁ ∪ Γ₂`. -/
theorem IsBoundaryPartition.frontier_eq {d : ℕ} {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsBoundaryPartition Ω Γ₁ Γ₂) : frontier Ω = Γ₁ ∪ Γ₂ :=
  h.1

/-- Under `IsBoundaryPartition Ω Γ₁ Γ₂`, `Γ₁` and `Γ₂` are disjoint. -/
theorem IsBoundaryPartition.disjoint {d : ℕ} {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsBoundaryPartition Ω Γ₁ Γ₂) : Disjoint Γ₁ Γ₂ :=
  h.2

/-- Every boundary point of $\Omega$ belongs to either $\Gamma_1$ or $\Gamma_2$ under a boundary
partition. -/
theorem mem_or_mem_of_mem_frontier {d : ℕ} {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsBoundaryPartition Ω Γ₁ Γ₂) {P : EuclideanSpace ℝ (Fin d)} (hP : P ∈ frontier Ω) :
    P ∈ Γ₁ ∨ P ∈ Γ₂ := by
  simpa [h.1] using hP

/-- Under a boundary partition, a point in $\Gamma_1$ does not belong to $\Gamma_2$. -/
theorem not_mem_right_of_mem_left {d : ℕ} {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsBoundaryPartition Ω Γ₁ Γ₂) {P : EuclideanSpace ℝ (Fin d)} (hP : P ∈ Γ₁) :
    P ∉ Γ₂ :=
  Set.disjoint_left.mp h.2 hP

/-- Under a boundary partition, a point in $\Gamma_2$ does not belong to $\Gamma_1$. -/
theorem not_mem_left_of_mem_right {d : ℕ} {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsBoundaryPartition Ω Γ₁ Γ₂) {P : EuclideanSpace ℝ (Fin d)} (hP : P ∈ Γ₂) :
    P ∉ Γ₁ :=
  Set.disjoint_right.mp h.2 hP

/-- Mixed Dirichlet–Neumann boundary operator
$\mathcal{B} u(P) = \chi_{\Gamma_1}(P) u(P) + \chi_{\Gamma_2}(P) \partial_\nu u(P)$. -/
noncomputable def boundaryOp {d : ℕ} (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Γ₁.indicator (fun _ ↦ u P) P + Γ₂.indicator (fun _ ↦ normalDeriv ν u P) P

/-- Definitional formula for `boundaryOp`. -/
theorem boundaryOp_def {d : ℕ} (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : EuclideanSpace ℝ (Fin d)) :
    boundaryOp Γ₁ Γ₂ ν u P =
      Γ₁.indicator (fun _ ↦ u P) P + Γ₂.indicator (fun _ ↦ normalDeriv ν u P) P :=
  rfl

/-- Evaluation of `boundaryOp` on a Dirichlet boundary point $P \in \Gamma_1$. -/
theorem boundaryOp_of_mem_dirichlet {d : ℕ} {Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hdisj : Disjoint Γ₁ Γ₂)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    {P : EuclideanSpace ℝ (Fin d)} (hP : P ∈ Γ₁) :
    boundaryOp Γ₁ Γ₂ ν u P = u P := by
  have hP2 : P ∉ Γ₂ := Set.disjoint_left.mp hdisj hP
  simp [boundaryOp_def, Set.indicator_of_mem hP, Set.indicator_of_notMem hP2]

/-- Evaluation of `boundaryOp` on a Neumann boundary point $P \in \Gamma_2$. -/
theorem boundaryOp_of_mem_neumann {d : ℕ} {Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hdisj : Disjoint Γ₁ Γ₂)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    {P : EuclideanSpace ℝ (Fin d)} (hP : P ∈ Γ₂) :
    boundaryOp Γ₁ Γ₂ ν u P = normalDeriv ν u P := by
  have hP1 : P ∉ Γ₁ := Set.disjoint_right.mp hdisj hP
  simp [boundaryOp_def, Set.indicator_of_notMem hP1, Set.indicator_of_mem hP]

/-- When $\Gamma_2 = \emptyset$, `boundaryOp` reduces to the pure Dirichlet indicator. -/
theorem boundaryOp_empty_right {d : ℕ} (Γ₁ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : EuclideanSpace ℝ (Fin d)) :
    boundaryOp Γ₁ ∅ ν u P = Γ₁.indicator (fun _ ↦ u P) P := by
  simp [boundaryOp_def]

/-- When $\Gamma_1 = \emptyset$, `boundaryOp` reduces to the pure Neumann indicator. -/
theorem boundaryOp_empty_left {d : ℕ} (Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : EuclideanSpace ℝ (Fin d)) :
    boundaryOp ∅ Γ₂ ν u P = Γ₂.indicator (fun _ ↦ normalDeriv ν u P) P := by
  simp [boundaryOp_def]

/-- Pure Dirichlet specialization: when $\Gamma_2 = \emptyset$ and $\partial \Omega = \Gamma_1$,
every boundary point $P \in \partial \Omega$ yields $\mathcal{B} u(P) = u(P)$. -/
theorem boundaryOp_of_pure_dirichlet {d : ℕ} {Ω Γ₁ : Set (EuclideanSpace ℝ (Fin d))}
    (hpart : IsBoundaryPartition Ω Γ₁ ∅)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    {P : EuclideanSpace ℝ (Fin d)} (hP : P ∈ frontier Ω) :
    boundaryOp Γ₁ ∅ ν u P = u P := by
  have hP1 : P ∈ Γ₁ := by simpa [hpart.1] using hP
  exact boundaryOp_of_mem_dirichlet hpart.2 ν u hP1

/-- Pure Neumann specialization: when $\Gamma_1 = \emptyset$ and $\partial \Omega = \Gamma_2$,
every boundary point $P \in \partial \Omega$ yields
$\mathcal{B} u(P) = \partial_\nu u(P)$. -/
theorem boundaryOp_of_pure_neumann {d : ℕ} {Ω Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hpart : IsBoundaryPartition Ω ∅ Γ₂)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    {P : EuclideanSpace ℝ (Fin d)} (hP : P ∈ frontier Ω) :
    boundaryOp ∅ Γ₂ ν u P = normalDeriv ν u P := by
  have hP2 : P ∈ Γ₂ := by simpa [hpart.1] using hP
  exact boundaryOp_of_mem_neumann hpart.2 ν u hP2

/-! ### 2. Polyharmonic Splines (TPS & RP) and Differential Identities -/

/-- Valid exponent predicate for Thin-Plate Splines (TPS): even $k$ with $k \ge 4$. -/
def IsTPSOrder (k : ℕ) : Prop :=
  Even k ∧ 4 ≤ k

/-- Definitional characterization of `IsTPSOrder`. -/
theorem isTPSOrder_def (k : ℕ) : IsTPSOrder k ↔ Even k ∧ 4 ≤ k :=
  Iff.rfl

/-- Simp characterization of `IsTPSOrder`. -/
@[simp, grind =]
theorem isTPSOrder_iff (k : ℕ) : IsTPSOrder k ↔ Even k ∧ 4 ≤ k :=
  Iff.rfl

/-- Valid exponent predicate for Radial Powers (RP): odd $k$ with $k > 2$. -/
def IsRPOrder (k : ℕ) : Prop :=
  Odd k ∧ 2 < k

/-- Definitional characterization of `IsRPOrder`. -/
theorem isRPOrder_def (k : ℕ) : IsRPOrder k ↔ Odd k ∧ 2 < k :=
  Iff.rfl

/-- Simp characterization of `IsRPOrder`. -/
@[simp, grind =]
theorem isRPOrder_iff (k : ℕ) : IsRPOrder k ↔ Odd k ∧ 2 < k :=
  Iff.rfl

/-- Polyharmonic spline order $m = k / 2 + 1$ for Thin-Plate Splines. -/
def tpsOrder (k : ℕ) : ℕ :=
  k / 2 + 1

/-- Definitional formula for `tpsOrder`. -/
theorem tpsOrder_def (k : ℕ) : tpsOrder k = k / 2 + 1 :=
  rfl

/-- Polyharmonic spline order $m = \lceil k / 2 \rceil = (k + 1) / 2$ for Radial Powers. -/
def rpOrder (k : ℕ) : ℕ :=
  (k + 1) / 2

/-- Definitional formula for `rpOrder`. -/
theorem rpOrder_def (k : ℕ) : rpOrder k = (k + 1) / 2 :=
  rfl

/-- Exact agreement of `rpOrder k` with the ceiling formula $\lceil k / 2 \rceil$. -/
theorem rpOrder_eq_natCeil (k : ℕ) : rpOrder k = ⌈(k : ℝ) / 2⌉₊ := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hdiv : rpOrder (m + m) = m := by
      rw [rpOrder_def]
      omega
    have hreal : ((m + m : ℕ) : ℝ) / 2 = (m : ℝ) := by
      push_cast
      ring
    rw [hdiv, hreal, Nat.ceil_natCast]
  · have hdiv : rpOrder (2 * m + 1) = m + 1 := by
      rw [rpOrder_def]
      omega
    rw [hdiv]
    symm
    rw [Nat.ceil_eq_iff (by omega : m + 1 ≠ 0)]
    push_cast
    constructor <;> linarith

/-- An exponent $k \in \mathbb{N}$ is a valid TPS or RP exponent if and only if $k \ge 3$. -/
theorem isTPSOrder_or_isRPOrder_iff (k : ℕ) : (IsTPSOrder k ∨ IsRPOrder k) ↔ 3 ≤ k := by
  constructor
  · rintro (⟨_, hk⟩ | ⟨_, hk⟩) <;> omega
  · intro hk
    rcases Nat.even_or_odd k with hev | hodd
    · left
      rcases hev with ⟨m, rfl⟩
      exact ⟨⟨m, rfl⟩, by omega⟩
    · right
      exact ⟨hodd, by omega⟩

/-- Every valid TPS exponent satisfies $k \ge 3$. -/
theorem IsTPSOrder.three_le {k : ℕ} (hk : IsTPSOrder k) : 3 ≤ k :=
  (isTPSOrder_or_isRPOrder_iff k).mp (Or.inl hk)

/-- Every valid RP exponent satisfies $k \ge 3$. -/
theorem IsRPOrder.three_le {k : ℕ} (hk : IsRPOrder k) : 3 ≤ k :=
  (isTPSOrder_or_isRPOrder_iff k).mp (Or.inr hk)

/-- Radial profile $\phi(r)$ for polyharmonic splines ($r^k \log r$ for TPS, $r^k$ for RP). -/
noncomputable def phsProfile (k : ℕ) (r : ℝ) : ℝ :=
  RadialBasis.polyharmonicProfile k r

/-- Definitional unfolding of `phsProfile` to `RadialBasis.polyharmonicProfile`. -/
theorem phsProfile_def (k : ℕ) (r : ℝ) :
    phsProfile k r = RadialBasis.polyharmonicProfile k r :=
  rfl

/-- Closed-form TPS radial profile $\phi(r) = r^k \log r$ when `IsTPSOrder k`. -/
theorem phsProfile_of_tps {k : ℕ} (hk : IsTPSOrder k) (r : ℝ) :
    phsProfile k r = r ^ k * Real.log r := by
  rw [phsProfile_def]
  exact RadialBasis.polyharmonicProfile_of_even hk.1 r

/-- Closed-form RP radial profile $\phi(r) = r^k$ when `IsRPOrder k`. -/
theorem phsProfile_of_rp {k : ℕ} (hk : IsRPOrder k) (r : ℝ) :
    phsProfile k r = r ^ k := by
  rw [phsProfile_def]
  exact RadialBasis.polyharmonicProfile_of_odd hk.1 r

/-- Scale homogeneity of Radial Power splines: $\phi(\varepsilon r) = \varepsilon^k \phi(r)$. -/
theorem phsProfile_mul_of_rp {k : ℕ} (hk : IsRPOrder k) (ε r : ℝ) :
    phsProfile k (ε * r) = ε ^ k * phsProfile k r := by
  rw [phsProfile_of_rp hk, phsProfile_of_rp hk, mul_pow]

/-- Scale transformation of Thin-Plate Splines for $\varepsilon > 0$:
$\phi(\varepsilon r) = \varepsilon^k \phi(r) + (\varepsilon^k \log \varepsilon) r^k$. -/
theorem phsProfile_mul_of_tps {k : ℕ} (hk : IsTPSOrder k) {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    phsProfile k (ε * r) = ε ^ k * phsProfile k r + (ε ^ k * Real.log ε) * r ^ k := by
  rw [phsProfile_of_tps hk, phsProfile_of_tps hk]
  by_cases hr : r = 0
  · have hk0 : k ≠ 0 := by
      have := hk.three_le
      omega
    simp [hr, zero_pow hk0]
  · rw [mul_pow, Real.log_mul hε.ne' hr]
    ring

/-- Unnormalized polyharmonic spline kernel $\phi_A(P) = \phi(\|P - A\|)$ on $\mathbb{R}^d$. -/
noncomputable def phsKernel {d : ℕ} (k : ℕ) (P A : EuclideanSpace ℝ (Fin d)) : ℝ :=
  RadialBasis.polyharmonicKernel k P A

/-- Definitional unfolding of `phsKernel` to `RadialBasis.polyharmonicKernel`. -/
theorem phsKernel_def {d : ℕ} (k : ℕ) (P A : EuclideanSpace ℝ (Fin d)) :
    phsKernel k P A = RadialBasis.polyharmonicKernel k P A :=
  rfl

/-- Profile form of `phsKernel`: $\phi_A(P) = \phi(\|P - A\|)$. -/
theorem phsKernel_eq_phsProfile {d : ℕ} (k : ℕ) (P A : EuclideanSpace ℝ (Fin d)) :
    phsKernel k P A = phsProfile k ‖P - A‖ := by
  rw [phsKernel_def, phsProfile_def, RadialBasis.polyharmonicKernel_def]

/-- Symmetry of `phsKernel`: $\phi_A(P) = \phi_P(A)$. -/
theorem phsKernel_symm {d : ℕ} (k : ℕ) (P A : EuclideanSpace ℝ (Fin d)) :
    phsKernel k P A = phsKernel k A P := by
  rw [phsKernel_def, phsKernel_def]
  exact RadialBasis.polyharmonicKernel_symm k P A

/-- Global $C^2(\mathbb{R}^d)$ regularity of $z \mapsto \phi_A(z)$ when $k \ge 3$. -/
theorem contDiff_phsKernel {d k : ℕ} (hk : 3 ≤ k) (A : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ 2 (fun z ↦ phsKernel k z A) := by
  have hfun : (fun z ↦ phsKernel k z A) = fun z ↦ RadialBasis.polyharmonicKernel k z A :=
    funext fun z ↦ phsKernel_def k z A
  rw [hfun]
  exact RadialBasis.contDiff_polyharmonicKernel hk A

/-- Off-diagonal real-analyticity of $P \mapsto \phi_A(P)$ on $\{A\}^c$. -/
theorem analyticOnNhd_phsKernel_eval (d k : ℕ) (A : EuclideanSpace ℝ (Fin d)) :
    AnalyticOnNhd ℝ (fun P ↦ phsKernel k P A) {A}ᶜ := by
  have hfun : (fun P ↦ phsKernel k P A) = fun P ↦ RadialBasis.polyharmonicKernel k A P :=
    funext fun P ↦ by rw [phsKernel_def, RadialBasis.polyharmonicKernel_symm]
  rw [hfun]
  exact RadialBasis.analyticOnNhd_polyharmonicKernel_center d k A

/-- Off-center real-analyticity of $A \mapsto \phi_A(P)$ on $\{P\}^c$. -/
theorem analyticOnNhd_phsKernel_center (d k : ℕ) (P : EuclideanSpace ℝ (Fin d)) :
    AnalyticOnNhd ℝ (fun A ↦ phsKernel k P A) {P}ᶜ := by
  have hfun : (fun A ↦ phsKernel k P A) = fun A ↦ RadialBasis.polyharmonicKernel k P A :=
    funext fun A ↦ phsKernel_def k P A
  rw [hfun]
  exact RadialBasis.analyticOnNhd_polyharmonicKernel_center d k P

/-- Off-diagonal coordinate second derivative identity for $\phi_A(P)$ when $k \ge 3$ and
$P \neq A$:
$\partial^2_{x_i x_j} \phi_A(P) = \delta_{ij} \frac{\phi'(r)}{r} +
\frac{(P_i - A_i)(P_j - A_j)}{r^2}\left(\phi''(r) - \frac{\phi'(r)}{r}\right)$. -/
theorem fderiv_fderiv_phsKernel_apply {d k : ℕ} (hk : 3 ≤ k)
    {P A : EuclideanSpace ℝ (Fin d)} (hPA : P ≠ A) (i j : Fin d) :
    fderiv ℝ (fderiv ℝ (fun z ↦ phsKernel k z A)) P
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      (if i = j then (1 : ℝ) else 0) * RadialBasis.polyharmonicDivR k ‖P - A‖ +
        ((P - A) i * (P - A) j / ‖P - A‖ ^ 2) *
          RadialBasis.polyharmonicSecondDiff k ‖P - A‖ := by
  have hfun : (fun z ↦ phsKernel k z A) = fun z ↦ RadialBasis.polyharmonicKernel k z A :=
    funext fun z ↦ phsKernel_def k z A
  rw [hfun, RadialBasis.fderiv_fderiv_polyharmonicKernel_apply hk hPA,
    EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_left]
  simp only [PiLp.single_apply, starRingEnd_apply, star_trivial, one_mul, div_eq_mul_inv, inv_pow]
  ring

/-- Global gradient formula $\nabla \phi_A(P) = \frac{\phi'(\|P - A\|)}{\|P - A\|} (P - A)$ for
$k \ge 3$. -/
theorem gradient_phsKernel {d k : ℕ} (hk : 3 ≤ k) (P A : EuclideanSpace ℝ (Fin d)) :
    gradient (fun z ↦ phsKernel k z A) P =
      RadialBasis.polyharmonicDivR k ‖P - A‖ • (P - A) := by
  have hfun : (fun z ↦ phsKernel k z A) = fun z ↦ RadialBasis.polyharmonicKernel k z A :=
    funext fun z ↦ phsKernel_def k z A
  rw [hfun]
  exact RadialBasis.gradient_polyharmonicKernel hk P A

/-- Normal derivative formula
$\partial_\nu \phi_A(P) = \langle P - A, \vec{\nu}(P) \rangle \frac{\phi'(\|P - A\|)}{\|P - A\|}$
for $k \ge 3$. -/
theorem normalDeriv_phsKernel {d k : ℕ} (hk : 3 ≤ k)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P A : EuclideanSpace ℝ (Fin d)) :
    normalDeriv ν (fun z ↦ phsKernel k z A) P =
      ⟪P - A, ν P⟫_ℝ * RadialBasis.polyharmonicDivR k ‖P - A‖ := by
  rw [normalDeriv_def, gradient_phsKernel hk, real_inner_smul_left, mul_comm]

/-- Closed-form evaluation of `ellipticOp` on `z ↦ phsKernel k z A` for $k \ge 3$ at any point
`P` (including `P = A`). -/
theorem ellipticOp_phsKernel {d k : ℕ} (hk : 3 ≤ k)
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (P A : EuclideanSpace ℝ (Fin d)) :
    ellipticOp c b ρ (fun z ↦ phsKernel k z A) P =
      RadialBasis.polyharmonicSecondDiff k ‖P - A‖ * ‖P - A‖⁻¹ ^ 2 *
          (∑ i, ∑ j, c P i j * (P - A) i * (P - A) j) +
        RadialBasis.polyharmonicDivR k ‖P - A‖ * (∑ i, c P i i + ⟪P - A, b P⟫_ℝ) +
        ρ P * phsKernel k P A := by
  have hfun : (fun z ↦ phsKernel k z A) = fun z ↦ RadialBasis.polyharmonicKernel k z A :=
    funext fun z ↦ phsKernel_def k z A
  rw [ellipticOp_def, hfun, RadialBasis.nonDivergenceOp_polyharmonicKernel hk c b ρ P A,
    phsKernel_def]

/-- Explicit TPS formula for $\phi'(r) / r = r^{k - 2} (k \log r + 1)$. -/
theorem polyharmonicDivR_of_tps {k : ℕ} (hk : IsTPSOrder k) (r : ℝ) :
    RadialBasis.polyharmonicDivR k r = r ^ (k - 2) * ((k : ℝ) * Real.log r + 1) :=
  RadialBasis.polyharmonicDivR_of_even hk.1 r

/-- Explicit TPS formula for $\phi''(r) - \phi'(r) / r = r^{k - 2} (k(k - 2) \log r + 2k - 2)$. -/
theorem polyharmonicSecondDiff_of_tps {k : ℕ} (hk : IsTPSOrder k) (r : ℝ) :
    RadialBasis.polyharmonicSecondDiff k r =
      r ^ (k - 2) * ((k : ℝ) * ((k : ℝ) - 2) * Real.log r + 2 * (k : ℝ) - 2) :=
  RadialBasis.polyharmonicSecondDiff_of_even hk.1 r

/-- Explicit RP formula for $\phi'(r) / r = k r^{k - 2}$. -/
theorem polyharmonicDivR_of_rp {k : ℕ} (hk : IsRPOrder k) (r : ℝ) :
    RadialBasis.polyharmonicDivR k r = (k : ℝ) * r ^ (k - 2) :=
  RadialBasis.polyharmonicDivR_of_odd hk.1 r

/-- Explicit RP formula for $\phi''(r) - \phi'(r) / r = k (k - 2) r^{k - 2}$. -/
theorem polyharmonicSecondDiff_of_rp {k : ℕ} (hk : IsRPOrder k) (r : ℝ) :
    RadialBasis.polyharmonicSecondDiff k r = (k : ℝ) * ((k : ℝ) - 2) * r ^ (k - 2) :=
  RadialBasis.polyharmonicSecondDiff_of_odd hk.1 r

private lemma hasDerivAt_phsProfile_of_ne_zero {k : ℕ} (hk : 3 ≤ k) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (phsProfile k) (r * RadialBasis.polyharmonicDivR k r) r := by
  rcases (isTPSOrder_or_isRPOrder_iff k).mpr hk with htps | hrp
  · have hfun : phsProfile k = fun t : ℝ ↦ t ^ k * Real.log t :=
      funext (phsProfile_of_tps htps)
    rw [hfun]
    have hmul := (hasDerivAt_pow k r).mul (Real.hasDerivAt_log hr)
    convert hmul using 1
    rw [polyharmonicDivR_of_tps htps]
    have h1 : r ^ (k - 2) * r = r ^ (k - 1) := by
      rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]
    have h2 : r ^ k * r⁻¹ = r ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ hr, mul_one]
    calc
      r * (r ^ (k - 2) * ((k : ℝ) * Real.log r + 1))
          = (r ^ (k - 2) * r) * ((k : ℝ) * Real.log r + 1) := by ring
      _ = r ^ (k - 1) * ((k : ℝ) * Real.log r + 1) := by rw [h1]
      _ = (k : ℝ) * r ^ (k - 1) * Real.log r + r ^ k * r⁻¹ := by
            rw [h2]
            ring
  · have hfun : phsProfile k = fun t : ℝ ↦ t ^ k :=
      funext (phsProfile_of_rp hrp)
    rw [hfun]
    convert hasDerivAt_pow k r using 1
    rw [polyharmonicDivR_of_rp hrp]
    have hpow : r * r ^ (k - 2) = r ^ (k - 1) := by
      rw [mul_comm, ← pow_succ, show k - 2 + 1 = k - 1 by omega]
    calc
      r * ((k : ℝ) * r ^ (k - 2)) = (k : ℝ) * (r * r ^ (k - 2)) := by ring
      _ = (k : ℝ) * r ^ (k - 1) := by rw [hpow]

private lemma hasDerivAt_polyharmonicDivR_of_ne_zero {k : ℕ} (hk : 3 ≤ k) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (RadialBasis.polyharmonicDivR k)
      (RadialBasis.polyharmonicSecondDiff k r * r⁻¹) r := by
  rcases (isTPSOrder_or_isRPOrder_iff k).mpr hk with htps | hrp
  · have h4 : 4 ≤ k := htps.2
    have hfun : RadialBasis.polyharmonicDivR k =
        fun t : ℝ ↦ t ^ (k - 2) * ((k : ℝ) * Real.log t + 1) :=
      funext (polyharmonicDivR_of_tps htps)
    rw [hfun]
    have hd := (hasDerivAt_pow (k - 2) r).mul
      (((Real.hasDerivAt_log hr).const_mul (k : ℝ)).add (hasDerivAt_const r 1))
    convert hd using 1
    rw [polyharmonicSecondDiff_of_tps htps]
    have hpow : r ^ (k - 2) * r⁻¹ = r ^ (k - 3) := by
      rw [show k - 2 = (k - 3) + 1 by omega, pow_succ, mul_assoc, mul_inv_cancel₀ hr, mul_one]
    have hcast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    rw [show k - 2 - 1 = k - 3 by omega, hcast]
    calc
      r ^ (k - 2) * ((k : ℝ) * ((k : ℝ) - 2) * Real.log r + 2 * (k : ℝ) - 2) * r⁻¹
          = (r ^ (k - 2) * r⁻¹) *
              ((k : ℝ) * ((k : ℝ) - 2) * Real.log r + 2 * (k : ℝ) - 2) := by ring
      _ = r ^ (k - 3) * ((k : ℝ) * ((k : ℝ) - 2) * Real.log r + 2 * (k : ℝ) - 2) := by
            rw [hpow]
      _ = ((k : ℝ) - 2) * r ^ (k - 3) * ((k : ℝ) * Real.log r + 1) +
            r ^ (k - 2) * ((k : ℝ) * r⁻¹ + 0) := by
            rw [← hpow]
            ring
  · have hfun : RadialBasis.polyharmonicDivR k = fun t : ℝ ↦ (k : ℝ) * t ^ (k - 2) :=
      funext (polyharmonicDivR_of_rp hrp)
    rw [hfun]
    have hd := (hasDerivAt_pow (k - 2) r).const_mul (k : ℝ)
    convert hd using 1
    rw [polyharmonicSecondDiff_of_rp hrp]
    have hpow : r ^ (k - 2) * r⁻¹ = r ^ (k - 3) := by
      rw [show k - 2 = (k - 3) + 1 by omega, pow_succ, mul_assoc, mul_inv_cancel₀ hr, mul_one]
    have hcast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    rw [show k - 2 - 1 = k - 3 by omega, hcast]
    calc
      (k : ℝ) * ((k : ℝ) - 2) * r ^ (k - 2) * r⁻¹
          = (k : ℝ) * ((k : ℝ) - 2) * (r ^ (k - 2) * r⁻¹) := by ring
      _ = (k : ℝ) * (((k : ℝ) - 2) * r ^ (k - 3)) := by
            rw [hpow]
            ring

/-- Divided univariate derivative bridge: for $k \ge 3$ and every $r \in \mathbb{R}$,
$\phi'(r) / r$ coincides with `RadialBasis.polyharmonicDivR k r`. -/
theorem deriv_phsProfile_div_eq_polyharmonicDivR {k : ℕ} (hk : 3 ≤ k) (r : ℝ) :
    deriv (phsProfile k) r / r = RadialBasis.polyharmonicDivR k r := by
  by_cases hr : r = 0
  · subst hr
    rw [div_zero, RadialBasis.polyharmonicDivR_zero hk]
  · rw [(hasDerivAt_phsProfile_of_ne_zero hk hr).deriv, mul_div_cancel_left₀ _ hr]

/-- Second univariate derivative bridge: for $k \ge 3$ and $r \neq 0$,
$\phi''(r) - \phi'(r) / r$ coincides with `RadialBasis.polyharmonicSecondDiff k r`. -/
theorem deriv_deriv_phsProfile_sub_div_eq_polyharmonicSecondDiff {k : ℕ} (hk : 3 ≤ k)
    {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (phsProfile k)) r - deriv (phsProfile k) r / r =
      RadialBasis.polyharmonicSecondDiff k r := by
  have hev : deriv (phsProfile k) =ᶠ[nhds r] fun t : ℝ ↦ t * RadialBasis.polyharmonicDivR k t := by
    filter_upwards [isOpen_ne.mem_nhds hr] with t ht
    exact (hasDerivAt_phsProfile_of_ne_zero hk ht).deriv
  have hd_prod : HasDerivAt (fun t : ℝ ↦ t * RadialBasis.polyharmonicDivR k t)
      (RadialBasis.polyharmonicDivR k r + RadialBasis.polyharmonicSecondDiff k r) r := by
    have hm := (hasDerivAt_id' r).mul (hasDerivAt_polyharmonicDivR_of_ne_zero hk hr)
    convert hm using 1
    have hcancel : r * (RadialBasis.polyharmonicSecondDiff k r * r⁻¹) =
        RadialBasis.polyharmonicSecondDiff k r := by
      rw [← mul_assoc, mul_comm r _, mul_assoc, mul_inv_cancel₀ hr, mul_one]
    rw [one_mul, hcancel]
  have hd2 : HasDerivAt (deriv (phsProfile k))
      (RadialBasis.polyharmonicDivR k r + RadialBasis.polyharmonicSecondDiff k r) r :=
    hd_prod.congr_of_eventuallyEq hev
  rw [hd2.deriv, deriv_phsProfile_div_eq_polyharmonicDivR hk r]
  ring

/-- Literal univariate-derivative form of the off-diagonal coordinate second derivative identity
(`\label{L}`, `elliptic4.tex` line 120) for $k \ge 3$ and $P \neq A$:
$\partial^2_{x_i x_j} \phi_A(P) = \delta_{ij} \frac{\phi'(r)}{r} +
\frac{(P_i - A_i)(P_j - A_j)}{r^2}\left(\phi''(r) - \frac{\phi'(r)}{r}\right)$ with
$r = \|P - A\|$. -/
theorem fderiv_fderiv_phsKernel_apply_deriv {d k : ℕ} (hk : 3 ≤ k)
    {P A : EuclideanSpace ℝ (Fin d)} (hPA : P ≠ A) (i j : Fin d) :
    fderiv ℝ (fderiv ℝ (fun z ↦ phsKernel k z A)) P
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      (if i = j then (1 : ℝ) else 0) * (deriv (phsProfile k) ‖P - A‖ / ‖P - A‖) +
        ((P - A) i * (P - A) j / ‖P - A‖ ^ 2) *
          (deriv (deriv (phsProfile k)) ‖P - A‖ -
            deriv (phsProfile k) ‖P - A‖ / ‖P - A‖) := by
  have hr : ‖P - A‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hPA)
  rw [fderiv_fderiv_phsKernel_apply hk hPA,
    deriv_deriv_phsProfile_sub_div_eq_polyharmonicSecondDiff hk hr,
    deriv_phsProfile_div_eq_polyharmonicDivR hk]

/-- Literal univariate-derivative form of the gradient identity (`elliptic4.tex` line 123):
$\nabla \phi_A(P) = \frac{\phi'(\|P - A\|)}{\|P - A\|} (P - A)$ for $k \ge 3$. -/
theorem gradient_phsKernel_deriv {d k : ℕ} (hk : 3 ≤ k)
    (P A : EuclideanSpace ℝ (Fin d)) :
    gradient (fun z ↦ phsKernel k z A) P =
      (deriv (phsProfile k) ‖P - A‖ / ‖P - A‖) • (P - A) := by
  rw [gradient_phsKernel hk, deriv_phsProfile_div_eq_polyharmonicDivR hk]

/-- Literal univariate-derivative form of the normal derivative identity (`elliptic4.tex` line 125):
$\partial_\nu \phi_A(P) = \langle P - A, \vec{\nu}(P) \rangle \frac{\phi'(\|P - A\|)}{\|P - A\|}$
for $k \ge 3$. -/
theorem normalDeriv_phsKernel_deriv {d k : ℕ} (hk : 3 ≤ k)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P A : EuclideanSpace ℝ (Fin d)) :
    normalDeriv ν (fun z ↦ phsKernel k z A) P =
      ⟪P - A, ν P⟫_ℝ * (deriv (phsProfile k) ‖P - A‖ / ‖P - A‖) := by
  rw [normalDeriv_phsKernel hk, deriv_phsProfile_div_eq_polyharmonicDivR hk]

/-! ### 3. Kansa Collocation Matrix $K_N$ and Reindexing Bridge -/

/-- Unsymmetric polyharmonic Kansa collocation matrix $K_N$ of size $(N_I + N_B) \times (N_I + N_B)$
with interior rows evaluated via `ellipticOp` at $P_0, \dots, P_{N_I - 1}$, boundary rows evaluated
via `boundaryOp` at $Q_0, \dots, Q_{N_B - 1}$, and columns corresponding to RBF centers
$A_0, \dots, A_{N_I + N_B - 1}$. -/
noncomputable def kansaMatrix {d N_I N_B : ℕ} (k : ℕ)
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P : Fin N_I → EuclideanSpace ℝ (Fin d))
    (Q : Fin N_B → EuclideanSpace ℝ (Fin d))
    (A : Fin (N_I + N_B) → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (N_I + N_B)) (Fin (N_I + N_B)) ℝ :=
  Matrix.of fun row col ↦
    Fin.addCases
      (fun h ↦ ellipticOp c b ρ (fun z ↦ phsKernel k z (A col)) (P h))
      (fun m ↦ boundaryOp Γ₁ Γ₂ ν (fun z ↦ phsKernel k z (A col)) (Q m))
      row

/-- Definitional formula for `kansaMatrix`. -/
theorem kansaMatrix_def {d N_I N_B : ℕ} (k : ℕ)
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P : Fin N_I → EuclideanSpace ℝ (Fin d))
    (Q : Fin N_B → EuclideanSpace ℝ (Fin d))
    (A : Fin (N_I + N_B) → EuclideanSpace ℝ (Fin d)) :
    kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q A =
      Matrix.of fun row col ↦
        Fin.addCases
          (fun h ↦ ellipticOp c b ρ (fun z ↦ phsKernel k z (A col)) (P h))
          (fun m ↦ boundaryOp Γ₁ Γ₂ ν (fun z ↦ phsKernel k z (A col)) (Q m))
          row :=
  rfl

/-- Interior row evaluation of `kansaMatrix`. -/
@[simp, grind =]
theorem kansaMatrix_apply_castAdd {d N_I N_B : ℕ} (k : ℕ)
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P : Fin N_I → EuclideanSpace ℝ (Fin d))
    (Q : Fin N_B → EuclideanSpace ℝ (Fin d))
    (A : Fin (N_I + N_B) → EuclideanSpace ℝ (Fin d))
    (h : Fin N_I) (col : Fin (N_I + N_B)) :
    kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q A (Fin.castAdd N_B h) col =
      ellipticOp c b ρ (fun z ↦ phsKernel k z (A col)) (P h) := by
  simp [kansaMatrix_def]

/-- Boundary row evaluation of `kansaMatrix`. -/
@[simp, grind =]
theorem kansaMatrix_apply_natAdd {d N_I N_B : ℕ} (k : ℕ)
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P : Fin N_I → EuclideanSpace ℝ (Fin d))
    (Q : Fin N_B → EuclideanSpace ℝ (Fin d))
    (A : Fin (N_I + N_B) → EuclideanSpace ℝ (Fin d))
    (m : Fin N_B) (col : Fin (N_I + N_B)) :
    kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q A (Fin.natAdd N_I m) col =
      boundaryOp Γ₁ Γ₂ ν (fun z ↦ phsKernel k z (A col)) (Q m) := by
  simp [kansaMatrix_def]

/-- Index equivalence splitting `Fin (N_I + N_B)` into interior indices `Fin N_I`, Dirichlet
boundary indices `{m : Fin N_B // Q m ∈ Γ₁}`, and remaining boundary indices
`{m : Fin N_B // Q m ∉ Γ₁}`. -/
def splitBoundaryEquiv {d N_I N_B : ℕ} (Γ₁ : Set (EuclideanSpace ℝ (Fin d)))
    (Q : Fin N_B → EuclideanSpace ℝ (Fin d))
    [DecidablePred (fun m : Fin N_B ↦ Q m ∈ Γ₁)] :
    Fin N_I ⊕ ({m : Fin N_B // Q m ∈ Γ₁} ⊕ {m : Fin N_B // Q m ∉ Γ₁}) ≃ Fin (N_I + N_B) :=
  (Equiv.sumCongr (Equiv.refl (Fin N_I))
    (Equiv.sumCompl (fun m : Fin N_B ↦ Q m ∈ Γ₁))).trans finSumFinEquiv

/-- Definitional formula for `splitBoundaryEquiv`. -/
theorem splitBoundaryEquiv_def {d N_I N_B : ℕ} (Γ₁ : Set (EuclideanSpace ℝ (Fin d)))
    (Q : Fin N_B → EuclideanSpace ℝ (Fin d))
    [DecidablePred (fun m : Fin N_B ↦ Q m ∈ Γ₁)] :
    splitBoundaryEquiv (N_I := N_I) Γ₁ Q =
      (Equiv.sumCongr (Equiv.refl (Fin N_I))
        (Equiv.sumCompl (fun m : Fin N_B ↦ Q m ∈ Γ₁))).trans finSumFinEquiv :=
  rfl

/-- Evaluation of `splitBoundaryEquiv` on an interior index. -/
@[simp, grind =]
theorem splitBoundaryEquiv_inl {d N_I N_B : ℕ} (Γ₁ : Set (EuclideanSpace ℝ (Fin d)))
    (Q : Fin N_B → EuclideanSpace ℝ (Fin d))
    [DecidablePred (fun m : Fin N_B ↦ Q m ∈ Γ₁)] (h : Fin N_I) :
    splitBoundaryEquiv (N_I := N_I) Γ₁ Q (Sum.inl h) = Fin.castAdd N_B h := by
  simp [splitBoundaryEquiv_def]

/-- Evaluation of `splitBoundaryEquiv` on a Dirichlet boundary index. -/
@[simp, grind =]
theorem splitBoundaryEquiv_inr_inl {d N_I N_B : ℕ} (Γ₁ : Set (EuclideanSpace ℝ (Fin d)))
    (Q : Fin N_B → EuclideanSpace ℝ (Fin d))
    [DecidablePred (fun m : Fin N_B ↦ Q m ∈ Γ₁)] (m : {m : Fin N_B // Q m ∈ Γ₁}) :
    splitBoundaryEquiv (N_I := N_I) Γ₁ Q (Sum.inr (Sum.inl m)) = Fin.natAdd N_I m.1 := by
  simp [splitBoundaryEquiv_def]

/-- Evaluation of `splitBoundaryEquiv` on a Neumann boundary index. -/
@[simp, grind =]
theorem splitBoundaryEquiv_inr_inr {d N_I N_B : ℕ} (Γ₁ : Set (EuclideanSpace ℝ (Fin d)))
    (Q : Fin N_B → EuclideanSpace ℝ (Fin d))
    [DecidablePred (fun m : Fin N_B ↦ Q m ∈ Γ₁)] (m : {m : Fin N_B // Q m ∉ Γ₁}) :
    splitBoundaryEquiv (N_I := N_I) Γ₁ Q (Sum.inr (Sum.inr m)) = Fin.natAdd N_I m.1 := by
  simp [splitBoundaryEquiv_def]

/-- Reindexing `kansaMatrix` by `(splitBoundaryEquiv Γ₁ Q).symm` identifies it with
`RadialBasis.polyharmonicKansaMatrix` when `Q` takes values in `frontier Ω` and `(Γ₁, Γ₂)`
partitions `frontier Ω`. -/
theorem kansaMatrix_reindex_splitBoundaryEquiv {d N_I N_B k : ℕ}
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Fin N_I → EuclideanSpace ℝ (Fin d)}
    {Q : Fin N_B → EuclideanSpace ℝ (Fin d)}
    {A : Fin (N_I + N_B) → EuclideanSpace ℝ (Fin d)}
    [DecidablePred (fun m : Fin N_B ↦ Q m ∈ Γ₁)]
    (hpart : IsBoundaryPartition Ω Γ₁ Γ₂)
    (hQ : ∀ m : Fin N_B, Q m ∈ frontier Ω) :
    (kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q A).reindex
        (splitBoundaryEquiv Γ₁ Q).symm (splitBoundaryEquiv Γ₁ Q).symm =
      RadialBasis.polyharmonicKansaMatrix d k c b ρ P
        (fun m ↦ Q m.1) (fun m ↦ Q m.1) (fun m ↦ ν (Q m.1))
        (A ∘ splitBoundaryEquiv Γ₁ Q) := by
  ext row col
  rw [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply]
  rcases row with h | m | m
  · simp only [splitBoundaryEquiv_inl, kansaMatrix_apply_castAdd,
      RadialBasis.polyharmonicKansaMatrix_apply_inl, Function.comp_apply]
    have hfun : (fun z ↦ phsKernel k z (A (splitBoundaryEquiv Γ₁ Q col))) =
        fun z ↦ RadialBasis.polyharmonicKernel k z (A (splitBoundaryEquiv Γ₁ Q col)) :=
      funext fun z ↦ phsKernel_def k z _
    rw [ellipticOp_def, hfun]
  · simp only [splitBoundaryEquiv_inr_inl, kansaMatrix_apply_natAdd,
      RadialBasis.polyharmonicKansaMatrix_apply_inr_inl, Function.comp_apply]
    rw [boundaryOp_of_mem_dirichlet hpart.2 _ _ m.2, phsKernel_def]
  · simp only [splitBoundaryEquiv_inr_inr, kansaMatrix_apply_natAdd,
      RadialBasis.polyharmonicKansaMatrix_apply_inr_inr, Function.comp_apply]
    have hQm2 : Q m.1 ∈ Γ₂ :=
      (mem_or_mem_of_mem_frontier hpart (hQ m.1)).resolve_left m.2
    rw [boundaryOp_of_mem_neumann hpart.2 _ _ hQm2, normalDeriv_def]
    have hfun : (fun z ↦ phsKernel k z (A (splitBoundaryEquiv Γ₁ Q col))) =
        fun z ↦ RadialBasis.polyharmonicKernel k z (A (splitBoundaryEquiv Γ₁ Q col)) :=
      funext fun z ↦ phsKernel_def k z _
    rw [hfun]

/-- Determinant equality between `kansaMatrix` and the reindexed
`RadialBasis.polyharmonicKansaMatrix`. -/
theorem det_kansaMatrix_eq_polyharmonicKansaMatrix {d N_I N_B k : ℕ}
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Fin N_I → EuclideanSpace ℝ (Fin d)}
    {Q : Fin N_B → EuclideanSpace ℝ (Fin d)}
    {A : Fin (N_I + N_B) → EuclideanSpace ℝ (Fin d)}
    [DecidablePred (fun m : Fin N_B ↦ Q m ∈ Γ₁)]
    (hpart : IsBoundaryPartition Ω Γ₁ Γ₂)
    (hQ : ∀ m : Fin N_B, Q m ∈ frontier Ω) :
    (kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q A).det =
      (RadialBasis.polyharmonicKansaMatrix d k c b ρ P
        (fun m ↦ Q m.1) (fun m ↦ Q m.1) (fun m ↦ ν (Q m.1))
        (A ∘ splitBoundaryEquiv Γ₁ Q)).det := by
  rw [← Matrix.det_reindex_self (splitBoundaryEquiv Γ₁ Q).symm
    (kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q A)]
  rw [kansaMatrix_reindex_splitBoundaryEquiv hpart hQ]

/-- Unit equivalence between `kansaMatrix` and the reindexed
`RadialBasis.polyharmonicKansaMatrix`. -/
theorem isUnit_kansaMatrix_iff_polyharmonicKansaMatrix {d N_I N_B k : ℕ}
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Fin N_I → EuclideanSpace ℝ (Fin d)}
    {Q : Fin N_B → EuclideanSpace ℝ (Fin d)}
    {A : Fin (N_I + N_B) → EuclideanSpace ℝ (Fin d)}
    [DecidablePred (fun m : Fin N_B ↦ Q m ∈ Γ₁)]
    (hpart : IsBoundaryPartition Ω Γ₁ Γ₂)
    (hQ : ∀ m : Fin N_B, Q m ∈ frontier Ω) :
    IsUnit (kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q A) ↔
      IsUnit (RadialBasis.polyharmonicKansaMatrix d k c b ρ P
        (fun m ↦ Q m.1) (fun m ↦ Q m.1) (fun m ↦ ν (Q m.1))
        (A ∘ splitBoundaryEquiv Γ₁ Q)) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
    det_kansaMatrix_eq_polyharmonicKansaMatrix hpart hQ]

/-- For an open set $\Omega$, injective interior nodes in $\Omega$ and injective boundary nodes in
$\partial \Omega$ remain jointly injective after splitting the boundary nodes along $\Gamma_1$. -/
theorem injective_splitBoundaryNodes {d N_I N_B : ℕ}
    {Ω Γ₁ : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {P : Fin N_I → EuclideanSpace ℝ (Fin d)}
    {Q : Fin N_B → EuclideanSpace ℝ (Fin d)}
    (hP_mem : ∀ h, P h ∈ Ω) (hQ_mem : ∀ m, Q m ∈ frontier Ω)
    (hP_inj : Function.Injective P) (hQ_inj : Function.Injective Q) :
    Function.Injective
      (Sum.elim P (Sum.elim (fun m : {m : Fin N_B // Q m ∈ Γ₁} ↦ Q m.1)
        (fun m : {m : Fin N_B // Q m ∉ Γ₁} ↦ Q m.1))) := by
  have hdisj : Disjoint Ω (frontier Ω) :=
    Set.disjoint_left.mpr fun _ hx hfr ↦ hfr.2 ((IsOpen.interior_eq hΩ).symm ▸ hx)
  rintro (h₁ | m₁ | m₁) (h₂ | m₂ | m₂) heq
  all_goals simp only [Sum.elim_inl, Sum.elim_inr] at heq
  · exact congrArg Sum.inl (hP_inj heq)
  · exact False.elim (Set.disjoint_left.mp hdisj (hP_mem h₁) (heq ▸ hQ_mem m₂.1))
  · exact False.elim (Set.disjoint_left.mp hdisj (hP_mem h₁) (heq ▸ hQ_mem m₂.1))
  · exact False.elim (Set.disjoint_right.mp hdisj (hQ_mem m₁.1) (heq ▸ hP_mem h₂))
  · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (hQ_inj heq))
  · exact False.elim (m₂.2 (hQ_inj heq ▸ m₁.2))
  · exact False.elim (Set.disjoint_right.mp hdisj (hQ_mem m₁.1) (heq ▸ hP_mem h₂))
  · exact False.elim (m₁.2 (hQ_inj heq.symm ▸ m₂.2))
  · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (hQ_inj heq))

end Papers.arxiv_2410_03279
