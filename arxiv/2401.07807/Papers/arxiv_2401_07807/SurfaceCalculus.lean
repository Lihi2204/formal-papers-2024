module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabian Heimann,
"A Higher Order Unfitted Space-Time Finite Element Method for Coupled Surface-Bulk problems",
arXiv:2401.07807 (v1), https://arxiv.org/abs/2401.07807 (DOI: 10.1007/978-3-031-86173-4_43).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2401_07807/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Topology

/-!
# Surface Differential Calculus and Space-Time Domains for Coupled Surface-Bulk Problems

Euclidean space-time domain geometry, spatial and tangential differential operators, and strong-form
convection-diffusion and adsorption-desorption coupling operators for coupled surface-bulk problems
on moving domains in $\mathbb{R}^d \times [0, T]$.

## Main declarations

- **Ambient Euclidean carrier and moving space-time domains**:
  `Papers.arxiv_2401_07807.EuclidSpace`,
  `Papers.arxiv_2401_07807.euclidVec2`,
  `Papers.arxiv_2401_07807.surfaceSlice`,
  `Papers.arxiv_2401_07807.spaceTimeSurface`,
  `Papers.arxiv_2401_07807.spaceTimeBulk`,
  `Papers.arxiv_2401_07807.IsMovingDomainPartition`, together with the concrete planar
  rectangle-disk witness `Papers.arxiv_2401_07807.fig1Rect`,
  `Papers.arxiv_2401_07807.fig1Disk`, `Papers.arxiv_2401_07807.fig1Bulk`, and
  `Papers.arxiv_2401_07807.isMovingDomainPartition_fig1`.
- **Spatial, temporal, and tangential differential operators**:
  `Papers.arxiv_2401_07807.atTime`,
  `Papers.arxiv_2401_07807.timePartial`,
  `Papers.arxiv_2401_07807.coordPartial`,
  `Papers.arxiv_2401_07807.spatialGrad`,
  `Papers.arxiv_2401_07807.spatialDiv`,
  `Papers.arxiv_2401_07807.spatialLaplacian`,
  `Papers.arxiv_2401_07807.IsUnitNormalVec`,
  `Papers.arxiv_2401_07807.levelSetUnitNormal`,
  `Papers.arxiv_2401_07807.surfaceProj`,
  `Papers.arxiv_2401_07807.surfaceProjMatrix`,
  `Papers.arxiv_2401_07807.surfaceGrad`,
  `Papers.arxiv_2401_07807.surfaceDiv`,
  `Papers.arxiv_2401_07807.laplaceBeltrami`, the matrix-trace identity
  `Papers.arxiv_2401_07807.surfaceDiv_eq_trace`, and the skew-symmetric rigid-rotation
  divergence vanishing theorems
  `Papers.arxiv_2401_07807.spatialDiv_rigidRotation_eq_zero` and
  `Papers.arxiv_2401_07807.surfaceDiv_rigidRotation_eq_zero`.
- **Strong-form PDE and coupling operators**:
  `Papers.arxiv_2401_07807.langmuirCoupling`,
  `Papers.arxiv_2401_07807.henryCoupling`,
  `Papers.arxiv_2401_07807.langmuirCoupling_eq_iff_div`,
  `Papers.arxiv_2401_07807.bulkConvDiffOp`,
  `Papers.arxiv_2401_07807.surfaceConvDiffOp`, and
  `Papers.arxiv_2401_07807.normalFlux`.

## Source correspondence

References to Fabian Heimann, *A Higher Order Unfitted Space-Time Finite Element Method for Coupled
Surface-Bulk problems*, arXiv:2401.07807v1:
- Section 2 (`\label{sec:model_prob}`, Equations (1)–(2), Figure 1 `\label{fig:dom_illu}`):
  `EuclidSpace`, `euclidVec2`, `surfaceSlice`, `spaceTimeSurface`, `spaceTimeSurface_eq_biUnion`,
  `spaceTimeBulk`, `spaceTimeBulk_eq_biUnion`, `IsMovingDomainPartition`, `fig1Rect`, `fig1Disk`,
  `fig1Bulk`, `closedBall_fig1_subset_fig1Rect`, `frontier_fig1Disk`,
  `isMovingDomainPartition_fig1`.
- Section 2 (`\label{sec:model_prob}`, Equations (3)–(4)):
  `atTime`, `timePartial`, `coordPartial`, `spatialGrad`,
  `DifferentiableAt.inner_spatialGrad_eq_fderiv`, `spatialDiv`, `spatialLaplacian`,
  `IsUnitNormalVec`, `levelSetUnitNormal`, `surfaceProj`, `surfaceProjMatrix`, `surfaceGrad`,
  `surfaceDiv`, `surfaceDiv_eq_trace`, `laplaceBeltrami`.
- Section 2 & Section 4 (`\label{strongformproblem}`, Equation (5), Henry
  and Langmuir coupling models, and rigid-rotation velocity divergence):
  `spatialDiv_rigidRotation_eq_zero`, `surfaceDiv_rigidRotation_eq_zero`, `langmuirCoupling`,
  `henryCoupling`, `langmuirCoupling_zero`, `langmuirCoupling_eq_iff_div`, `bulkConvDiffOp`,
  `surfaceConvDiffOp`, `normalFlux`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_07807

open InnerProductSpace Matrix

/-! ### Ambient Euclidean Carrier and Planar Vector Helpers -/

/-- The $d$-dimensional Euclidean space $\mathbb{R}^d$ equipped with the standard $\ell^2$ inner
product and norm. -/
abbrev EuclidSpace (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Planar Euclidean vector $(x, y) \in \mathbb{R}^2$. -/
def euclidVec2 (x y : ℝ) : EuclidSpace 2 := WithLp.toLp 2 ![x, y]

/-- Definitional unfolding of `euclidVec2`. -/
theorem euclidVec2_def (x y : ℝ) : euclidVec2 x y = WithLp.toLp 2 ![x, y] := rfl

@[simp, grind =] theorem euclidVec2_apply_zero (x y : ℝ) : euclidVec2 x y 0 = x := rfl

@[simp, grind =] theorem euclidVec2_apply_one (x y : ℝ) : euclidVec2 x y 1 = y := rfl

@[simp, grind =] theorem ofLp_euclidVec2_zero (x y : ℝ) : (euclidVec2 x y).ofLp 0 = x := rfl

@[simp, grind =] theorem ofLp_euclidVec2_one (x y : ℝ) : (euclidVec2 x y).ofLp 1 = y := rfl

/-- Every planar vector in `EuclidSpace 2` equals `euclidVec2` of its two coordinates. -/
theorem eq_euclidVec2 (p : EuclidSpace 2) : p = euclidVec2 (p 0) (p 1) := by
  ext i; fin_cases i <;> rfl

@[simp, grind =] theorem euclidVec2_eq_iff (x₁ y₁ x₂ y₂ : ℝ) :
    euclidVec2 x₁ y₁ = euclidVec2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨congrArg (fun v : EuclidSpace 2 ↦ v 0) h,
    congrArg (fun v : EuclidSpace 2 ↦ v 1) h⟩, fun ⟨h₁, h₂⟩ ↦ by subst h₁ h₂; rfl⟩

@[simp, grind =] theorem euclidVec2_zero : euclidVec2 0 0 = 0 := by
  ext i; fin_cases i <;> rfl

@[simp, grind =] theorem euclidVec2_add (x₁ y₁ x₂ y₂ : ℝ) :
    euclidVec2 x₁ y₁ + euclidVec2 x₂ y₂ = euclidVec2 (x₁ + x₂) (y₁ + y₂) := by
  ext i; fin_cases i <;> rfl

@[simp, grind =] theorem euclidVec2_neg (x y : ℝ) : -euclidVec2 x y = euclidVec2 (-x) (-y) := by
  ext i; fin_cases i <;> rfl

@[simp, grind =] theorem euclidVec2_sub (x₁ y₁ x₂ y₂ : ℝ) :
    euclidVec2 x₁ y₁ - euclidVec2 x₂ y₂ = euclidVec2 (x₁ - x₂) (y₁ - y₂) := by
  ext i; fin_cases i <;> rfl

@[simp, grind =] theorem euclidVec2_smul (c x y : ℝ) :
    c • euclidVec2 x y = euclidVec2 (c * x) (c * y) := by
  ext i; fin_cases i <;> rfl

@[simp, grind =] theorem inner_euclidVec2 (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪euclidVec2 x₁ y₁, euclidVec2 x₂ y₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

@[simp, grind =] theorem norm_euclidVec2_sq (x y : ℝ) : ‖euclidVec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euclidVec2]; ring

/-- Squared Euclidean norm of a planar vector in terms of its two coordinates. -/
theorem norm_sq_eq_add_sq_fin2 (p : EuclidSpace 2) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  conv_lhs => rw [eq_euclidVec2 p]
  exact norm_euclidVec2_sq (p 0) (p 1)

@[simp, grind =] theorem single_zero_euclidSpace2 :
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = euclidVec2 1 0 := by
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

@[simp, grind =] theorem single_one_euclidSpace2 :
    EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = euclidVec2 0 1 := by
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

/-! ### Moving Space-Time Domains and Concrete Figure 1 Partition Witness -/

/-- Instantaneous interface $\Gamma(t) = \partial \Omega_2(t)$ of a moving interior domain
$\Omega_2(t) \subseteq \mathbb{R}^d$. -/
def surfaceSlice {d : ℕ} (Ω₂ : ℝ → Set (EuclidSpace d)) (t : ℝ) : Set (EuclidSpace d) :=
  frontier (Ω₂ t)

/-- Definitional unfolding of `surfaceSlice`. -/
theorem surfaceSlice_def {d : ℕ} (Ω₂ : ℝ → Set (EuclidSpace d)) (t : ℝ) :
    surfaceSlice Ω₂ t = frontier (Ω₂ t) := rfl

@[simp, grind =]
theorem mem_surfaceSlice_iff {d : ℕ} (Ω₂ : ℝ → Set (EuclidSpace d)) (t : ℝ) (x : EuclidSpace d) :
    x ∈ surfaceSlice Ω₂ t ↔ x ∈ frontier (Ω₂ t) := Iff.rfl

/-- Space-time interface $\Gamma = \bigcup_{t \in [0, T]} \partial \Omega_2(t) \times \{t\}$. -/
def spaceTimeSurface {d : ℕ} (Ω₂ : ℝ → Set (EuclidSpace d)) (T : ℝ) : Set (EuclidSpace d × ℝ) :=
  {p | p.2 ∈ Set.Icc 0 T ∧ p.1 ∈ frontier (Ω₂ p.2)}

/-- Definitional unfolding of `spaceTimeSurface`. -/
theorem spaceTimeSurface_def {d : ℕ} (Ω₂ : ℝ → Set (EuclidSpace d)) (T : ℝ) :
    spaceTimeSurface Ω₂ T = {p | p.2 ∈ Set.Icc 0 T ∧ p.1 ∈ frontier (Ω₂ p.2)} := rfl

@[simp, grind =]
theorem mem_spaceTimeSurface_iff {d : ℕ} (Ω₂ : ℝ → Set (EuclidSpace d)) (T : ℝ)
    (p : EuclidSpace d × ℝ) :
    p ∈ spaceTimeSurface Ω₂ T ↔ p.2 ∈ Set.Icc 0 T ∧ p.1 ∈ frontier (Ω₂ p.2) := Iff.rfl

/-- Fiberwise union characterization
$\Gamma = \bigcup_{t \in [0, T]} \Gamma(t) \times \{t\}$ of the moving space-time interface. -/
theorem spaceTimeSurface_eq_biUnion {d : ℕ} (Ω₂ : ℝ → Set (EuclidSpace d)) (T : ℝ) :
    spaceTimeSurface Ω₂ T = ⋃ t ∈ Set.Icc 0 T, surfaceSlice Ω₂ t ×ˢ ({t} : Set ℝ) := by
  ext ⟨x, t⟩
  simp [and_comm]

/-- Space-time bulk domain $Q = \bigcup_{t \in [0, T]} \Omega(t) \times \{t\}$. -/
def spaceTimeBulk {d : ℕ} (Ω : ℝ → Set (EuclidSpace d)) (T : ℝ) : Set (EuclidSpace d × ℝ) :=
  {p | p.2 ∈ Set.Icc 0 T ∧ p.1 ∈ Ω p.2}

/-- Definitional unfolding of `spaceTimeBulk`. -/
theorem spaceTimeBulk_def {d : ℕ} (Ω : ℝ → Set (EuclidSpace d)) (T : ℝ) :
    spaceTimeBulk Ω T = {p | p.2 ∈ Set.Icc 0 T ∧ p.1 ∈ Ω p.2} := rfl

@[simp, grind =]
theorem mem_spaceTimeBulk_iff {d : ℕ} (Ω : ℝ → Set (EuclidSpace d)) (T : ℝ)
    (p : EuclidSpace d × ℝ) :
    p ∈ spaceTimeBulk Ω T ↔ p.2 ∈ Set.Icc 0 T ∧ p.1 ∈ Ω p.2 := Iff.rfl

/-- Fiberwise union characterization
$Q = \bigcup_{t \in [0, T]} \Omega(t) \times \{t\}$ of the moving space-time bulk domain. -/
theorem spaceTimeBulk_eq_biUnion {d : ℕ} (Ω : ℝ → Set (EuclidSpace d)) (T : ℝ) :
    spaceTimeBulk Ω T = ⋃ t ∈ Set.Icc 0 T, Ω t ×ˢ ({t} : Set ℝ) := by
  ext ⟨x, t⟩
  simp [and_comm]

/-- Time-dependent decomposition of a fixed connected background domain $\tilde{\Omega}$ into a
surrounding bulk domain $\Omega_1(t)$ and an interior domain $\Omega_2(t)$ over $[0, T]$. -/
def IsMovingDomainPartition {d : ℕ} (Ωtilde : Set (EuclidSpace d))
    (Ω₁ Ω₂ : ℝ → Set (EuclidSpace d)) (T : ℝ) : Prop :=
  0 < T ∧ IsConnected Ωtilde ∧
    ∀ t ∈ Set.Icc 0 T, Disjoint (Ω₁ t) (Ω₂ t) ∧
      Ω₁ t ∪ closure (Ω₂ t) = Ωtilde ∧ closure (Ω₂ t) ⊆ Ωtilde

/-- Definitional unfolding of `IsMovingDomainPartition`. -/
theorem isMovingDomainPartition_def {d : ℕ} (Ωtilde : Set (EuclidSpace d))
    (Ω₁ Ω₂ : ℝ → Set (EuclidSpace d)) (T : ℝ) :
    IsMovingDomainPartition Ωtilde Ω₁ Ω₂ T =
      (0 < T ∧ IsConnected Ωtilde ∧
        ∀ t ∈ Set.Icc 0 T, Disjoint (Ω₁ t) (Ω₂ t) ∧
          Ω₁ t ∪ closure (Ω₂ t) = Ωtilde ∧ closure (Ω₂ t) ⊆ Ωtilde) := rfl

@[simp, grind =]
theorem isMovingDomainPartition_iff {d : ℕ} (Ωtilde : Set (EuclidSpace d))
    (Ω₁ Ω₂ : ℝ → Set (EuclidSpace d)) (T : ℝ) :
    IsMovingDomainPartition Ωtilde Ω₁ Ω₂ T ↔
      0 < T ∧ IsConnected Ωtilde ∧
        ∀ t ∈ Set.Icc 0 T, Disjoint (Ω₁ t) (Ω₂ t) ∧
          Ω₁ t ∪ closure (Ω₂ t) = Ωtilde ∧ closure (Ω₂ t) ⊆ Ωtilde := Iff.rfl

/-- Positivity of the final time $T$ in a moving domain partition. -/
theorem IsMovingDomainPartition.pos {d : ℕ} {Ωtilde : Set (EuclidSpace d)}
    {Ω₁ Ω₂ : ℝ → Set (EuclidSpace d)} {T : ℝ}
    (h : IsMovingDomainPartition Ωtilde Ω₁ Ω₂ T) : 0 < T := h.1

/-- Connectedness of the background domain $\tilde{\Omega}$ in a moving domain partition. -/
theorem IsMovingDomainPartition.isConnected {d : ℕ} {Ωtilde : Set (EuclidSpace d)}
    {Ω₁ Ω₂ : ℝ → Set (EuclidSpace d)} {T : ℝ}
    (h : IsMovingDomainPartition Ωtilde Ω₁ Ω₂ T) : IsConnected Ωtilde := h.2.1

/-- Instantaneous bulk-inclusion disjointness in a moving domain partition. -/
theorem IsMovingDomainPartition.disjoint {d : ℕ} {Ωtilde : Set (EuclidSpace d)}
    {Ω₁ Ω₂ : ℝ → Set (EuclidSpace d)} {T t : ℝ}
    (h : IsMovingDomainPartition Ωtilde Ω₁ Ω₂ T) (ht : t ∈ Set.Icc 0 T) :
    Disjoint (Ω₁ t) (Ω₂ t) := (h.2.2 t ht).1

/-- Instantaneous union $\Omega_1(t) \cup \overline{\Omega_2(t)} = \tilde{\Omega}$ in a moving
domain partition. -/
theorem IsMovingDomainPartition.union_closure_eq {d : ℕ} {Ωtilde : Set (EuclidSpace d)}
    {Ω₁ Ω₂ : ℝ → Set (EuclidSpace d)} {T t : ℝ}
    (h : IsMovingDomainPartition Ωtilde Ω₁ Ω₂ T) (ht : t ∈ Set.Icc 0 T) :
    Ω₁ t ∪ closure (Ω₂ t) = Ωtilde := (h.2.2 t ht).2.1

/-- Containment $\Omega_1(t) \subseteq \tilde{\Omega}$ of each bulk slice in a moving domain
partition. -/
theorem IsMovingDomainPartition.bulk_subset {d : ℕ} {Ωtilde : Set (EuclidSpace d)}
    {Ω₁ Ω₂ : ℝ → Set (EuclidSpace d)} {T t : ℝ}
    (h : IsMovingDomainPartition Ωtilde Ω₁ Ω₂ T) (ht : t ∈ Set.Icc 0 T) :
    Ω₁ t ⊆ Ωtilde := by
  rw [← h.union_closure_eq ht]
  exact Set.subset_union_left

/-- Containment $\Gamma(t) \subseteq \tilde{\Omega}$ of each interface slice in a moving domain
partition. -/
theorem IsMovingDomainPartition.surfaceSlice_subset {d : ℕ} {Ωtilde : Set (EuclidSpace d)}
    {Ω₁ Ω₂ : ℝ → Set (EuclidSpace d)} {T t : ℝ}
    (h : IsMovingDomainPartition Ωtilde Ω₁ Ω₂ T) (ht : t ∈ Set.Icc 0 T) :
    surfaceSlice Ω₂ t ⊆ Ωtilde :=
  frontier_subset_closure.trans (h.2.2 t ht).2.2

/-- Planar rectangular background domain $[0, 4] \times [0, 5] \subseteq \mathbb{R}^2$. -/
def fig1Rect : Set (EuclidSpace 2) := {x | x 0 ∈ Set.Icc 0 4 ∧ x 1 ∈ Set.Icc 0 5}

/-- Definitional unfolding of `fig1Rect`. -/
theorem fig1Rect_def : fig1Rect = {x | x 0 ∈ Set.Icc 0 4 ∧ x 1 ∈ Set.Icc 0 5} := rfl

@[simp, grind =]
theorem mem_fig1Rect_iff (x : EuclidSpace 2) :
    x ∈ fig1Rect ↔ x 0 ∈ Set.Icc 0 4 ∧ x 1 ∈ Set.Icc 0 5 := Iff.rfl

/-- Planar open unit disk centered at $(2, 2) \in \mathbb{R}^2$. -/
noncomputable def fig1Disk : Set (EuclidSpace 2) := Metric.ball (euclidVec2 2 2) 1

/-- Definitional unfolding of `fig1Disk`. -/
theorem fig1Disk_def : fig1Disk = Metric.ball (euclidVec2 2 2) 1 := rfl

@[simp, grind =]
theorem mem_fig1Disk_iff (x : EuclidSpace 2) :
    x ∈ fig1Disk ↔ x ∈ Metric.ball (euclidVec2 2 2) 1 := Iff.rfl

/-- Planar surrounding bulk domain $[0, 4] \times [0, 5] \setminus \overline{B}((2, 2), 1)$. -/
noncomputable def fig1Bulk : Set (EuclidSpace 2) :=
  fig1Rect \ Metric.closedBall (euclidVec2 2 2) 1

/-- Definitional unfolding of `fig1Bulk`. -/
theorem fig1Bulk_def : fig1Bulk = fig1Rect \ Metric.closedBall (euclidVec2 2 2) 1 := rfl

@[simp, grind =]
theorem mem_fig1Bulk_iff (x : EuclidSpace 2) :
    x ∈ fig1Bulk ↔ x ∈ fig1Rect ∧ x ∉ Metric.closedBall (euclidVec2 2 2) 1 := Iff.rfl

/-- The closed unit disk centered at $(2, 2)$ lies inside the rectangle $[0, 4] \times [0, 5]$. -/
theorem closedBall_fig1_subset_fig1Rect : Metric.closedBall (euclidVec2 2 2) 1 ⊆ fig1Rect := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have hsq : (x 0 - 2) ^ 2 + (x 1 - 2) ^ 2 ≤ 1 := by
    have hn : ‖x - euclidVec2 2 2‖ ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hx 2
    have heq : ‖x - euclidVec2 2 2‖ ^ 2 = (x 0 - 2) ^ 2 + (x 1 - 2) ^ 2 := by
      rw [norm_sq_eq_add_sq_fin2]
      simp
    linarith
  rw [mem_fig1Rect_iff, Set.mem_Icc, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg (x 0 - 2), sq_nonneg (x 1 - 2)]

/-- The boundary of `fig1Disk` is the unit circle centered at $(2, 2)$. -/
theorem frontier_fig1Disk : frontier fig1Disk = Metric.sphere (euclidVec2 2 2) 1 :=
  frontier_ball (euclidVec2 2 2) one_ne_zero

/-- Convexity of the planar rectangle `fig1Rect`. -/
theorem convex_fig1Rect : Convex ℝ fig1Rect := by
  intro x hx y hy a b ha hb hab
  rw [mem_fig1Rect_iff, Set.mem_Icc, Set.mem_Icc] at hx hy ⊢
  have h0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp
  have h1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := by simp
  rw [h0, h1]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

/-- Connectedness of the planar rectangle `fig1Rect`. -/
theorem isConnected_fig1Rect : IsConnected fig1Rect := by
  refine convex_fig1Rect.isConnected ⟨euclidVec2 2 2, ?_⟩
  simp only [mem_fig1Rect_iff, euclidVec2_apply_zero, euclidVec2_apply_one, Set.mem_Icc]
  norm_num

/-- The stationary planar rectangle-disk configuration forms a valid moving domain partition over
$[0, 1]$. -/
theorem isMovingDomainPartition_fig1 :
    IsMovingDomainPartition fig1Rect (fun _ ↦ fig1Bulk) (fun _ ↦ fig1Disk) 1 := by
  refine ⟨by norm_num, isConnected_fig1Rect, fun _ _ ↦ ?_⟩
  have hcl : closure fig1Disk = Metric.closedBall (euclidVec2 2 2) 1 :=
    closure_ball (euclidVec2 2 2) one_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hx hxd
    exact hx.2 (Metric.ball_subset_closedBall hxd)
  · rw [hcl, fig1Bulk_def]
    exact Set.sdiff_union_of_subset closedBall_fig1_subset_fig1Rect
  · rw [hcl]
    exact closedBall_fig1_subset_fig1Rect

/-! ### Spatial, Temporal, and Tangential Differential Operators -/

/-- Spatial slice $x \mapsto u(x, t)$ of a space-time field $u$ at time $t$. -/
def atTime {d : ℕ} {α : Type*} (u : EuclidSpace d × ℝ → α) (t : ℝ) (x : EuclidSpace d) : α :=
  u (x, t)

/-- Definitional unfolding of `atTime`. -/
theorem atTime_def {d : ℕ} {α : Type*} (u : EuclidSpace d × ℝ → α) (t : ℝ) (x : EuclidSpace d) :
    atTime u t x = u (x, t) := rfl

@[simp, grind =]
theorem atTime_apply {d : ℕ} {α : Type*} (u : EuclidSpace d × ℝ → α) (t : ℝ) (x : EuclidSpace d) :
    atTime u t x = u (x, t) := rfl

/-- Partial time derivative $\partial_t u(x, t)$ of a scalar space-time field at $p = (x, t)$. -/
noncomputable def timePartial {d : ℕ} (u : EuclidSpace d × ℝ → ℝ) (p : EuclidSpace d × ℝ) : ℝ :=
  deriv (fun s : ℝ ↦ u (p.1, s)) p.2

/-- Definitional unfolding of `timePartial`. -/
theorem timePartial_def {d : ℕ} (u : EuclidSpace d × ℝ → ℝ) (p : EuclidSpace d × ℝ) :
    timePartial u p = deriv (fun s : ℝ ↦ u (p.1, s)) p.2 := rfl

@[simp]
theorem timePartial_const {d : ℕ} (c : ℝ) (p : EuclidSpace d × ℝ) :
    timePartial (fun _ ↦ c) p = 0 :=
  deriv_const p.2 c

@[simp]
theorem timePartial_zero {d : ℕ} (p : EuclidSpace d × ℝ) :
    timePartial (0 : EuclidSpace d × ℝ → ℝ) p = 0 :=
  deriv_const p.2 0

/-- Evaluation of `timePartial` from a `HasDerivAt` witness in the temporal coordinate. -/
theorem HasDerivAt.timePartial_eq {d : ℕ} {u : EuclidSpace d × ℝ → ℝ} {p : EuclidSpace d × ℝ}
    {c : ℝ} (h : HasDerivAt (fun s : ℝ ↦ u (p.1, s)) c p.2) :
    timePartial u p = c :=
  h.deriv

/-- Negation equivariance of `timePartial`. -/
theorem timePartial_neg {d : ℕ} (u : EuclidSpace d × ℝ → ℝ) (p : EuclidSpace d × ℝ) :
    timePartial (fun q ↦ -u q) p = -timePartial u p :=
  deriv.fun_neg

/-- Scalar homogeneity of `timePartial`. -/
theorem timePartial_const_mul {d : ℕ} (c : ℝ) (u : EuclidSpace d × ℝ → ℝ)
    (p : EuclidSpace d × ℝ) :
    timePartial (fun q ↦ c * u q) p = c * timePartial u p := by
  rw [timePartial_def, deriv_const_mul_field, timePartial_def]

/-- Additivity of `timePartial` for temporally differentiable fields. -/
theorem timePartial_add {d : ℕ} {u v : EuclidSpace d × ℝ → ℝ} {p : EuclidSpace d × ℝ}
    (hu : DifferentiableAt ℝ (fun s ↦ u (p.1, s)) p.2)
    (hv : DifferentiableAt ℝ (fun s ↦ v (p.1, s)) p.2) :
    timePartial (fun q ↦ u q + v q) p = timePartial u p + timePartial v p :=
  deriv_add hu hv

/-- Subtractivity of `timePartial` for temporally differentiable fields. -/
theorem timePartial_sub {d : ℕ} {u v : EuclidSpace d × ℝ → ℝ} {p : EuclidSpace d × ℝ}
    (hu : DifferentiableAt ℝ (fun s ↦ u (p.1, s)) p.2)
    (hv : DifferentiableAt ℝ (fun s ↦ v (p.1, s)) p.2) :
    timePartial (fun q ↦ u q - v q) p = timePartial u p - timePartial v p :=
  deriv_sub hu hv

/-- Leibniz product rule for `timePartial` on temporally differentiable fields. -/
theorem timePartial_mul {d : ℕ} {u v : EuclidSpace d × ℝ → ℝ} {p : EuclidSpace d × ℝ}
    (hu : DifferentiableAt ℝ (fun s ↦ u (p.1, s)) p.2)
    (hv : DifferentiableAt ℝ (fun s ↦ v (p.1, s)) p.2) :
    timePartial (fun q ↦ u q * v q) p =
      timePartial u p * v p + u p * timePartial v p :=
  deriv_mul hu hv

/-- Coordinate partial derivative $\partial_{x_i} \varphi(x)$ along the $i$-th standard basis
vector of $\mathbb{R}^d$. -/
noncomputable def coordPartial {d : ℕ} (i : Fin d) (φ : EuclidSpace d → ℝ) (x : EuclidSpace d) :
    ℝ :=
  deriv (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single i (1 : ℝ))) 0

/-- Definitional unfolding of `coordPartial`. -/
theorem coordPartial_def {d : ℕ} (i : Fin d) (φ : EuclidSpace d → ℝ) (x : EuclidSpace d) :
    coordPartial i φ x = deriv (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single i (1 : ℝ))) 0 := rfl

@[simp]
theorem coordPartial_const {d : ℕ} (i : Fin d) (c : ℝ) (x : EuclidSpace d) :
    coordPartial i (fun _ ↦ c) x = 0 :=
  deriv_const 0 c

@[simp]
theorem coordPartial_zero {d : ℕ} (i : Fin d) (x : EuclidSpace d) :
    coordPartial i (0 : EuclidSpace d → ℝ) x = 0 :=
  deriv_const 0 0

/-- Evaluation of `coordPartial` from a `HasDerivAt` witness along the $i$-th coordinate line. -/
theorem HasDerivAt.coordPartial_eq {d : ℕ} {i : Fin d} {φ : EuclidSpace d → ℝ}
    {x : EuclidSpace d} {c : ℝ}
    (h : HasDerivAt (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single i (1 : ℝ))) c 0) :
    coordPartial i φ x = c :=
  h.deriv

/-- Negation equivariance of `coordPartial`. -/
theorem coordPartial_neg {d : ℕ} (i : Fin d) (φ : EuclidSpace d → ℝ) (x : EuclidSpace d) :
    coordPartial i (fun y ↦ -φ y) x = -coordPartial i φ x :=
  deriv.fun_neg

/-- Scalar homogeneity of `coordPartial`. -/
theorem coordPartial_const_mul {d : ℕ} (i : Fin d) (c : ℝ) (φ : EuclidSpace d → ℝ)
    (x : EuclidSpace d) :
    coordPartial i (fun y ↦ c * φ y) x = c * coordPartial i φ x := by
  rw [coordPartial_def, deriv_const_mul_field, coordPartial_def]

private lemma hasDerivAt_coordRay {d : ℕ} (x : EuclidSpace d) (i : Fin d) :
    HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
    (EuclideanSpace.single i (1 : ℝ))).const_add x

/-- Along a Fréchet-differentiable point $x$, the $i$-th coordinate slice has derivative
$D\varphi(x)(e_i)$ at $0$. -/
theorem DifferentiableAt.hasDerivAt_coordSlice {d : ℕ} {φ : EuclidSpace d → ℝ}
    {x : EuclidSpace d} (hφ : DifferentiableAt ℝ φ x) (i : Fin d) :
    HasDerivAt (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single i (1 : ℝ)))
      (fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) 0 := by
  have hx : x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ) = x := by simp
  have hf : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) :=
    hx.symm ▸ hφ.hasFDerivAt
  exact hf.comp_hasDerivAt 0 (hasDerivAt_coordRay x i)

/-- At a Fréchet-differentiable point $x$, the $i$-th coordinate partial derivative equals the
Fréchet derivative evaluated on the $i$-th standard basis vector. -/
theorem DifferentiableAt.coordPartial_eq_fderiv {d : ℕ} {φ : EuclidSpace d → ℝ}
    {x : EuclidSpace d} (hφ : DifferentiableAt ℝ φ x) (i : Fin d) :
    coordPartial i φ x = fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) :=
  HasDerivAt.coordPartial_eq (DifferentiableAt.hasDerivAt_coordSlice hφ i)

/-- Additivity of `coordPartial` for Fréchet-differentiable scalar fields. -/
theorem coordPartial_add {d : ℕ} (i : Fin d) {φ ψ : EuclidSpace d → ℝ} {x : EuclidSpace d}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    coordPartial i (fun y ↦ φ y + ψ y) x = coordPartial i φ x + coordPartial i ψ x := by
  rw [DifferentiableAt.coordPartial_eq_fderiv hφ i, DifferentiableAt.coordPartial_eq_fderiv hψ i]
  exact HasDerivAt.coordPartial_eq ((DifferentiableAt.hasDerivAt_coordSlice hφ i).add
    (DifferentiableAt.hasDerivAt_coordSlice hψ i))

/-- Subtractivity of `coordPartial` for Fréchet-differentiable scalar fields. -/
theorem coordPartial_sub {d : ℕ} (i : Fin d) {φ ψ : EuclidSpace d → ℝ} {x : EuclidSpace d}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    coordPartial i (fun y ↦ φ y - ψ y) x = coordPartial i φ x - coordPartial i ψ x := by
  rw [DifferentiableAt.coordPartial_eq_fderiv hφ i, DifferentiableAt.coordPartial_eq_fderiv hψ i]
  exact HasDerivAt.coordPartial_eq ((DifferentiableAt.hasDerivAt_coordSlice hφ i).sub
    (DifferentiableAt.hasDerivAt_coordSlice hψ i))

/-- Leibniz product rule for `coordPartial` on Fréchet-differentiable scalar fields. -/
theorem coordPartial_mul {d : ℕ} (i : Fin d) {φ ψ : EuclidSpace d → ℝ} {x : EuclidSpace d}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    coordPartial i (fun y ↦ φ y * ψ y) x =
      coordPartial i φ x * ψ x + φ x * coordPartial i ψ x := by
  have hmul := (DifferentiableAt.hasDerivAt_coordSlice hφ i).mul
    (DifferentiableAt.hasDerivAt_coordSlice hψ i)
  simp only [zero_smul, add_zero] at hmul
  rw [← DifferentiableAt.coordPartial_eq_fderiv hφ i,
    ← DifferentiableAt.coordPartial_eq_fderiv hψ i] at hmul
  exact HasDerivAt.coordPartial_eq hmul

/-- Euclidean spatial gradient $\nabla \varphi(x) \in \mathbb{R}^d$ with components
$(\nabla \varphi(x))_i = \partial_{x_i} \varphi(x)$. -/
noncomputable def spatialGrad {d : ℕ} (φ : EuclidSpace d → ℝ) (x : EuclidSpace d) :
    EuclidSpace d :=
  WithLp.toLp 2 (fun i : Fin d ↦ coordPartial i φ x)

/-- Definitional unfolding of `spatialGrad`. -/
theorem spatialGrad_def {d : ℕ} (φ : EuclidSpace d → ℝ) (x : EuclidSpace d) :
    spatialGrad φ x = WithLp.toLp 2 (fun i : Fin d ↦ coordPartial i φ x) := rfl

@[simp, grind =]
theorem spatialGrad_apply {d : ℕ} (φ : EuclidSpace d → ℝ) (x : EuclidSpace d) (i : Fin d) :
    spatialGrad φ x i = coordPartial i φ x := rfl

@[simp, grind =]
theorem ofLp_spatialGrad {d : ℕ} (φ : EuclidSpace d → ℝ) (x : EuclidSpace d) (i : Fin d) :
    (spatialGrad φ x).ofLp i = coordPartial i φ x := rfl

@[simp]
theorem spatialGrad_const {d : ℕ} (c : ℝ) (x : EuclidSpace d) :
    spatialGrad (fun _ ↦ c) x = 0 := by
  ext i
  simp

@[simp]
theorem spatialGrad_zero {d : ℕ} (x : EuclidSpace d) :
    spatialGrad (0 : EuclidSpace d → ℝ) x = 0 := by
  ext i
  simp

/-- Negation equivariance of `spatialGrad`. -/
theorem spatialGrad_neg {d : ℕ} (φ : EuclidSpace d → ℝ) (x : EuclidSpace d) :
    spatialGrad (fun y ↦ -φ y) x = -spatialGrad φ x := by
  ext i
  exact coordPartial_neg i φ x

/-- Scalar homogeneity of `spatialGrad`. -/
theorem spatialGrad_const_mul {d : ℕ} (c : ℝ) (φ : EuclidSpace d → ℝ) (x : EuclidSpace d) :
    spatialGrad (fun y ↦ c * φ y) x = c • spatialGrad φ x := by
  ext i
  exact coordPartial_const_mul i c φ x

/-- Additivity of `spatialGrad` at a common Fréchet-differentiable point. -/
theorem spatialGrad_add {d : ℕ} {φ ψ : EuclidSpace d → ℝ} {x : EuclidSpace d}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    spatialGrad (fun y ↦ φ y + ψ y) x = spatialGrad φ x + spatialGrad ψ x := by
  ext i
  exact coordPartial_add i hφ hψ

/-- Subtractivity of `spatialGrad` at a common Fréchet-differentiable point. -/
theorem spatialGrad_sub {d : ℕ} {φ ψ : EuclidSpace d → ℝ} {x : EuclidSpace d}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    spatialGrad (fun y ↦ φ y - ψ y) x = spatialGrad φ x - spatialGrad ψ x := by
  ext i
  exact coordPartial_sub i hφ hψ

/-- Leibniz product rule for `spatialGrad` at a common Fréchet-differentiable point. -/
theorem spatialGrad_mul {d : ℕ} {φ ψ : EuclidSpace d → ℝ} {x : EuclidSpace d}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    spatialGrad (fun y ↦ φ y * ψ y) x = φ x • spatialGrad ψ x + ψ x • spatialGrad φ x := by
  ext i
  simp only [spatialGrad_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [coordPartial_mul i hφ hψ]
  ring

/-- Riesz representation of the Fréchet derivative: for a Fréchet-differentiable scalar field
$\varphi$ at $x$, $\langle \nabla \varphi(x), v \rangle = D\varphi(x)(v)$. -/
theorem DifferentiableAt.inner_spatialGrad_eq_fderiv {d : ℕ} {φ : EuclidSpace d → ℝ}
    {x : EuclidSpace d} (hφ : DifferentiableAt ℝ φ x) (v : EuclidSpace d) :
    ⟪spatialGrad φ x, v⟫_ℝ = fderiv ℝ φ x v := by
  have hv : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, ofLp_spatialGrad, DifferentiableAt.coordPartial_eq_fderiv hφ i]
  simp [RCLike.inner_apply]

/-- Symmetric Riesz directional derivative identity $\langle v, \nabla \varphi(x) \rangle =
D\varphi(x)(v)$ at a Fréchet-differentiable point $x$. -/
theorem DifferentiableAt.inner_right_spatialGrad_eq_fderiv {d : ℕ} {φ : EuclidSpace d → ℝ}
    {x : EuclidSpace d} (hφ : DifferentiableAt ℝ φ x) (v : EuclidSpace d) :
    ⟪v, spatialGrad φ x⟫_ℝ = fderiv ℝ φ x v := by
  rw [real_inner_comm, DifferentiableAt.inner_spatialGrad_eq_fderiv hφ v]

/-- First coordinate partial derivative $\partial_x \varphi(x, y)$ in $\mathbb{R}^2$ expressed as a
1D derivative. -/
theorem coordPartial_zero_euclidVec2 (φ : EuclidSpace 2 → ℝ) (x y : ℝ) :
    coordPartial 0 φ (euclidVec2 x y) = deriv (fun s : ℝ ↦ φ (euclidVec2 (x + s) y)) 0 := by
  rw [coordPartial_def, single_zero_euclidSpace2]
  congr 1; ext s; simp

/-- Second coordinate partial derivative $\partial_y \varphi(x, y)$ in $\mathbb{R}^2$ expressed as
a 1D derivative. -/
theorem coordPartial_one_euclidVec2 (φ : EuclidSpace 2 → ℝ) (x y : ℝ) :
    coordPartial 1 φ (euclidVec2 x y) = deriv (fun s : ℝ ↦ φ (euclidVec2 x (y + s))) 0 := by
  rw [coordPartial_def, single_one_euclidSpace2]
  congr 1; ext s; simp

/-- Planar decomposition $\nabla \varphi(p) = (\partial_x \varphi(p), \partial_y \varphi(p))$ in
`EuclidSpace 2`. -/
theorem spatialGrad_eq_euclidVec2 (φ : EuclidSpace 2 → ℝ) (p : EuclidSpace 2) :
    spatialGrad φ p = euclidVec2 (coordPartial 0 φ p) (coordPartial 1 φ p) :=
  eq_euclidVec2 (spatialGrad φ p)

/-- Euclidean spatial divergence $\mathrm{div}\,\vec{w}(x) = \sum_{i=1}^d \partial_{x_i} w_i(x)$. -/
noncomputable def spatialDiv {d : ℕ} (w : EuclidSpace d → EuclidSpace d) (x : EuclidSpace d) :
    ℝ :=
  ∑ i : Fin d, coordPartial i (fun y ↦ w y i) x

/-- Definitional unfolding of `spatialDiv`. -/
theorem spatialDiv_def {d : ℕ} (w : EuclidSpace d → EuclidSpace d) (x : EuclidSpace d) :
    spatialDiv w x = ∑ i : Fin d, coordPartial i (fun y ↦ w y i) x := rfl

@[simp]
theorem spatialDiv_const {d : ℕ} (c : EuclidSpace d) (x : EuclidSpace d) :
    spatialDiv (fun _ ↦ c) x = 0 := by
  simp [spatialDiv_def]

@[simp]
theorem spatialDiv_zero {d : ℕ} (x : EuclidSpace d) :
    spatialDiv (0 : EuclidSpace d → EuclidSpace d) x = 0 := by
  simp [spatialDiv_def]

/-- Negation equivariance of `spatialDiv`. -/
theorem spatialDiv_neg {d : ℕ} (w : EuclidSpace d → EuclidSpace d) (x : EuclidSpace d) :
    spatialDiv (fun y ↦ -w y) x = -spatialDiv w x := by
  simp [spatialDiv_def, coordPartial_neg, Finset.sum_neg_distrib]

/-- Scalar homogeneity of `spatialDiv`. -/
theorem spatialDiv_smul {d : ℕ} (c : ℝ) (w : EuclidSpace d → EuclidSpace d)
    (x : EuclidSpace d) :
    spatialDiv (fun y ↦ c • w y) x = c * spatialDiv w x := by
  simp [spatialDiv_def, coordPartial_const_mul, ← Finset.mul_sum]

/-- Euclidean spatial Laplacian $\Delta \varphi(x) = \mathrm{div}(\nabla \varphi)(x)$. -/
noncomputable def spatialLaplacian {d : ℕ} (φ : EuclidSpace d → ℝ) (x : EuclidSpace d) : ℝ :=
  spatialDiv (spatialGrad φ) x

/-- Definitional unfolding of `spatialLaplacian`. -/
theorem spatialLaplacian_def {d : ℕ} (φ : EuclidSpace d → ℝ) (x : EuclidSpace d) :
    spatialLaplacian φ x = spatialDiv (spatialGrad φ) x := rfl

/-- Coordinate expansion $\Delta \varphi(x) = \sum_{i=1}^d \partial_{x_i} \partial_{x_i} \varphi(x)$
of the Euclidean Laplacian. -/
theorem spatialLaplacian_eq_sum_coordPartial {d : ℕ} (φ : EuclidSpace d → ℝ)
    (x : EuclidSpace d) :
    spatialLaplacian φ x = ∑ i : Fin d, coordPartial i (coordPartial i φ) x := by
  simp [spatialLaplacian_def, spatialDiv_def]

@[simp]
theorem spatialLaplacian_const {d : ℕ} (c : ℝ) (x : EuclidSpace d) :
    spatialLaplacian (fun _ ↦ c) x = 0 := by
  have hfg : spatialGrad (fun _ : EuclidSpace d ↦ c) = fun _ ↦ 0 := by
    ext y i
    simp
  rw [spatialLaplacian_def, hfg, spatialDiv_const]

@[simp]
theorem spatialLaplacian_zero {d : ℕ} (x : EuclidSpace d) :
    spatialLaplacian (0 : EuclidSpace d → ℝ) x = 0 :=
  spatialLaplacian_const 0 x

/-- Negation equivariance of `spatialLaplacian`. -/
theorem spatialLaplacian_neg {d : ℕ} (φ : EuclidSpace d → ℝ) (x : EuclidSpace d) :
    spatialLaplacian (fun y ↦ -φ y) x = -spatialLaplacian φ x := by
  rw [spatialLaplacian_def]
  have hfg : spatialGrad (fun y ↦ -φ y) = fun y ↦ -spatialGrad φ y := by
    ext y i
    exact coordPartial_neg i φ y
  rw [hfg, spatialDiv_neg, ← spatialLaplacian_def]

/-- Scalar homogeneity of `spatialLaplacian`. -/
theorem spatialLaplacian_const_mul {d : ℕ} (c : ℝ) (φ : EuclidSpace d → ℝ)
    (x : EuclidSpace d) :
    spatialLaplacian (fun y ↦ c * φ y) x = c * spatialLaplacian φ x := by
  rw [spatialLaplacian_def]
  have hfg : spatialGrad (fun y ↦ c * φ y) = fun y ↦ c • spatialGrad φ y := by
    ext y i
    exact coordPartial_const_mul i c φ y
  rw [hfg, spatialDiv_smul, ← spatialLaplacian_def]

/-! ### Unit Normal Vectors, Tangential Projection, and Surface Differential Calculus -/

/-- Unit Euclidean norm predicate $\|\vec{n}\| = 1$ for normal vectors in $\mathbb{R}^d$. -/
def IsUnitNormalVec {d : ℕ} (n : EuclidSpace d) : Prop := ‖n‖ = 1

/-- Definitional unfolding of `IsUnitNormalVec`. -/
theorem isUnitNormalVec_def {d : ℕ} (n : EuclidSpace d) : IsUnitNormalVec n = (‖n‖ = 1) := rfl

@[simp, grind =]
theorem isUnitNormalVec_iff {d : ℕ} (n : EuclidSpace d) : IsUnitNormalVec n ↔ ‖n‖ = 1 := Iff.rfl

/-- Self inner product $\langle \vec{n}, \vec{n} \rangle = 1$ of a unit normal vector. -/
theorem IsUnitNormalVec.inner_self {d : ℕ} {n : EuclidSpace d} (hn : IsUnitNormalVec n) :
    ⟪n, n⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, hn, one_pow]

/-- Reversing orientation preserves the unit normal property. -/
theorem IsUnitNormalVec.neg {d : ℕ} {n : EuclidSpace d} (hn : IsUnitNormalVec n) :
    IsUnitNormalVec (-n) := by
  rw [isUnitNormalVec_iff, norm_neg, hn]

/-- A unit normal vector is nonzero. -/
theorem IsUnitNormalVec.ne_zero {d : ℕ} {n : EuclidSpace d} (hn : IsUnitNormalVec n) : n ≠ 0 := by
  intro h
  rw [isUnitNormalVec_iff, h, norm_zero] at hn
  exact zero_ne_one hn

/-- Normalized gradient vector $\nabla \varphi(x) / \|\nabla \varphi(x)\|$ associated with a
level-set function $\varphi$ at $x$. -/
noncomputable def levelSetUnitNormal {d : ℕ} (φ : EuclidSpace d → ℝ) (x : EuclidSpace d) :
    EuclidSpace d :=
  (‖spatialGrad φ x‖)⁻¹ • spatialGrad φ x

/-- Definitional unfolding of `levelSetUnitNormal`. -/
theorem levelSetUnitNormal_def {d : ℕ} (φ : EuclidSpace d → ℝ) (x : EuclidSpace d) :
    levelSetUnitNormal φ x = (‖spatialGrad φ x‖)⁻¹ • spatialGrad φ x := rfl

/-- Wherever $\nabla \varphi(x) \neq 0$, the normalized level-set gradient is a unit normal
vector. -/
theorem isUnitNormalVec_levelSetUnitNormal {d : ℕ} {φ : EuclidSpace d → ℝ} {x : EuclidSpace d}
    (h : spatialGrad φ x ≠ 0) : IsUnitNormalVec (levelSetUnitNormal φ x) := by
  rw [isUnitNormalVec_iff, levelSetUnitNormal_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- Tangential projection continuous linear map
$\vec{P}_\Gamma = \vec{I} - \vec{n} \otimes \vec{n}$ onto the hyperplane orthogonal to $\vec{n}$. -/
noncomputable def surfaceProj {d : ℕ} (n : EuclidSpace d) : EuclidSpace d →L[ℝ] EuclidSpace d :=
  ContinuousLinearMap.id ℝ (EuclidSpace d) - (innerSL ℝ n).smulRight n

/-- Definitional unfolding of `surfaceProj`. -/
theorem surfaceProj_def {d : ℕ} (n : EuclidSpace d) :
    surfaceProj n = ContinuousLinearMap.id ℝ (EuclidSpace d) - (innerSL ℝ n).smulRight n := rfl

@[simp, grind =]
theorem surfaceProj_apply {d : ℕ} (n v : EuclidSpace d) :
    surfaceProj n v = v - ⟪n, v⟫_ℝ • n := rfl

/-- Coordinate matrix $I_d - \vec{n} \vec{n}^{\mathsf{T}}$ representing `surfaceProj n` in the
standard basis. -/
noncomputable def surfaceProjMatrix {d : ℕ} (n : EuclidSpace d) : Matrix (Fin d) (Fin d) ℝ :=
  1 - Matrix.vecMulVec n.ofLp n.ofLp

/-- Definitional unfolding of `surfaceProjMatrix`. -/
theorem surfaceProjMatrix_def {d : ℕ} (n : EuclidSpace d) :
    surfaceProjMatrix n = 1 - Matrix.vecMulVec n.ofLp n.ofLp := rfl

@[simp, grind =]
theorem surfaceProjMatrix_apply {d : ℕ} (n : EuclidSpace d) (i j : Fin d) :
    surfaceProjMatrix n i j = (if i = j then 1 else 0) - n i * n j := by
  simp [surfaceProjMatrix_def, Matrix.one_apply, Matrix.vecMulVec_apply]

/-- Symmetry
$(I_d - \vec{n} \vec{n}^{\mathsf{T}})^{\mathsf{T}} = I_d - \vec{n} \vec{n}^{\mathsf{T}}$ of
`surfaceProjMatrix`. -/
@[simp, grind =]
theorem transpose_surfaceProjMatrix {d : ℕ} (n : EuclidSpace d) :
    (surfaceProjMatrix n).transpose = surfaceProjMatrix n := by
  ext i j
  simp [eq_comm, mul_comm]

/-- Sign invariance $\vec{P}_\Gamma(-\vec{n}) = \vec{P}_\Gamma(\vec{n})$ of the tangential
projector. -/
@[simp, grind =]
theorem surfaceProj_neg {d : ℕ} (n : EuclidSpace d) : surfaceProj (-n) = surfaceProj n := by
  ext v i
  simp

/-- Coordinate bridge between `surfaceProj n` and matrix-vector multiplication by
`surfaceProjMatrix n`. -/
theorem ofLp_surfaceProj_eq_mulVec {d : ℕ} (n v : EuclidSpace d) :
    (surfaceProj n v).ofLp = surfaceProjMatrix n *ᵥ v.ofLp := by
  ext i
  rw [surfaceProj_apply, Matrix.mulVec, dotProduct]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
    surfaceProjMatrix_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, RCLike.inner_apply, conj_trivial]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Self-adjointness $\langle \vec{P}_\Gamma u, v \rangle = \langle u, \vec{P}_\Gamma v \rangle$
of the tangential projector. -/
theorem inner_surfaceProj_left {d : ℕ} (n u v : EuclidSpace d) :
    ⟪surfaceProj n u, v⟫_ℝ = ⟪u, surfaceProj n v⟫_ℝ := by
  rw [surfaceProj_apply, surfaceProj_apply, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm u n]
  ring

/-- A unit normal vector lies in the kernel of its tangential projector. -/
theorem IsUnitNormalVec.surfaceProj_self {d : ℕ} {n : EuclidSpace d} (hn : IsUnitNormalVec n) :
    surfaceProj n n = 0 := by
  rw [surfaceProj_apply, hn.inner_self, one_smul, sub_self]

/-- Every tangentially projected vector is orthogonal to the unit normal $\vec{n}$. -/
theorem IsUnitNormalVec.inner_surfaceProj_normal {d : ℕ} {n : EuclidSpace d}
    (hn : IsUnitNormalVec n) (v : EuclidSpace d) :
    ⟪surfaceProj n v, n⟫_ℝ = 0 := by
  rw [inner_surfaceProj_left, hn.surfaceProj_self, inner_zero_right]

/-- Idempotence $\vec{P}_\Gamma(\vec{P}_\Gamma v) = \vec{P}_\Gamma v$ for a unit normal
$\vec{n}$. -/
theorem IsUnitNormalVec.surfaceProj_idem {d : ℕ} {n : EuclidSpace d} (hn : IsUnitNormalVec n)
    (v : EuclidSpace d) :
    surfaceProj n (surfaceProj n v) = surfaceProj n v := by
  rw [surfaceProj_apply, real_inner_comm, hn.inner_surfaceProj_normal, zero_smul, sub_zero]

/-- Inner product identity
$\langle \vec{P}_\Gamma u, \vec{P}_\Gamma v \rangle = \langle u, \vec{P}_\Gamma v \rangle$ for a
unit normal $\vec{n}$. -/
theorem IsUnitNormalVec.inner_surfaceProj_self {d : ℕ} {n : EuclidSpace d}
    (hn : IsUnitNormalVec n) (u v : EuclidSpace d) :
    ⟪surfaceProj n u, surfaceProj n v⟫_ℝ = ⟪u, surfaceProj n v⟫_ℝ := by
  rw [inner_surfaceProj_left, hn.surfaceProj_idem]

/-- Orthogonal Pythagorean decomposition
$\|\vec{P}_\Gamma v\|^2 + \langle \vec{n}, v \rangle^2 = \|v\|^2$ for a unit normal $\vec{n}$. -/
theorem IsUnitNormalVec.norm_surfaceProj_sq_add {d : ℕ} {n : EuclidSpace d}
    (hn : IsUnitNormalVec n) (v : EuclidSpace d) :
    ‖surfaceProj n v‖ ^ 2 + ⟪n, v⟫_ℝ ^ 2 = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq v, hn.inner_surfaceProj_self,
    surfaceProj_apply, inner_sub_right, real_inner_smul_right, real_inner_comm v n]
  ring

/-- Matrix trace $\mathrm{tr}(I_d - \vec{n} \vec{n}^{\mathsf{T}}) = d - \|\vec{n}\|^2$. -/
theorem trace_surfaceProjMatrix {d : ℕ} (n : EuclidSpace d) :
    (surfaceProjMatrix n).trace = (d : ℝ) - ‖n‖ ^ 2 := by
  rw [Matrix.trace, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp [Finset.sum_sub_distrib, sq]

/-- For a unit normal $\vec{n} \in \mathbb{R}^d$, the tangential projection matrix has trace
$d - 1$. -/
theorem IsUnitNormalVec.trace_surfaceProjMatrix {d : ℕ} {n : EuclidSpace d}
    (hn : IsUnitNormalVec n) :
    (surfaceProjMatrix n).trace = (d : ℝ) - 1 := by
  rw [arxiv_2401_07807.trace_surfaceProjMatrix, hn, one_pow]

/-- Surface gradient $\nabla_\Gamma u(x) = \vec{P}_\Gamma(x) \nabla u(x)$ with respect to an
ambient normal field $\vec{n}$. -/
noncomputable def surfaceGrad {d : ℕ} (n : EuclidSpace d → EuclidSpace d) (u : EuclidSpace d → ℝ)
    (x : EuclidSpace d) : EuclidSpace d :=
  surfaceProj (n x) (spatialGrad u x)

/-- Definitional unfolding of `surfaceGrad`. -/
theorem surfaceGrad_def {d : ℕ} (n : EuclidSpace d → EuclidSpace d) (u : EuclidSpace d → ℝ)
    (x : EuclidSpace d) :
    surfaceGrad n u x = surfaceProj (n x) (spatialGrad u x) := rfl

@[simp]
theorem surfaceGrad_const {d : ℕ} (n : EuclidSpace d → EuclidSpace d) (c : ℝ)
    (x : EuclidSpace d) :
    surfaceGrad n (fun _ ↦ c) x = 0 := by
  simp [surfaceGrad_def]

@[simp]
theorem surfaceGrad_zero {d : ℕ} (n : EuclidSpace d → EuclidSpace d) (x : EuclidSpace d) :
    surfaceGrad n (0 : EuclidSpace d → ℝ) x = 0 := by
  simp [surfaceGrad_def]

/-- Sign invariance of `surfaceGrad` under reversing the normal field $\vec{n} \mapsto -\vec{n}$. -/
@[simp]
theorem surfaceGrad_neg_normal {d : ℕ} (n : EuclidSpace d → EuclidSpace d)
    (u : EuclidSpace d → ℝ) :
    surfaceGrad (fun x ↦ -n x) u = surfaceGrad n u := by
  ext x i
  simp [surfaceGrad_def]

/-- Orthogonality $\langle \nabla_\Gamma u(x), \vec{n}(x) \rangle = 0$ when $\vec{n}(x)$ is a unit
normal vector. -/
theorem IsUnitNormalVec.inner_surfaceGrad_normal {d : ℕ} {n : EuclidSpace d → EuclidSpace d}
    {x : EuclidSpace d} (hn : IsUnitNormalVec (n x)) (u : EuclidSpace d → ℝ) :
    ⟪surfaceGrad n u x, n x⟫_ℝ = 0 :=
  hn.inner_surfaceProj_normal (spatialGrad u x)

/-- Negation equivariance of `surfaceGrad`. -/
theorem surfaceGrad_neg {d : ℕ} (n : EuclidSpace d → EuclidSpace d) (u : EuclidSpace d → ℝ)
    (x : EuclidSpace d) :
    surfaceGrad n (fun y ↦ -u y) x = -surfaceGrad n u x := by
  rw [surfaceGrad_def, spatialGrad_neg, map_neg, ← surfaceGrad_def]

/-- Scalar homogeneity of `surfaceGrad`. -/
theorem surfaceGrad_const_mul {d : ℕ} (n : EuclidSpace d → EuclidSpace d) (c : ℝ)
    (u : EuclidSpace d → ℝ) (x : EuclidSpace d) :
    surfaceGrad n (fun y ↦ c * u y) x = c • surfaceGrad n u x := by
  rw [surfaceGrad_def, spatialGrad_const_mul, map_smul, ← surfaceGrad_def]

/-- Additivity of `surfaceGrad` at a common Fréchet-differentiable point. -/
theorem surfaceGrad_add {d : ℕ} (n : EuclidSpace d → EuclidSpace d) {u v : EuclidSpace d → ℝ}
    {x : EuclidSpace d} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    surfaceGrad n (fun y ↦ u y + v y) x = surfaceGrad n u x + surfaceGrad n v x := by
  rw [surfaceGrad_def, spatialGrad_add hu hv, map_add, ← surfaceGrad_def, ← surfaceGrad_def]

/-- Subtractivity of `surfaceGrad` at a common Fréchet-differentiable point. -/
theorem surfaceGrad_sub {d : ℕ} (n : EuclidSpace d → EuclidSpace d) {u v : EuclidSpace d → ℝ}
    {x : EuclidSpace d} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    surfaceGrad n (fun y ↦ u y - v y) x = surfaceGrad n u x - surfaceGrad n v x := by
  rw [surfaceGrad_def, spatialGrad_sub hu hv, map_sub, ← surfaceGrad_def, ← surfaceGrad_def]

/-- Leibniz product rule for `surfaceGrad` at a common Fréchet-differentiable point. -/
theorem surfaceGrad_mul {d : ℕ} (n : EuclidSpace d → EuclidSpace d) {u v : EuclidSpace d → ℝ}
    {x : EuclidSpace d} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    surfaceGrad n (fun y ↦ u y * v y) x = u x • surfaceGrad n v x + v x • surfaceGrad n u x := by
  rw [surfaceGrad_def, spatialGrad_mul hu hv, map_add, map_smul, map_smul, ← surfaceGrad_def,
    ← surfaceGrad_def]

/-- Tangential inner-product identity
$\langle \nabla_\Gamma u(x), \nabla_\Gamma v(x) \rangle
  = \langle \nabla u(x), \nabla_\Gamma v(x) \rangle$ when $\vec{n}(x)$ is a unit normal vector. -/
theorem IsUnitNormalVec.inner_surfaceGrad_self_eq {d : ℕ} {n : EuclidSpace d → EuclidSpace d}
    {x : EuclidSpace d} (hn : IsUnitNormalVec (n x)) (u v : EuclidSpace d → ℝ) :
    ⟪surfaceGrad n u x, surfaceGrad n v x⟫_ℝ = ⟪spatialGrad u x, surfaceGrad n v x⟫_ℝ :=
  hn.inner_surfaceProj_self (spatialGrad u x) (spatialGrad v x)

/-- Surface divergence $\mathrm{div}_\Gamma \vec{v}(x) = \sum_{i=1}^d (\nabla_\Gamma v_i(x))_i$. -/
noncomputable def surfaceDiv {d : ℕ} (n : EuclidSpace d → EuclidSpace d)
    (v : EuclidSpace d → EuclidSpace d) (x : EuclidSpace d) : ℝ :=
  ∑ i : Fin d, (surfaceGrad n (fun y ↦ v y i) x) i

/-- Definitional unfolding of `surfaceDiv`. -/
theorem surfaceDiv_def {d : ℕ} (n : EuclidSpace d → EuclidSpace d)
    (v : EuclidSpace d → EuclidSpace d) (x : EuclidSpace d) :
    surfaceDiv n v x = ∑ i : Fin d, (surfaceGrad n (fun y ↦ v y i) x) i := rfl

@[simp]
theorem surfaceDiv_const {d : ℕ} (n : EuclidSpace d → EuclidSpace d) (c : EuclidSpace d)
    (x : EuclidSpace d) :
    surfaceDiv n (fun _ ↦ c) x = 0 := by
  simp [surfaceDiv_def]

@[simp]
theorem surfaceDiv_zero {d : ℕ} (n : EuclidSpace d → EuclidSpace d) (x : EuclidSpace d) :
    surfaceDiv n (0 : EuclidSpace d → EuclidSpace d) x = 0 := by
  simp [surfaceDiv_def]

/-- Sign invariance of `surfaceDiv` under reversing the normal field $\vec{n} \mapsto -\vec{n}$. -/
@[simp]
theorem surfaceDiv_neg_normal {d : ℕ} (n : EuclidSpace d → EuclidSpace d)
    (v : EuclidSpace d → EuclidSpace d) :
    surfaceDiv (fun x ↦ -n x) v = surfaceDiv n v := by
  ext x
  simp [surfaceDiv_def]

/-- Matrix-trace representation
$\mathrm{div}_\Gamma \vec{v}(x) = \mathrm{tr}(D\vec{v}(x) \vec{P}_\Gamma(x))$ of the surface
divergence. -/
theorem surfaceDiv_eq_trace {d : ℕ} (n v : EuclidSpace d → EuclidSpace d) (x : EuclidSpace d) :
    surfaceDiv n v x =
      Matrix.trace (Matrix.of (fun i j : Fin d ↦ coordPartial j (fun y ↦ v y i) x) *
        surfaceProjMatrix (n x)) := by
  rw [surfaceDiv_def, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [surfaceGrad_def]
  have hmv := congr_fun (ofLp_surfaceProj_eq_mulVec (n x) (spatialGrad (fun y ↦ v y i) x)) i
  rw [hmv, Matrix.mulVec, dotProduct, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsym : surfaceProjMatrix (n x) i j = surfaceProjMatrix (n x) j i := by
    simp [surfaceProjMatrix_apply, eq_comm, mul_comm]
  rw [hsym, Matrix.of_apply, ofLp_spatialGrad, mul_comm]

/-- Laplace–Beltrami operator $\Delta_\Gamma u(x) = \mathrm{div}_\Gamma(\nabla_\Gamma u)(x)$. -/
noncomputable def laplaceBeltrami {d : ℕ} (n : EuclidSpace d → EuclidSpace d)
    (u : EuclidSpace d → ℝ) (x : EuclidSpace d) : ℝ :=
  surfaceDiv n (surfaceGrad n u) x

/-- Definitional unfolding of `laplaceBeltrami`. -/
theorem laplaceBeltrami_def {d : ℕ} (n : EuclidSpace d → EuclidSpace d) (u : EuclidSpace d → ℝ)
    (x : EuclidSpace d) :
    laplaceBeltrami n u x = surfaceDiv n (surfaceGrad n u) x := rfl

@[simp]
theorem laplaceBeltrami_const {d : ℕ} (n : EuclidSpace d → EuclidSpace d) (c : ℝ)
    (x : EuclidSpace d) :
    laplaceBeltrami n (fun _ ↦ c) x = 0 := by
  have hfg : surfaceGrad n (fun _ ↦ c) = fun _ ↦ 0 := by
    ext y i
    simp
  rw [laplaceBeltrami_def, hfg, surfaceDiv_const]

@[simp]
theorem laplaceBeltrami_zero {d : ℕ} (n : EuclidSpace d → EuclidSpace d) (x : EuclidSpace d) :
    laplaceBeltrami n (0 : EuclidSpace d → ℝ) x = 0 :=
  laplaceBeltrami_const n 0 x

/-- Sign invariance of `laplaceBeltrami` under reversing the normal field
$\vec{n} \mapsto -\vec{n}$. -/
@[simp]
theorem laplaceBeltrami_neg_normal {d : ℕ} (n : EuclidSpace d → EuclidSpace d)
    (u : EuclidSpace d → ℝ) :
    laplaceBeltrami (fun x ↦ -n x) u = laplaceBeltrami n u := by
  ext x
  rw [laplaceBeltrami_def, surfaceGrad_neg_normal, surfaceDiv_neg_normal, ← laplaceBeltrami_def]

/-! ### Rigid-Rotation Spatial and Surface Divergence Vanishing Theorems -/

/-- Jacobian entries $\partial_{x_j} (A(y - c))_i = A_{i j}$ of an affine linear vector field on
$\mathbb{R}^d$. -/
theorem coordPartial_mulVec_sub {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (c : EuclidSpace d)
    (i j : Fin d) (x : EuclidSpace d) :
    coordPartial j (fun y : EuclidSpace d ↦
      (WithLp.toLp 2 (A *ᵥ (y - c).ofLp) : EuclidSpace d) i) x = A i j := by
  have hray : (fun s : ℝ ↦
      (WithLp.toLp 2 (A *ᵥ (x + s • EuclideanSpace.single j (1 : ℝ) - c).ofLp) : EuclidSpace d) i) =
      fun s : ℝ ↦ (A *ᵥ (x - c).ofLp) i + s * A i j := by
    ext s
    simp only [Matrix.mulVec, dotProduct]
    have hsplit : ∀ k : Fin d,
        A i k * (x + s • EuclideanSpace.single j (1 : ℝ) - c).ofLp k =
          A i k * (x - c).ofLp k + s * (if k = j then A i k else 0) := by
      intro k
      have hk : (x + s • EuclideanSpace.single j (1 : ℝ) - c).ofLp k =
          (x - c).ofLp k + s * (if k = j then 1 else 0) := by
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          EuclideanSpace.single, PiLp.single_apply]
        split_ifs <;> ring
      rw [hk]
      split_ifs <;> ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp
  refine HasDerivAt.coordPartial_eq ?_
  rw [hray]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (A i j)).const_add ((A *ᵥ (x - c).ofLp) i)

/-- The Euclidean divergence of an affine field $y \mapsto A(y - c)$ equals $\mathrm{tr}(A)$. -/
theorem spatialDiv_mulVec_sub_eq_trace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (c x : EuclidSpace d) :
    spatialDiv (fun y ↦ WithLp.toLp 2 (A *ᵥ (y - c).ofLp)) x = A.trace := by
  rw [spatialDiv_def, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact coordPartial_mulVec_sub A c i i x

/-- Every skew-symmetric rigid-rotation field $\vec{w}(y) = A(y - c)$ ($A^{\mathsf{T}} = -A$) is
spatially divergence-free: $\mathrm{div}\,\vec{w}(x) = 0$. -/
theorem spatialDiv_rigidRotation_eq_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.transpose = -A) (c x : EuclidSpace d) :
    spatialDiv (fun y ↦ WithLp.toLp 2 (A *ᵥ (y - c).ofLp)) x = 0 := by
  rw [spatialDiv_mulVec_sub_eq_trace]
  have htr : A.trace = -A.trace := by
    calc
      A.trace = A.transpose.trace := A.trace_transpose.symm
      _ = (-A).trace := by rw [hA]
      _ = -A.trace := Matrix.trace_neg A
  linarith

/-- Every skew-symmetric rigid-rotation field $\vec{w}(y) = A(y - c)$ ($A^{\mathsf{T}} = -A$) has
vanishing surface divergence $\mathrm{div}_\Gamma \vec{w}(x) = 0$ for every ambient normal field
$\vec{n}$ and every point $x \in \mathbb{R}^d$. -/
theorem surfaceDiv_rigidRotation_eq_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.transpose = -A) (c : EuclidSpace d) (n : EuclidSpace d → EuclidSpace d)
    (x : EuclidSpace d) :
    surfaceDiv n (fun y ↦ WithLp.toLp 2 (A *ᵥ (y - c).ofLp)) x = 0 := by
  rw [surfaceDiv_eq_trace]
  have hJ : Matrix.of (fun i j : Fin d ↦ coordPartial j (fun y : EuclidSpace d ↦
      (WithLp.toLp 2 (A *ᵥ (y - c).ofLp) : EuclidSpace d) i) x) = A := by
    ext i j
    rw [Matrix.of_apply, coordPartial_mulVec_sub]
  rw [hJ]
  set P := surfaceProjMatrix (n x)
  have htr : (A * P).trace = -(A * P).trace := by
    calc
      (A * P).trace = (A * P).transpose.trace := (A * P).trace_transpose.symm
      _ = (P.transpose * A.transpose).trace := by rw [Matrix.transpose_mul]
      _ = (P * -A).trace := by rw [transpose_surfaceProjMatrix, hA]
      _ = -(P * A).trace := by rw [Matrix.mul_neg, Matrix.trace_neg]
      _ = -(A * P).trace := by rw [Matrix.trace_mul_comm]
  linarith

/-! ### Strong-Form Convection-Diffusion and Adsorption-Desorption Coupling Operators -/

/-- Nonlinear Langmuir adsorption-desorption coupling law
$f_{\mathrm{coupl}} = b_B u_B - b_S u_S - b_{BS} u_B u_S$. -/
def langmuirCoupling (b_B b_S b_BS u_B u_S : ℝ) : ℝ :=
  b_B * u_B - b_S * u_S - b_BS * u_B * u_S

/-- Definitional unfolding of `langmuirCoupling`. -/
theorem langmuirCoupling_def (b_B b_S b_BS u_B u_S : ℝ) :
    langmuirCoupling b_B b_S b_BS u_B u_S = b_B * u_B - b_S * u_S - b_BS * u_B * u_S := rfl

/-- Linear Henry coupling law $f_{\mathrm{coupl}} = b_B u_B - b_S u_S$. -/
def henryCoupling (b_B b_S u_B u_S : ℝ) : ℝ :=
  b_B * u_B - b_S * u_S

/-- Definitional unfolding of `henryCoupling`. -/
theorem henryCoupling_def (b_B b_S u_B u_S : ℝ) :
    henryCoupling b_B b_S u_B u_S = b_B * u_B - b_S * u_S := rfl

/-- Setting $b_{BS} = 0$ reduces the Langmuir coupling model to the linear Henry coupling model. -/
@[simp, grind =]
theorem langmuirCoupling_zero (b_B b_S u_B u_S : ℝ) :
    langmuirCoupling b_B b_S 0 u_B u_S = henryCoupling b_B b_S u_B u_S := by
  simp [langmuirCoupling_def, henryCoupling_def]

@[simp, grind =]
theorem langmuirCoupling_zero_right (b_B b_S b_BS u_B : ℝ) :
    langmuirCoupling b_B b_S b_BS u_B 0 = b_B * u_B := by
  simp [langmuirCoupling_def]

@[simp, grind =]
theorem langmuirCoupling_zero_left (b_B b_S b_BS u_S : ℝ) :
    langmuirCoupling b_B b_S b_BS 0 u_S = -(b_S * u_S) := by
  simp [langmuirCoupling_def]

@[simp, grind =]
theorem henryCoupling_zero_right (b_B b_S u_B : ℝ) :
    henryCoupling b_B b_S u_B 0 = b_B * u_B := by
  simp [henryCoupling_def]

@[simp, grind =]
theorem henryCoupling_zero_left (b_B b_S u_S : ℝ) :
    henryCoupling b_B b_S 0 u_S = -(b_S * u_S) := by
  simp [henryCoupling_def]

/-- Affine-in-$u_S$ factorization
$b_B u_B - b_S u_S - b_{BS} u_B u_S = b_B u_B - (b_S + b_{BS} u_B) u_S$ of the Langmuir model. -/
theorem langmuirCoupling_eq_sub_mul (b_B b_S b_BS u_B u_S : ℝ) :
    langmuirCoupling b_B b_S b_BS u_B u_S = b_B * u_B - (b_S + b_BS * u_B) * u_S := by
  rw [langmuirCoupling_def]
  ring

/-- When $b_S + b_{BS} u_B \neq 0$, the Langmuir coupling equation
$b_B u_B - b_S u_S - b_{BS} u_B u_S = f$ is equivalent to the manufactured surface concentration
formula $u_S = (b_B u_B - f) / (b_S + b_{BS} u_B)$. -/
theorem langmuirCoupling_eq_iff_div {b_B b_S b_BS u_B u_S f : ℝ} (h : b_S + b_BS * u_B ≠ 0) :
    langmuirCoupling b_B b_S b_BS u_B u_S = f ↔
      u_S = (b_B * u_B - f) / (b_S + b_BS * u_B) := by
  rw [langmuirCoupling_eq_sub_mul, eq_div_iff h]
  constructor <;> intro heq <;> linarith

/-- Direct substitution of $u_S = (b_B u_B - f) / (b_S + b_{BS} u_B)$ recovers the coupling force
$f$ whenever $b_S + b_{BS} u_B \neq 0$. -/
theorem langmuirCoupling_div_cancel {b_B b_S b_BS u_B f : ℝ} (h : b_S + b_BS * u_B ≠ 0) :
    langmuirCoupling b_B b_S b_BS u_B ((b_B * u_B - f) / (b_S + b_BS * u_B)) = f :=
  (langmuirCoupling_eq_iff_div h).mpr rfl

/-- Bulk space-time convection-diffusion operator
$\partial_t u_B + \vec{w} \cdot \nabla u_B - k_B \Delta u_B$ evaluated at $p = (x, t)$. -/
noncomputable def bulkConvDiffOp {d : ℕ} (w : EuclidSpace d × ℝ → EuclidSpace d) (k_B : ℝ)
    (u_B : EuclidSpace d × ℝ → ℝ) (p : EuclidSpace d × ℝ) : ℝ :=
  timePartial u_B p + ⟪w p, spatialGrad (atTime u_B p.2) p.1⟫_ℝ -
    k_B * spatialLaplacian (atTime u_B p.2) p.1

/-- Definitional unfolding of `bulkConvDiffOp`. -/
theorem bulkConvDiffOp_def {d : ℕ} (w : EuclidSpace d × ℝ → EuclidSpace d) (k_B : ℝ)
    (u_B : EuclidSpace d × ℝ → ℝ) (p : EuclidSpace d × ℝ) :
    bulkConvDiffOp w k_B u_B p =
      timePartial u_B p + ⟪w p, spatialGrad (atTime u_B p.2) p.1⟫_ℝ -
        k_B * spatialLaplacian (atTime u_B p.2) p.1 := rfl

@[simp]
theorem bulkConvDiffOp_const {d : ℕ} (w : EuclidSpace d × ℝ → EuclidSpace d) (k_B c : ℝ)
    (p : EuclidSpace d × ℝ) :
    bulkConvDiffOp w k_B (fun _ ↦ c) p = 0 := by
  have hat : atTime (fun _ : EuclidSpace d × ℝ ↦ c) p.2 = fun _ ↦ c := rfl
  simp [bulkConvDiffOp_def, hat]

@[simp]
theorem bulkConvDiffOp_zero {d : ℕ} (w : EuclidSpace d × ℝ → EuclidSpace d) (k_B : ℝ)
    (p : EuclidSpace d × ℝ) :
    bulkConvDiffOp w k_B 0 p = 0 :=
  bulkConvDiffOp_const w k_B 0 p

/-- Surface space-time convection-diffusion operator
$\partial_t u_S + \vec{w} \cdot \nabla u_S + (\mathrm{div}_\Gamma \vec{w}) u_S
  - k_S \Delta_\Gamma u_S$ evaluated at $p = (x, t)$. -/
noncomputable def surfaceConvDiffOp {d : ℕ} (n w : EuclidSpace d × ℝ → EuclidSpace d) (k_S : ℝ)
    (u_S : EuclidSpace d × ℝ → ℝ) (p : EuclidSpace d × ℝ) : ℝ :=
  timePartial u_S p + ⟪w p, spatialGrad (atTime u_S p.2) p.1⟫_ℝ +
    surfaceDiv (atTime n p.2) (atTime w p.2) p.1 * u_S p -
    k_S * laplaceBeltrami (atTime n p.2) (atTime u_S p.2) p.1

/-- Definitional unfolding of `surfaceConvDiffOp`. -/
theorem surfaceConvDiffOp_def {d : ℕ} (n w : EuclidSpace d × ℝ → EuclidSpace d) (k_S : ℝ)
    (u_S : EuclidSpace d × ℝ → ℝ) (p : EuclidSpace d × ℝ) :
    surfaceConvDiffOp n w k_S u_S p =
      timePartial u_S p + ⟪w p, spatialGrad (atTime u_S p.2) p.1⟫_ℝ +
        surfaceDiv (atTime n p.2) (atTime w p.2) p.1 * u_S p -
        k_S * laplaceBeltrami (atTime n p.2) (atTime u_S p.2) p.1 := rfl

/-- Evaluation of `surfaceConvDiffOp` on a constant surface concentration $u_S \equiv c$ leaves
only the surface-stretching term $(\mathrm{div}_\Gamma \vec{w}) c$. -/
@[simp]
theorem surfaceConvDiffOp_const {d : ℕ} (n w : EuclidSpace d × ℝ → EuclidSpace d) (k_S c : ℝ)
    (p : EuclidSpace d × ℝ) :
    surfaceConvDiffOp n w k_S (fun _ ↦ c) p = surfaceDiv (atTime n p.2) (atTime w p.2) p.1 * c := by
  have hat : atTime (fun _ : EuclidSpace d × ℝ ↦ c) p.2 = fun _ ↦ c := rfl
  simp [surfaceConvDiffOp_def, hat]

@[simp]
theorem surfaceConvDiffOp_zero {d : ℕ} (n w : EuclidSpace d × ℝ → EuclidSpace d) (k_S : ℝ)
    (p : EuclidSpace d × ℝ) :
    surfaceConvDiffOp n w k_S 0 p = 0 :=
  (surfaceConvDiffOp_const n w k_S 0 p).trans (mul_zero _)

/-- Sign invariance of `surfaceConvDiffOp` under reversing the ambient normal field
$\vec{n} \mapsto -\vec{n}$. -/
@[simp]
theorem surfaceConvDiffOp_neg_normal {d : ℕ} (n w : EuclidSpace d × ℝ → EuclidSpace d) (k_S : ℝ)
    (u_S : EuclidSpace d × ℝ → ℝ) (p : EuclidSpace d × ℝ) :
    surfaceConvDiffOp (fun q ↦ -n q) w k_S u_S p = surfaceConvDiffOp n w k_S u_S p := by
  have hneg : atTime (fun q ↦ -n q) p.2 = fun x ↦ -atTime n p.2 x := rfl
  rw [surfaceConvDiffOp_def, hneg, surfaceDiv_neg_normal, laplaceBeltrami_neg_normal,
    ← surfaceConvDiffOp_def]

/-- Outward diffusive normal flux $-k_B \nabla u_B \cdot \vec{n}$ evaluated at $p = (x, t)$. -/
noncomputable def normalFlux {d : ℕ} (k_B : ℝ) (n : EuclidSpace d × ℝ → EuclidSpace d)
    (u_B : EuclidSpace d × ℝ → ℝ) (p : EuclidSpace d × ℝ) : ℝ :=
  -k_B * ⟪spatialGrad (atTime u_B p.2) p.1, n p⟫_ℝ

/-- Definitional unfolding of `normalFlux`. -/
theorem normalFlux_def {d : ℕ} (k_B : ℝ) (n : EuclidSpace d × ℝ → EuclidSpace d)
    (u_B : EuclidSpace d × ℝ → ℝ) (p : EuclidSpace d × ℝ) :
    normalFlux k_B n u_B p = -k_B * ⟪spatialGrad (atTime u_B p.2) p.1, n p⟫_ℝ := rfl

@[simp]
theorem normalFlux_const {d : ℕ} (k_B c : ℝ) (n : EuclidSpace d × ℝ → EuclidSpace d)
    (p : EuclidSpace d × ℝ) :
    normalFlux k_B n (fun _ ↦ c) p = 0 := by
  have hat : atTime (fun _ : EuclidSpace d × ℝ ↦ c) p.2 = fun _ ↦ c := rfl
  simp [normalFlux_def, hat]

@[simp]
theorem normalFlux_zero {d : ℕ} (k_B : ℝ) (n : EuclidSpace d × ℝ → EuclidSpace d)
    (p : EuclidSpace d × ℝ) :
    normalFlux k_B n 0 p = 0 :=
  normalFlux_const k_B 0 n p

@[simp, grind =]
theorem normalFlux_zero_diff {d : ℕ} (n : EuclidSpace d × ℝ → EuclidSpace d)
    (u_B : EuclidSpace d × ℝ → ℝ) (p : EuclidSpace d × ℝ) :
    normalFlux 0 n u_B p = 0 := by
  simp [normalFlux_def]

/-- Reversing the normal field $\vec{n} \mapsto -\vec{n}$ negates `normalFlux`. -/
@[simp]
theorem normalFlux_neg_normal {d : ℕ} (k_B : ℝ) (n : EuclidSpace d × ℝ → EuclidSpace d)
    (u_B : EuclidSpace d × ℝ → ℝ) (p : EuclidSpace d × ℝ) :
    normalFlux k_B (fun q ↦ -n q) u_B p = -normalFlux k_B n u_B p := by
  simp [normalFlux_def]

end Papers.arxiv_2401_07807
