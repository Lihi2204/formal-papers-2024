module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Halbig, Timm Oertel, Dieter
   Weninger, "Exact Decomposition Branching exploiting Lattice Structures", arXiv:2410.22147,
   https://arxiv.org/abs/2410.22147. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.DeltaRegularity

/-!
# Problem Formulation, Basis Lattices, and Split-Cut Rounding (`arXiv:2410.22147v1`, §§1–2)

This module formalizes the mixed-integer linear programming setup of Section 1 and the lattice
rounding framework of Section 2 of Halbig, Oertel, and Weninger (`arXiv:2410.22147v1`):

- **Mixed-integer linear problem `(eq:MIP)`**: `MixedIntegerProblem n ℓ m`, its continuous/integer
  feasible set `MixedIntegerProblem.feasibleSet` (`X`), LP relaxation
  `MixedIntegerProblem.lpRelaxation`, objective `MixedIntegerProblem.objective`, and optimal
  solutions `MixedIntegerProblem.IsOptimal`.
- **Standard-form polyhedron `P(A, b)`**: `nonnegPolyhedron A b = {x | A x ≥ b, x ≥ 0}`, its
  fixed-`y` fiber identification with `MixedIntegerProblem.feasibleSet`, and basis lattices
  `basisLattice D`, Minkowski-sum lattice `basisSumLattice A`, dual lattice `dualLattice L`, and
  split-cut lattice-freeness `openSplitBand_disjoint_of_mem_dualLattice`.
- **General lattice split-cut rounding (`Eq:strictIneq`, `Ineq:LatticeApproach1`) and
  $\Delta$-regular rounding (`Ineq:LatticeApproach2`, `Definition:DeltaRegular:minimal`)**:
  `basisSumLattice_subset_scaledIntPoints`, `delta_smul_mem_dualLattice_scaledIntPoints`, and the
  equivalence of strict and rounded inequalities on `basisSumLattice A` and `Pi.scaledIntPoints Δ`.
- **Figure 1 rounding example (`fig:example-rounding`)**: explicit verification of the `3 × 2`
  matrix `fig1Matrix`, its minimal `2`-regularity, all five extreme points of `P(A, b)` in
  `1/2 ℤ²`, and rounding of `x₁ + 4 x₂ > 91/10` to `x₁ + 4 x₂ ≥ 19/2`.

## Main declarations

- `Papers.arxiv_2410_22147.MixedIntegerProblem`: mixed-integer linear optimization problem
  `(eq:MIP)`.
- `Papers.arxiv_2410_22147.nonnegPolyhedron`: polyhedron `P(A, b) = {x | A x ≥ b ∧ x ≥ 0}`.
- `Papers.arxiv_2410_22147.basisLattice`, `Papers.arxiv_2410_22147.basisSumLattice`,
  `Papers.arxiv_2410_22147.dualLattice`: basis lattices `Λ_{D⁻¹}`, Minkowski sum `Λ`, and dual
  lattice `Λ*`.
- `Papers.arxiv_2410_22147.openSplitBand_disjoint_of_mem_dualLattice`,
  `Papers.arxiv_2410_22147.lattice_strict_gt_iff_rounded_ge`: split-cut lattice-freeness and
  general `μ`-rounding `(Ineq:LatticeApproach1)`.
- `Papers.arxiv_2410_22147.extremePoints_nonnegPolyhedron_subset_basisSumLattice`,
  `Papers.arxiv_2410_22147.appa_kotnyek_extremePoints_integral_iff_isDeltaRegular`,
  `Papers.arxiv_2410_22147.basisSumLattice_subset_scaledIntPoints`,
  `Papers.arxiv_2410_22147.mem_dualLattice_scaledIntSubgroup_iff`: vertex containment in `Λ`,
  Appa–Kotnyek vertex-integrality equivalence, `Λ ⊆ Λ_Δ = 1/Δ ℤⁿ`, and `Λ_Δ* = Δ ℤⁿ`
  (`Ineq:LatticeApproach2`).
- `Papers.arxiv_2410_22147.fig1Matrix`, `Papers.arxiv_2410_22147.isMinimalDeltaRegular_fig1`,
  `Papers.arxiv_2410_22147.fig1_strict_ineq_iff_rounded`: Figure 1 (`fig:example-rounding`)
  concrete verification.

## Source correspondence

Formalizes `section_introduction.tex` and
`section_roundingrules.tex` (`arXiv:2410.22147v1`):

- `\label{eq:MIP}` (`section_introduction.tex:8-11`): `MixedIntegerProblem`,
  `MixedIntegerProblem.feasibleSet`, `MixedIntegerProblem.objective`,
  `MixedIntegerProblem.IsOptimal`.
- `\label{sect:lattices}`,
  `\label{Ineq:LatticeApproach2}` (`section_roundingrules.tex:6-49`): `nonnegPolyhedron`,
  `basisLattice`, `basisSumLattice`, `dualLattice`,
  `openSplitBand_disjoint_of_mem_dualLattice`, `exists_pos_smul_mem_dualLattice_basisSumLattice`,
  `lattice_strict_gt_iff_rounded_ge`, `extremePoints_nonnegPolyhedron_subset_basisSumLattice`,
  `appa_kotnyek_extremePoints_integral_iff_isDeltaRegular`,
  `basisSumLattice_subset_scaledIntPoints`, `dualLattice_anti`,
  `dualLattice_scaledIntSubgroup_le_dualLattice_basisSumLattice`,
  `mem_dualLattice_scaledIntSubgroup_iff`, `delta_smul_mem_dualLattice_scaledIntPoints`.
- `\label{Definition:DeltaRegular:minimal}` (`section_roundingrules.tex:51-54`):
  `IsMinimalDeltaRegular` (via `Matrix.IsMinimalDeltaRegular`),
  `isDeltaRegular_mul_of_pos`.
- `\label{fig:example-rounding}` (`section_roundingrules.tex:56-122`): `fig1Matrix`, `fig1Rhs`,
  `isMinimalDeltaRegular_fig1`, `fig1Vertices_subset_scaledIntPoints`,
  `fig1_strict_ineq_iff_rounded`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_22147

open Matrix

/-! ### Section 1: Mixed-integer linear optimization problem `(eq:MIP)` -/

/-- Mixed-integer linear optimization problem `(eq:MIP)`:
`min {cᵀ x + dᵀ y | A x + B y ≥ g, x ≥ 0, y ≥ 0, y ∈ ℤ^ℓ}` with integer problem data
`c ∈ ℤ^n`, `d ∈ ℤ^ℓ`, `A ∈ ℤ^{m × n}`, `B ∈ ℤ^{m × ℓ}`, and `g ∈ ℤ^m`. -/
structure MixedIntegerProblem (n ℓ m : Type*) where
  /-- Objective vector `c ∈ ℤ^n` on continuous variables `x`. -/
  c : n → ℤ
  /-- Objective vector `d ∈ ℤ^ℓ` on integer variables `y`. -/
  d : ℓ → ℤ
  /-- Constraint matrix `A ∈ ℤ^{m × n}` on continuous variables `x`. -/
  A : Matrix m n ℤ
  /-- Constraint matrix `B ∈ ℤ^{m × ℓ}` on integer variables `y`. -/
  B : Matrix m ℓ ℤ
  /-- Right-hand side vector `g ∈ ℤ^m`. -/
  g : m → ℤ

/-- Standard-form non-negative polyhedron `P(A, b) = {x ∈ ℝ^n | A x ≥ b ∧ x ≥ 0}` for an integer
matrix `A : Matrix m n ℤ` and integer right-hand side `b : m → ℤ`. -/
def nonnegPolyhedron {m n : Type*} [Fintype n] (A : Matrix m n ℤ) (b : m → ℤ) : Set (n → ℝ) :=
  {x | (∀ i, (b i : ℝ) ≤ ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i) ∧ ∀ j, 0 ≤ x j}

lemma nonnegPolyhedron_def {m n : Type*} [Fintype n] (A : Matrix m n ℤ) (b : m → ℤ) :
    nonnegPolyhedron A b =
      {x | (∀ i, (b i : ℝ) ≤ ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i) ∧ ∀ j, 0 ≤ x j} := by
  rfl

@[simp]
lemma mem_nonnegPolyhedron_iff {m n : Type*} [Fintype n] {A : Matrix m n ℤ} {b : m → ℤ}
    {x : n → ℝ} :
    x ∈ nonnegPolyhedron A b ↔
      (∀ i, (b i : ℝ) ≤ ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i) ∧ ∀ j, 0 ≤ x j :=
  Iff.rfl

/-- Objective value `cᵀ x + dᵀ y` of a candidate pair `(x, y) ∈ ℝ^n × ℝ^ℓ` in `(eq:MIP)`. -/
def MixedIntegerProblem.objective {n ℓ m : Type*} [Fintype n] [Fintype ℓ]
    (P : MixedIntegerProblem n ℓ m) (xy : (n → ℝ) × (ℓ → ℝ)) : ℝ :=
  (fun j ↦ (P.c j : ℝ)) ⬝ᵥ xy.1 + (fun j ↦ (P.d j : ℝ)) ⬝ᵥ xy.2

lemma MixedIntegerProblem.objective_def {n ℓ m : Type*} [Fintype n] [Fintype ℓ]
    (P : MixedIntegerProblem n ℓ m) (xy : (n → ℝ) × (ℓ → ℝ)) :
    P.objective xy = (fun j ↦ (P.c j : ℝ)) ⬝ᵥ xy.1 + (fun j ↦ (P.d j : ℝ)) ⬝ᵥ xy.2 := by
  rfl

@[simp]
lemma MixedIntegerProblem.objective_mk {n ℓ m : Type*} [Fintype n] [Fintype ℓ]
    (P : MixedIntegerProblem n ℓ m) (x : n → ℝ) (y : ℓ → ℝ) :
    P.objective (x, y) = (fun j ↦ (P.c j : ℝ)) ⬝ᵥ x + (fun j ↦ (P.d j : ℝ)) ⬝ᵥ y := by
  rfl

/-- LP relaxation feasible region `{(x, y) ∈ ℝ^n × ℝ^ℓ | A x + B y ≥ g, x ≥ 0, y ≥ 0}` of
`(eq:MIP)`. -/
def MixedIntegerProblem.lpRelaxation {n ℓ m : Type*} [Fintype n] [Fintype ℓ]
    (P : MixedIntegerProblem n ℓ m) : Set ((n → ℝ) × (ℓ → ℝ)) :=
  {xy | (∀ i, (P.g i : ℝ) ≤
      ((P.A.map (Int.cast : ℤ → ℝ)) *ᵥ xy.1) i + ((P.B.map (Int.cast : ℤ → ℝ)) *ᵥ xy.2) i) ∧
    (∀ j, 0 ≤ xy.1 j) ∧ ∀ j, 0 ≤ xy.2 j}

lemma MixedIntegerProblem.lpRelaxation_def {n ℓ m : Type*} [Fintype n] [Fintype ℓ]
    (P : MixedIntegerProblem n ℓ m) :
    P.lpRelaxation =
      {xy | (∀ i, (P.g i : ℝ) ≤
          ((P.A.map (Int.cast : ℤ → ℝ)) *ᵥ xy.1) i + ((P.B.map (Int.cast : ℤ → ℝ)) *ᵥ xy.2) i) ∧
        (∀ j, 0 ≤ xy.1 j) ∧ ∀ j, 0 ≤ xy.2 j} := by
  rfl

@[simp]
lemma MixedIntegerProblem.mem_lpRelaxation_iff {n ℓ m : Type*} [Fintype n] [Fintype ℓ]
    {P : MixedIntegerProblem n ℓ m} {xy : (n → ℝ) × (ℓ → ℝ)} :
    xy ∈ P.lpRelaxation ↔
      (∀ i, (P.g i : ℝ) ≤
        ((P.A.map (Int.cast : ℤ → ℝ)) *ᵥ xy.1) i + ((P.B.map (Int.cast : ℤ → ℝ)) *ᵥ xy.2) i) ∧
      (∀ j, 0 ≤ xy.1 j) ∧ ∀ j, 0 ≤ xy.2 j :=
  Iff.rfl

/-- Mixed-integer feasible set `X = {(x, y) | A x + B y ≥ g, x ≥ 0, y ≥ 0, y ∈ ℤ^ℓ}` of
`(eq:MIP)`. -/
def MixedIntegerProblem.feasibleSet {n ℓ m : Type*} [Fintype n] [Fintype ℓ]
    (P : MixedIntegerProblem n ℓ m) : Set ((n → ℝ) × (ℓ → ℝ)) :=
  {xy ∈ P.lpRelaxation | xy.2 ∈ intPoints ℓ}

lemma MixedIntegerProblem.feasibleSet_def {n ℓ m : Type*} [Fintype n] [Fintype ℓ]
    (P : MixedIntegerProblem n ℓ m) :
    P.feasibleSet = {xy ∈ P.lpRelaxation | xy.2 ∈ intPoints ℓ} := by
  rfl

@[simp]
lemma MixedIntegerProblem.mem_feasibleSet_iff {n ℓ m : Type*} [Fintype n] [Fintype ℓ]
    {P : MixedIntegerProblem n ℓ m} {xy : (n → ℝ) × (ℓ → ℝ)} :
    xy ∈ P.feasibleSet ↔ xy ∈ P.lpRelaxation ∧ xy.2 ∈ intPoints ℓ :=
  Iff.rfl

/-- Optimality of a mixed-integer feasible solution `(x*, y*)` for `(eq:MIP)`. -/
def MixedIntegerProblem.IsOptimal {n ℓ m : Type*} [Fintype n] [Fintype ℓ]
    (P : MixedIntegerProblem n ℓ m) (xy : (n → ℝ) × (ℓ → ℝ)) : Prop :=
  xy ∈ P.feasibleSet ∧ ∀ uv ∈ P.feasibleSet, P.objective xy ≤ P.objective uv

lemma MixedIntegerProblem.isOptimal_iff {n ℓ m : Type*} [Fintype n] [Fintype ℓ]
    {P : MixedIntegerProblem n ℓ m} {xy : (n → ℝ) × (ℓ → ℝ)} :
    P.IsOptimal xy ↔ xy ∈ P.feasibleSet ∧ ∀ uv ∈ P.feasibleSet, P.objective xy ≤ P.objective uv :=
  Iff.rfl

/-- Fixing an integer vector `y = z ∈ ℤ^ℓ` with `z ≥ 0` reduces `(x, y) ∈ X` to membership of `x`
in the integer-RHS polyhedron `P(A, g - B z)` (`section_introduction.tex:27-28`). -/
theorem MixedIntegerProblem.mem_feasibleSet_intCast_iff_mem_nonnegPolyhedron
    {n ℓ m : Type*} [Fintype n] [Fintype ℓ] (P : MixedIntegerProblem n ℓ m)
    (x : n → ℝ) (z : ℓ → ℤ) (hz : ∀ j, 0 ≤ z j) :
    (x, fun j ↦ (z j : ℝ)) ∈ P.feasibleSet ↔ x ∈ nonnegPolyhedron P.A (P.g - P.B *ᵥ z) := by
  have hBy : ∀ i, ((P.B.map (Int.cast : ℤ → ℝ)) *ᵥ fun j ↦ (z j : ℝ)) i = ((P.B *ᵥ z) i : ℝ) := by
    intro i
    simp [mulVec, dotProduct]
  constructor
  · rintro ⟨⟨hrow, hx0, _⟩, _⟩
    refine ⟨fun i ↦ ?_, hx0⟩
    have hi := hrow i
    rw [hBy i] at hi
    simp only [Pi.sub_apply, Int.cast_sub]
    linarith
  · rintro ⟨hrow, hx0⟩
    refine ⟨⟨fun i ↦ ?_, hx0, fun j ↦ Int.cast_nonneg_iff.mpr (hz j)⟩, intCast_mem_intPoints z⟩
    have hi := hrow i
    simp only [Pi.sub_apply, Int.cast_sub] at hi
    rw [hBy i]
    linarith

/-! ### Section 2: Basis lattices `Λ_{D⁻¹}`, Minkowski sum `Λ`, and dual lattice `Λ*` -/

/-- Stacked constraint matrix `[A; I_n] ∈ ℤ^{(m ⊕ n) × n}` whose invertible `n × n` row
submatrices `D` are the bases of `P(A, b)` (`section_roundingrules.tex:10-13`). -/
def basisSourceMatrix {m n : Type*} [DecidableEq n] (A : Matrix m n ℤ) : Matrix (m ⊕ n) n ℤ :=
  Matrix.fromRows A (1 : Matrix n n ℤ)

/-- Lattice `Λ_{D⁻¹} = {D⁻¹ λ | λ ∈ ℤ^n} ⊆ ℝ^n` generated by a non-singular `n × n` rational
matrix `D` (`section_roundingrules.tex:12-13`). -/
def basisLattice {n : Type*} [Fintype n] [DecidableEq n] (D : Matrix n n ℚ) :
    AddSubgroup (n → ℝ) where
  carrier := {x | ∃ lam : n → ℤ, ∀ j, x j = (((D⁻¹ *ᵥ fun k ↦ (lam k : ℚ)) j : ℚ) : ℝ)}
  add_mem' := by
    rintro x y ⟨lam₁, h₁⟩ ⟨lam₂, h₂⟩
    refine ⟨lam₁ + lam₂, fun j ↦ ?_⟩
    simp only [Pi.add_apply, h₁ j, h₂ j]
    have hq : ((D⁻¹ *ᵥ fun k ↦ (lam₁ k : ℚ)) j : ℚ) + ((D⁻¹ *ᵥ fun k ↦ (lam₂ k : ℚ)) j : ℚ) =
        (D⁻¹ *ᵥ fun k ↦ ((lam₁ k + lam₂ k : ℤ) : ℚ)) j := by
      simp [mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    exact_mod_cast hq
  zero_mem' := ⟨0, fun j ↦ by simp [mulVec, dotProduct]⟩
  neg_mem' := by
    rintro x ⟨lam, h⟩
    refine ⟨-lam, fun j ↦ ?_⟩
    simp only [Pi.neg_apply, h j]
    have hq : -((D⁻¹ *ᵥ fun k ↦ (lam k : ℚ)) j : ℚ) =
        (D⁻¹ *ᵥ fun k ↦ ((-lam k : ℤ) : ℚ)) j := by
      simp [mulVec, dotProduct, Finset.sum_neg_distrib]
    exact_mod_cast hq

/-- Minkowski sum `Λ = ∑_D Λ_{D⁻¹}` over all non-singular `n × n` row submatrices `D` of
`[A; I_n]` (`section_roundingrules.tex:14`). -/
def basisSumLattice {m n : Type*} [Fintype n] [DecidableEq n] (A : Matrix m n ℤ) :
    AddSubgroup (n → ℝ) :=
  ⨆ (r : n → m ⊕ n) (_ : IsUnit (((basisSourceMatrix A).submatrix r id).map
      (Int.cast : ℤ → ℚ)).det),
    basisLattice (((basisSourceMatrix A).submatrix r id).map (Int.cast : ℤ → ℚ))

/-- Dual subgroup `Λ* = {v ∈ ℝ^n | ∀ x ∈ Λ, vᵀ x ∈ ℤ}` of an additive subgroup `L ≤ ℝ^n`
(`section_roundingrules.tex:16`). -/
def dualLattice {n : Type*} [Fintype n] (L : AddSubgroup (n → ℝ)) : AddSubgroup (n → ℝ) where
  carrier := {v | ∀ x ∈ L, ∃ z : ℤ, (z : ℝ) = v ⬝ᵥ x}
  add_mem' := by
    rintro u v hu hv x hx
    obtain ⟨z₁, hz₁⟩ := hu x hx
    obtain ⟨z₂, hz₂⟩ := hv x hx
    refine ⟨z₁ + z₂, ?_⟩
    rw [Int.cast_add, add_dotProduct, hz₁, hz₂]
  zero_mem' := fun x _ ↦ ⟨0, by simp⟩
  neg_mem' := by
    rintro u hu x hx
    obtain ⟨z, hz⟩ := hu x hx
    refine ⟨-z, ?_⟩
    rw [Int.cast_neg, neg_dotProduct, hz]

/-- Every extreme point of `P(A, b)` belongs to at least one basis lattice `Λ_{D⁻¹}` and hence to
the Minkowski-sum lattice `Λ = basisSumLattice A`, independently of `b ∈ ℤ^m`
(`section_roundingrules.tex:10-15`). -/
theorem extremePoints_nonnegPolyhedron_subset_basisSumLattice
    {m n : Type*} [Finite m] [Fintype n] [DecidableEq n] (A : Matrix m n ℤ) (b : m → ℤ) :
    Set.extremePoints ℝ (nonnegPolyhedron A b) ⊆ (basisSumLattice A : Set (n → ℝ)) := by
  intro x hx
  classical
  let M : Matrix (m ⊕ n) n ℤ := Matrix.fromRows (-A) (-(1 : Matrix n n ℤ))
  let rhs : m ⊕ n → ℤ := Sum.elim (-b) 0
  have hP_eq : nonnegPolyhedron A b =
      (M.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun k ↦ (rhs k : ℝ)) := by
    ext y
    rw [mem_nonnegPolyhedron_iff, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
    have hmul_inl (i : m) : ((M.map (Int.cast : ℤ → ℝ)) *ᵥ y) (Sum.inl i) =
        -((A.map (Int.cast : ℤ → ℝ)) *ᵥ y) i := by
      simp [M, mulVec, dotProduct]
    have hmul_inr (j : n) : ((M.map (Int.cast : ℤ → ℝ)) *ᵥ y) (Sum.inr j) = -y j := by
      simp [M, mulVec, dotProduct, Matrix.one_apply, apply_ite]
    constructor
    · rintro ⟨h1, h2⟩ (i | j)
      · rw [hmul_inl]
        have hrhs : (rhs (Sum.inl i) : ℝ) = -(b i : ℝ) := by simp [rhs]
        rw [hrhs]
        exact neg_le_neg (h1 i)
      · rw [hmul_inr]
        have hrhs : (rhs (Sum.inr j) : ℝ) = 0 := by simp [rhs]
        rw [hrhs]
        exact neg_nonpos.mpr (h2 j)
    · intro h
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · have hi := h (Sum.inl i)
        have hrhs : (rhs (Sum.inl i) : ℝ) = -(b i : ℝ) := by simp [rhs]
        rw [hmul_inl, hrhs] at hi
        exact neg_le_neg_iff.mp hi
      · have hj := h (Sum.inr j)
        have hrhs : (rhs (Sum.inr j) : ℝ) = 0 := by simp [rhs]
        rw [hmul_inr, hrhs] at hj
        exact neg_nonpos.mp hj
  rw [hP_eq] at hx
  let M_ℝ : Matrix (m ⊕ n) n ℝ := M.map (Int.cast : ℤ → ℝ)
  let rhs_ℝ : m ⊕ n → ℝ := fun k ↦ (rhs k : ℝ)
  obtain ⟨-, hker⟩ := Matrix.mem_extremePoints_halfspacePolyhedron_iff.mp hx
  let I := {k : m ⊕ n // (M_ℝ *ᵥ x) k = rhs_ℝ k}
  let v : I → (n → ℝ) := fun k ↦ M_ℝ k.1
  have hspan_v : Submodule.span ℝ (Set.range v) = ⊤ := by
    by_contra hlt
    obtain ⟨φ, hφ_ne, hφ_bot⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hlt) inferInstance
    let w : n → ℝ := fun j ↦ φ (Pi.single j 1)
    have hdot (u : n → ℝ) : u ⬝ᵥ w = φ u := by
      conv_rhs => rw [pi_eq_sum_univ' u]
      simp only [dotProduct, w, map_sum, map_smul, smul_eq_mul]
    have hw_zero : w = 0 := hker w fun k hk ↦ by
      change M_ℝ k ⬝ᵥ w = 0
      rw [hdot (M_ℝ k)]
      have hmem : v ⟨k, hk⟩ ∈ Submodule.span ℝ (Set.range v) :=
        Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
      exact (Submodule.mem_bot ℝ).mp (hφ_bot ▸ Submodule.mem_map_of_mem hmem)
    refine hφ_ne (LinearMap.ext fun u ↦ ?_)
    rw [LinearMap.zero_apply, ← hdot u, hw_zero, dotProduct_zero]
  obtain ⟨κ, a, ha_inj, hspan_a, hli_a⟩ := exists_linearIndependent' ℝ v
  rw [hspan_v] at hspan_a
  have : Finite κ := Finite.of_injective a ha_inj
  have : Fintype κ := Fintype.ofFinite κ
  let b_κ : Module.Basis κ ℝ (n → ℝ) := Module.Basis.mk hli_a hspan_a.ge
  have hcard : Fintype.card n = Fintype.card κ := by
    rw [← Module.finrank_eq_card_basis (Pi.basisFun ℝ n), Module.finrank_eq_card_basis b_κ]
  let e : n ≃ κ := Fintype.equivOfCardEq hcard
  let b_n : Module.Basis n ℝ (n → ℝ) := b_κ.reindex e.symm
  let r : n → m ⊕ n := fun k ↦ (a (e k)).1
  have hr_act (k : n) : (M_ℝ *ᵥ x) (r k) = (rhs (r k) : ℝ) := (a (e k)).2
  have hb_n_apply (k : n) : b_n k = M_ℝ (r k) := by
    simp [b_n, b_κ, v, r]
  let B : Matrix n n ℤ := M.submatrix r id
  let B_ℝ : Matrix n n ℝ := B.map (Int.cast : ℤ → ℝ)
  let C : Matrix n n ℝ := Matrix.of fun row k ↦ b_n.repr (Pi.single row 1) k
  have hCB : C * B_ℝ = 1 := by
    refine Matrix.ext fun row j ↦ ?_
    have hsum := congrFun (b_n.sum_repr (Pi.single row 1)) j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb_n_apply, M_ℝ, map_apply,
      Pi.single_apply] at hsum
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [C, B_ℝ, B, of_apply, map_apply, submatrix_apply, id_eq, eq_comm] using hsum
  have hdet_B_ne : B.det ≠ 0 := by
    intro hdet0
    have hdet_real : B_ℝ.det = (B.det : ℝ) := by
      simpa [B_ℝ] using ((Int.castRingHom ℝ).map_det B).symm
    have h1 : (1 : ℝ) = C.det * B_ℝ.det := by
      rw [← det_one (n := n), ← hCB, det_mul]
    rw [hdet_real, hdet0, Int.cast_zero, mul_zero] at h1
    exact one_ne_zero h1
  let D_ℤ : Matrix n n ℤ := (basisSourceMatrix A).submatrix r id
  let D_ℚ : Matrix n n ℚ := D_ℤ.map (Int.cast : ℤ → ℚ)
  let D_ℝ : Matrix n n ℝ := D_ℤ.map (Int.cast : ℤ → ℝ)
  have hB_neg : B = -D_ℤ := by
    ext row j
    change M (r row) j = -basisSourceMatrix A (r row) j
    rcases hr : r row with i | j'
    · simp [M, basisSourceMatrix]
    · simp [M, basisSourceMatrix]
  have hdet_D_ne : D_ℤ.det ≠ 0 := by
    intro h0
    apply hdet_B_ne
    rw [hB_neg, det_neg, h0, mul_zero]
  have hD_ℚ_unit : IsUnit D_ℚ.det := by
    have hdet_cast : D_ℚ.det = (D_ℤ.det : ℚ) := by
      simpa [D_ℚ] using ((Int.castRingHom ℚ).map_det D_ℤ).symm
    rw [hdet_cast]
    exact IsUnit.mk0 _ (Int.cast_ne_zero.mpr hdet_D_ne)
  have hDx : D_ℝ *ᵥ x = fun row ↦ ((-rhs (r row) : ℤ) : ℝ) := by
    ext row
    have hrow : (M_ℝ *ᵥ x) (r row) = (rhs (r row) : ℝ) := hr_act row
    have hm : (M_ℝ *ᵥ x) (r row) = (B_ℝ *ᵥ x) row := by
      simp [B_ℝ, B, M_ℝ, mulVec, dotProduct]
    rw [hm] at hrow
    have hneg : (B_ℝ *ᵥ x) row = -(D_ℝ *ᵥ x) row := by
      simp [B_ℝ, D_ℝ, hB_neg, mulVec, dotProduct]
    rw [hneg] at hrow
    simp only [Int.cast_neg]
    linarith
  have hx_in_D : x ∈ basisLattice D_ℚ := by
    refine ⟨fun row ↦ -rhs (r row), fun j ↦ ?_⟩
    have hcast : D_ℝ = (Rat.castHom ℝ).mapMatrix D_ℚ := by
      ext row b'
      simp [D_ℝ, D_ℚ]
    have hinv_mul : ((Rat.castHom ℝ).mapMatrix D_ℚ⁻¹) * D_ℝ = 1 := by
      rw [hcast, ← map_mul, nonsing_inv_mul _ hD_ℚ_unit, map_one]
    have h1 := congrArg (((Rat.castHom ℝ).mapMatrix D_ℚ⁻¹) *ᵥ ·) hDx
    rw [mulVec_mulVec, hinv_mul, one_mulVec] at h1
    have hj := congrFun h1 j
    rw [hj]
    simp [mulVec, dotProduct]
  exact AddSubgroup.mem_iSup_of_mem r (AddSubgroup.mem_iSup_of_mem hD_ℚ_unit hx_in_D)

/-- **Split-cut lattice-freeness (`section_roundingrules.tex:16`).** For any additive subgroup
`L ≤ ℝ^n`, dual vector `v ∈ dualLattice L`, and integer `γ : ℤ`, the open split band
`{x ∈ ℝ^n | γ < vᵀ x ∧ vᵀ x < γ + 1}` is disjoint from `L`. -/
theorem openSplitBand_disjoint_of_mem_dualLattice {n : Type*} [Fintype n]
    {L : AddSubgroup (n → ℝ)} {v : n → ℝ} (hv : v ∈ dualLattice L) (γ : ℤ) :
    Disjoint {x : n → ℝ | (γ : ℝ) < v ⬝ᵥ x ∧ v ⬝ᵥ x < (γ : ℝ) + 1} (L : Set (n → ℝ)) := by
  rw [Set.disjoint_left]
  rintro x ⟨hgt, hlt⟩ hxL
  obtain ⟨z, hz⟩ := hv x hxL
  rw [← hz] at hgt hlt
  have h1 : γ < z := Int.cast_lt.mp hgt
  have h2 : z < γ + 1 := by exact_mod_cast hlt
  omega

/-- **General dual-lattice strict-inequality rounding (`Eq:strictIneq`, `Ineq:LatticeApproach1`).**
If `μ > 0` satisfies `(μ : ℝ) • u ∈ dualLattice L`, then on `L`, `uᵀ x > γ` is equivalent to
`uᵀ x ≥ (⌊μ * γ⌋ + 1) / μ`. -/
theorem lattice_strict_gt_iff_rounded_ge {n : Type*} [Fintype n] {L : AddSubgroup (n → ℝ)}
    {u : n → ℤ} {μ : ℝ} (hμ : 0 < μ)
    (hdual : (μ • fun j ↦ (u j : ℝ)) ∈ dualLattice L) (γ : ℝ) {x : n → ℝ} (hx : x ∈ L) :
    γ < (fun j ↦ (u j : ℝ)) ⬝ᵥ x ↔
      ((⌊μ * γ⌋ + 1 : ℤ) : ℝ) / μ ≤ (fun j ↦ (u j : ℝ)) ⬝ᵥ x := by
  obtain ⟨z, hz⟩ := hdual x hx
  have hdot : (μ • fun j ↦ (u j : ℝ)) ⬝ᵥ x = μ * ((fun j ↦ (u j : ℝ)) ⬝ᵥ x) := by
    simp [smul_dotProduct]
  rw [hdot] at hz
  rw [div_le_iff₀ hμ, mul_comm _ μ, ← hz, Int.cast_le, Int.add_one_le_iff, Int.floor_lt, hz]
  exact ⟨fun h ↦ mul_lt_mul_of_pos_left h hμ, fun h ↦ lt_of_mul_lt_mul_left h hμ.le⟩

/-- `scaledIntPoints Δ n` as an additive subgroup `1/Δ ℤ^n ≤ ℝ^n`. -/
def scaledIntSubgroup (Δ : ℕ) (n : Type*) : AddSubgroup (n → ℝ) where
  carrier := Pi.scaledIntPoints Δ n
  add_mem' := by
    intro x y hx hy
    rw [Pi.mem_scaledIntPoints_iff] at hx hy ⊢
    intro j
    obtain ⟨zx, hzx⟩ := hx j
    obtain ⟨zy, hzy⟩ := hy j
    refine ⟨zx + zy, ?_⟩
    push_cast
    simp only [Pi.add_apply]
    linarith
  zero_mem' := Pi.mem_scaledIntPoints_iff.mpr fun j ↦ ⟨0, by simp⟩
  neg_mem' := by
    intro x hx
    rw [Pi.mem_scaledIntPoints_iff] at hx ⊢
    intro j
    obtain ⟨z, hz⟩ := hx j
    refine ⟨-z, ?_⟩
    push_cast
    simp only [Pi.neg_apply]
    linarith

/-- If `A ∈ ℤ^{m × n}` is `Δ`-regular, then the basis-sum lattice `Λ = basisSumLattice A` is
contained in `Λ_Δ = 1/Δ ℤ^n` (`section_roundingrules.tex:41`). -/
theorem basisSumLattice_subset_scaledIntPoints {m n : Type*} [Fintype n] [DecidableEq n]
    {Δ : ℕ} {A : Matrix m n ℤ} (hA : (A.map (Int.cast : ℤ → ℚ)).IsDeltaRegular Δ) :
    (basisSumLattice A : Set (n → ℝ)) ⊆ Pi.scaledIntPoints Δ n := by
  have hle : basisSumLattice A ≤ scaledIntSubgroup Δ n := by
    refine iSup_le fun r ↦ iSup_le fun hdet ↦ ?_
    rintro x ⟨lam, hlam⟩
    change x ∈ Pi.scaledIntPoints Δ n
    rw [Pi.mem_scaledIntPoints_iff]
    intro j
    have hsrc : ((basisSourceMatrix A).map (Int.cast : ℤ → ℚ)).IsDeltaRegular Δ :=
      hA.fromRows_one_int
    let e : Fin (Fintype.card n) ≃ n := Fintype.equivFin n |>.symm
    let r' : Fin (Fintype.card n) → m ⊕ n := r ∘ e
    let c' : Fin (Fintype.card n) → n := e
    let D_ℚ : Matrix n n ℚ := ((basisSourceMatrix A).submatrix r id).map (Int.cast : ℤ → ℚ)
    let R_ℚ : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℚ :=
      ((basisSourceMatrix A).map (Int.cast : ℤ → ℚ)).submatrix r' c'
    have hR_eq : R_ℚ = D_ℚ.reindex e.symm e.symm := by
      ext a b
      simp [R_ℚ, D_ℚ, r', c']
    have hR_unit : IsUnit R_ℚ.det := by
      rw [hR_eq, det_reindex_self]
      exact hdet
    have hD_int : ∀ k : n, ∃ z : ℤ, (z : ℚ) = (Δ : ℚ) * D_ℚ⁻¹ j k := by
      intro k
      obtain ⟨z, hz⟩ := (Matrix.isDeltaRegular_iff.mp hsrc).2
        (Fintype.card n) r' c' hR_unit (e.symm j) (e.symm k)
      refine ⟨z, ?_⟩
      have hinv : R_ℚ⁻¹ (e.symm j) (e.symm k) = D_ℚ⁻¹ j k := by
        have hinv_mat : R_ℚ⁻¹ = D_ℚ⁻¹.reindex e.symm e.symm := by
          apply Matrix.inv_eq_right_inv
          ext a b
          change ∑ l, R_ℚ a l * D_ℚ⁻¹ (e l) (e b) = if a = b then 1 else 0
          have hm := congrFun (congrFun (Matrix.mul_nonsing_inv D_ℚ hdet) (e a)) (e b)
          change ∑ x, D_ℚ (e a) x * D_ℚ⁻¹ x (e b) = if e a = e b then 1 else 0 at hm
          have hsum : ∑ l, R_ℚ a l * D_ℚ⁻¹ (e l) (e b) = ∑ x, D_ℚ (e a) x * D_ℚ⁻¹ x (e b) := by
            refine Fintype.sum_equiv e _ _ fun l ↦ ?_
            simp [R_ℚ, D_ℚ, r', c']
          rw [hsum, hm]
          by_cases hab : a = b
          · subst hab; simp
          · have hne : e a ≠ e b := fun h ↦ hab (e.injective h)
            simp [hab, hne]
        rw [hinv_mat]
        simp
      simpa [R_ℚ, hinv] using hz
    choose z hz using hD_int
    refine ⟨∑ k : n, z k * lam k, ?_⟩
    rw [hlam j]
    have hq : ((∑ k : n, z k * lam k : ℤ) : ℚ) =
        (Δ : ℚ) * (D_ℚ⁻¹ *ᵥ fun k ↦ (lam k : ℚ)) j := by
      simp only [Int.cast_sum, Int.cast_mul, mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hz k]
      ring
    exact_mod_cast hq
  exact hle

/-- For every integer vector `u ∈ ℤ^n`, `Δ • u` belongs to the dual lattice `Λ_Δ*` of
`1/Δ ℤ^n` (`section_roundingrules.tex:42-44`), yielding rounded inequality
`(Ineq:LatticeApproach2)`. -/
theorem delta_smul_mem_dualLattice_scaledIntPoints (Δ : ℕ) {n : Type*} [Fintype n] (u : n → ℤ) :
    ((Δ : ℝ) • fun j ↦ (u j : ℝ)) ∈ dualLattice (scaledIntSubgroup Δ n) := by
  intro x hx
  obtain ⟨z, hz⟩ := Pi.scaledIntPoints_dotProduct_mem_int hx u
  refine ⟨z, ?_⟩
  simpa [smul_dotProduct] using hz

/-- Antitonicity of `dualLattice` (`section_roundingrules.tex:42`): if `L₁ ≤ L₂`, then
`dualLattice L₂ ≤ dualLattice L₁`. -/
theorem dualLattice_anti {n : Type*} [Fintype n] {L₁ L₂ : AddSubgroup (n → ℝ)} (h : L₁ ≤ L₂) :
    dualLattice L₂ ≤ dualLattice L₁ :=
  fun _ hv x hx ↦ hv x (h hx)

/-- Under `Δ`-regularity of `A`, `dualLattice (scaledIntSubgroup Δ n) ≤
dualLattice (basisSumLattice A)` (`Λ_Δ* ⊆ Λ*`, `section_roundingrules.tex:42`). -/
theorem dualLattice_scaledIntSubgroup_le_dualLattice_basisSumLattice
    {m n : Type*} [Fintype n] [DecidableEq n] {Δ : ℕ} {A : Matrix m n ℤ}
    (hA : (A.map (Int.cast : ℤ → ℚ)).IsDeltaRegular Δ) :
    dualLattice (scaledIntSubgroup Δ n) ≤ dualLattice (basisSumLattice A) :=
  dualLattice_anti (basisSumLattice_subset_scaledIntPoints hA)

/-- Exact characterization `Λ_Δ* = Δ ℤ^n` (`section_roundingrules.tex:42`): for `0 < Δ`, a vector
`v ∈ ℝ^n` belongs to `dualLattice (scaledIntSubgroup Δ n)` if and only if every coordinate `v j` is
an integer multiple of `Δ`. -/
theorem mem_dualLattice_scaledIntSubgroup_iff {n : Type*} [Fintype n]
    {Δ : ℕ} (hΔ : 0 < Δ) {v : n → ℝ} :
    v ∈ dualLattice (scaledIntSubgroup Δ n) ↔ ∀ j : n, ∃ z : ℤ, v j = (Δ : ℝ) * (z : ℝ) := by
  classical
  have hΔ_ne : (Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hΔ.ne'
  constructor
  · intro hv j
    let e : n → ℝ := Pi.single j ((Δ : ℝ)⁻¹)
    have he : e ∈ scaledIntSubgroup Δ n := by
      change e ∈ Pi.scaledIntPoints Δ n
      rw [Pi.mem_scaledIntPoints_iff]
      intro k
      by_cases hkj : k = j
      · subst hkj
        exact ⟨1, by simp [e, mul_inv_cancel₀ hΔ_ne]⟩
      · exact ⟨0, by simp [e, hkj]⟩
    obtain ⟨z, hz⟩ := hv e he
    have hdot : v ⬝ᵥ e = v j * (Δ : ℝ)⁻¹ := by
      simp [e]
    rw [hdot] at hz
    refine ⟨z, ?_⟩
    calc
      v j = (v j * (Δ : ℝ)⁻¹) * (Δ : ℝ) := by rw [mul_assoc, inv_mul_cancel₀ hΔ_ne, mul_one]
      _ = (Δ : ℝ) * (z : ℝ) := by rw [← hz, mul_comm]
  · intro hv
    choose z hz using hv
    have hv_eq : v = (Δ : ℝ) • fun j ↦ (z j : ℝ) := by
      ext j
      exact hz j
    rw [hv_eq]
    exact delta_smul_mem_dualLattice_scaledIntPoints Δ z

private lemma smul_mem_nonnegPolyhedron_iff {m n : Type*} [Fintype n]
    {Δ : ℕ} (hΔ : 0 < Δ) (A : Matrix m n ℤ) (b : m → ℤ) (z : n → ℝ) :
    z ∈ nonnegPolyhedron A b ↔ (Δ : ℝ) • z ∈ nonnegPolyhedron A ((Δ : ℤ) • b) := by
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
  rw [mem_nonnegPolyhedron_iff, mem_nonnegPolyhedron_iff]
  constructor
  · rintro ⟨hrow, hz0⟩
    refine ⟨fun i ↦ ?_, fun j ↦ mul_nonneg hΔ_pos.le (hz0 j)⟩
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, Int.cast_mul,
      Int.cast_natCast]
    exact mul_le_mul_of_nonneg_left (hrow i) hΔ_pos.le
  · rintro ⟨hrow, hz0⟩
    refine ⟨fun i ↦ ?_, fun j ↦ nonneg_of_mul_nonneg_right (hz0 j) hΔ_pos⟩
    have hi := hrow i
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, Int.cast_mul,
      Int.cast_natCast] at hi
    exact le_of_mul_le_mul_left hi hΔ_pos

/-- **Appa–Kotnyek vertex-integrality characterization (`section_roundingrules.tex:39-40`,
Appa & Kotnyek 2004, Theorem 17).** For `0 < Δ` and an integer matrix `A : Matrix m n ℤ` over
finite index types, every extreme point of `P(A, Δ • b)` is integral for every integer vector
`b : m → ℤ` if and only if `A` is `Δ`-regular. -/
theorem appa_kotnyek_extremePoints_integral_iff_isDeltaRegular
    {m n : Type*} [Finite m] [Fintype n] {Δ : ℕ} (hΔ : 0 < Δ) (A : Matrix m n ℤ) :
    (∀ b : m → ℤ, Set.extremePoints ℝ (nonnegPolyhedron A ((Δ : ℤ) • b)) ⊆ intPoints n) ↔
      (A.map (Int.cast : ℤ → ℚ)).IsDeltaRegular Δ := by
  have hΔ_pos_R : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
  have hΔ_ne_R : (Δ : ℝ) ≠ 0 := hΔ_pos_R.ne'
  have hΔ_pos_Q : (0 : ℚ) < (Δ : ℚ) := Nat.cast_pos.mpr hΔ
  constructor
  · intro hext
    rw [Matrix.isDeltaRegular_iff]
    refine ⟨hΔ, fun k r c hdet i₀ j₀ ↦ ?_⟩
    classical
    let R_ℚ : Matrix (Fin k) (Fin k) ℚ := (A.map (Int.cast : ℤ → ℚ)).submatrix r c
    let R_ℤ : Matrix (Fin k) (Fin k) ℤ := A.submatrix r c
    have hr_inj : Function.Injective r := by
      intro a₁ a₂ hab
      by_contra hne
      exact hdet.ne_zero (Matrix.det_zero_of_row_eq hne (by ext col; simp [hab]))
    have hc_inj : Function.Injective c := by
      intro a₁ a₂ hab
      by_contra hne
      exact hdet.ne_zero (Matrix.det_zero_of_column_eq hne (fun row ↦ by simp [hab]))
    let y₀ : Fin k → ℚ := fun a ↦ R_ℚ⁻¹ a j₀
    have hy₀_mul (p : Fin k) : (R_ℚ *ᵥ y₀) p = if p = j₀ then 1 else 0 := by
      simpa [mulVec, dotProduct, y₀, Matrix.mul_apply, Matrix.one_apply] using
        congrFun (congrFun (Matrix.mul_nonsing_inv R_ℚ hdet) p) j₀
    let u : Fin k → ℤ := fun a ↦ ⌈|y₀ a|⌉ + 1
    let v : Fin k → ℚ := fun a ↦ y₀ a + (u a : ℚ)
    have hv_nonneg (a : Fin k) : 0 ≤ v a := by
      have h1 : -|y₀ a| ≤ y₀ a := neg_abs_le (y₀ a)
      have h2 : |y₀ a| ≤ (⌈|y₀ a|⌉ : ℚ) := Int.le_ceil |y₀ a|
      dsimp only [v, u]
      push_cast
      linarith
    let x_ℚ : n → ℚ := fun j ↦ if h : ∃ a : Fin k, c a = j then (Δ : ℚ) * v h.choose else 0
    have hx_c (a : Fin k) : x_ℚ (c a) = (Δ : ℚ) * v a := by
      have hex : ∃ a' : Fin k, c a' = c a := ⟨a, rfl⟩
      simp only [x_ℚ, dite_eq_left hex]
      rw [hc_inj hex.choose_spec]
    let rhs_c : Fin k → ℤ := fun p ↦ (if p = j₀ then 1 else 0) + (R_ℤ *ᵥ u) p
    have hAx_r (p : Fin k) :
        ((A.map (Int.cast : ℤ → ℚ)) *ᵥ x_ℚ) (r p) = (Δ : ℚ) * (rhs_c p : ℚ) := by
      have hsupp : ∑ j : n, (A (r p) j : ℚ) * x_ℚ j =
          ∑ j ∈ Finset.univ.image c, (A (r p) j : ℚ) * x_ℚ j := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
        have hnot : ¬ ∃ a : Fin k, c a = j := by
          rintro ⟨a, rfl⟩
          exact hj (Finset.mem_image_of_mem c (Finset.mem_univ a))
        simp [x_ℚ, hnot]
      change ∑ j : n, (A (r p) j : ℚ) * x_ℚ j = (Δ : ℚ) * (rhs_c p : ℚ)
      rw [hsupp, Finset.sum_image (fun _ _ _ _ hab ↦ hc_inj hab)]
      have hterm : ∑ a : Fin k, (A (r p) (c a) : ℚ) * x_ℚ (c a) =
          (Δ : ℚ) * ((R_ℚ *ᵥ y₀) p + ∑ a : Fin k, R_ℚ p a * (u a : ℚ)) := by
        simp only [hx_c, v, mulVec, dotProduct, R_ℚ, submatrix_apply, map_apply, Finset.mul_sum,
          mul_add, Finset.sum_add_distrib]
        congr 1 <;> refine Finset.sum_congr rfl fun a _ ↦ by ring
      rw [hterm, hy₀_mul p]
      congr 1
      simp [rhs_c, R_ℤ, R_ℚ, mulVec, dotProduct]
    let b : m → ℤ := fun i ↦
      if h : ∃ p : Fin k, r p = i then rhs_c h.choose
      else ⌊(((A.map (Int.cast : ℤ → ℚ)) *ᵥ x_ℚ) i) / (Δ : ℚ)⌋
    have hb_r (p : Fin k) : b (r p) = rhs_c p := by
      have hex : ∃ p' : Fin k, r p' = r p := ⟨p, rfl⟩
      simp only [b, dite_eq_left hex]
      rw [hr_inj hex.choose_spec]
    let x : n → ℝ := fun j ↦ (x_ℚ j : ℝ)
    have hAx_cast (i : m) :
        ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i = (((A.map (Int.cast : ℤ → ℚ)) *ᵥ x_ℚ) i : ℝ) := by
      simp [x, mulVec, dotProduct]
    have hx_poly : x ∈ nonnegPolyhedron A ((Δ : ℤ) • b) := by
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · rw [hAx_cast i, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
        by_cases hi : ∃ p : Fin k, r p = i
        · obtain ⟨p, rfl⟩ := hi
          rw [hb_r p, hAx_r p]
          push_cast
          exact le_rfl
        · have hbi : b i = ⌊(((A.map (Int.cast : ℤ → ℚ)) *ᵥ x_ℚ) i) / (Δ : ℚ)⌋ := dite_eq_right hi
          have hfl : (b i : ℚ) ≤ (((A.map (Int.cast : ℤ → ℚ)) *ᵥ x_ℚ) i) / (Δ : ℚ) := by
            rw [hbi]
            exact Int.floor_le _
          have hmul : (Δ : ℚ) * (b i : ℚ) ≤ ((A.map (Int.cast : ℤ → ℚ)) *ᵥ x_ℚ) i := by
            rw [mul_comm]
            exact (le_div_iff₀ hΔ_pos_Q).mp hfl
          exact_mod_cast hmul
      · dsimp only [x, x_ℚ]
        split_ifs with h
        · exact Rat.cast_nonneg.mpr (mul_nonneg hΔ_pos_Q.le (hv_nonneg _))
        · simp
    have hx_ext : x ∈ Set.extremePoints ℝ (nonnegPolyhedron A ((Δ : ℤ) • b)) := by
      rw [mem_extremePoints_iff_left]
      refine ⟨hx_poly, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
      obtain ⟨α₀, β₀, hα₀, hβ₀, hcomb⟩ := mem_openSegment_iff_div.mp hseg
      set α : ℝ := α₀ / (α₀ + β₀)
      set β : ℝ := β₀ / (α₀ + β₀)
      have hα_pos : 0 < α := div_pos hα₀ (add_pos hα₀ hβ₀)
      have hβ_pos : 0 < β := div_pos hβ₀ (add_pos hα₀ hβ₀)
      have hαβ : α + β = 1 := by
        dsimp only [α, β]
        rw [← add_div, div_self (add_pos hα₀ hβ₀).ne']
      have hcomb_pt (j : n) : α * x₁ j + β * x₂ j = x j := by
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hcomb j
      have hx₁_out (j : n) (hj : ¬ ∃ a : Fin k, c a = j) : x₁ j = x j := by
        have hxj : x j = 0 := by simp [x, x_ℚ, hj]
        have hx₁0 := hx₁.2 j
        have hx₂0 := hx₂.2 j
        have hcj := hcomb_pt j
        rw [hxj] at hcj ⊢
        nlinarith
      have hrow_eq (p : Fin k) :
          ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x₁) (r p) = ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) (r p) := by
        have hge₁ := hx₁.1 (r p)
        have hge₂ := hx₂.1 (r p)
        have heq_x : ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) (r p) = (((Δ : ℤ) • b) (r p) : ℝ) := by
          rw [hAx_cast (r p), hAx_r p, Pi.smul_apply, hb_r p, smul_eq_mul]
          push_cast
          rfl
        rw [← heq_x] at hge₁ hge₂
        have hlin : α * ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x₁) (r p) +
            β * ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x₂) (r p) =
            ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) (r p) := by
          have hmv : ((A.map (Int.cast : ℤ → ℝ)) *ᵥ (α • x₁ + β • x₂)) (r p) =
              ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) (r p) := by rw [hcomb]
          simpa [mulVec_add, mulVec_smul] using hmv
        by_contra hne
        have hlt₁ : ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) (r p) <
            ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x₁) (r p) := lt_of_le_of_ne hge₁ (Ne.symm hne)
        have hm₁ := mul_lt_mul_of_pos_left hlt₁ hα_pos
        have hm₂ := mul_le_mul_of_nonneg_left hge₂ hβ_pos.le
        have hsum : (α + β) * ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) (r p) <
            α * ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x₁) (r p) +
            β * ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x₂) (r p) := by linarith
        rw [hαβ, one_mul, hlin] at hsum
        exact lt_irrefl _ hsum
      let d : Fin k → ℝ := fun a ↦ x₁ (c a) - x (c a)
      let R_ℝ : Matrix (Fin k) (Fin k) ℝ := (Rat.castHom ℝ).mapMatrix R_ℚ
      have hRd : R_ℝ *ᵥ d = 0 := by
        ext p
        have hdiff : ∑ j : n, (A (r p) j : ℝ) * (x₁ j - x j) = 0 := by
          have h1 := sub_eq_zero.mpr (hrow_eq p)
          simpa [mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib] using h1
        have hsupp : ∑ j : n, (A (r p) j : ℝ) * (x₁ j - x j) =
            ∑ j ∈ Finset.univ.image c, (A (r p) j : ℝ) * (x₁ j - x j) := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
          have hnot : ¬ ∃ a : Fin k, c a = j := by
            rintro ⟨a, rfl⟩
            exact hj (Finset.mem_image_of_mem c (Finset.mem_univ a))
          rw [hx₁_out j hnot, sub_self, mul_zero]
        rw [hsupp, Finset.sum_image (fun _ _ _ _ hab ↦ hc_inj hab)] at hdiff
        simpa [R_ℝ, R_ℚ, d, mulVec, dotProduct] using hdiff
      have hinv_R : ((Rat.castHom ℝ).mapMatrix R_ℚ⁻¹) * R_ℝ = 1 := by
        rw [← map_mul, Matrix.nonsing_inv_mul _ hdet, map_one]
      have hd0 : d = 0 := by
        calc
          d = (1 : Matrix (Fin k) (Fin k) ℝ) *ᵥ d := (one_mulVec d).symm
          _ = (((Rat.castHom ℝ).mapMatrix R_ℚ⁻¹) * R_ℝ) *ᵥ d := by rw [hinv_R]
          _ = ((Rat.castHom ℝ).mapMatrix R_ℚ⁻¹) *ᵥ (R_ℝ *ᵥ d) := (mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hRd, mulVec_zero]
      ext j
      by_cases hj : ∃ a : Fin k, c a = j
      · obtain ⟨a, rfl⟩ := hj
        exact sub_eq_zero.mp (congrFun hd0 a)
      · exact hx₁_out j hj
    obtain ⟨z₁, hz₁⟩ := mem_intPoints_iff.mp (hext b hx_ext) (c i₀)
    have hxc_val : x (c i₀) = (((Δ : ℚ) * (R_ℚ⁻¹ i₀ j₀ + (u i₀ : ℚ)) : ℚ) : ℝ) := by
      change (x_ℚ (c i₀) : ℝ) = _
      rw [hx_c i₀]
    rw [hxc_val] at hz₁
    have hz₁_Q : (z₁ : ℚ) = (Δ : ℚ) * (R_ℚ⁻¹ i₀ j₀ + (u i₀ : ℚ)) := by exact_mod_cast hz₁
    refine ⟨z₁ - (Δ : ℤ) * u i₀, ?_⟩
    push_cast
    linarith
  · intro hA b x hx
    let y : n → ℝ := (Δ : ℝ)⁻¹ • x
    have hy_ext : y ∈ Set.extremePoints ℝ (nonnegPolyhedron A b) := by
      rw [mem_extremePoints_iff_left] at hx ⊢
      have hxy : (Δ : ℝ) • y = x := smul_inv_smul₀ hΔ_ne_R x
      refine ⟨(smul_mem_nonnegPolyhedron_iff hΔ A b y).mpr (hxy ▸ hx.1),
        fun y₁ hy₁ y₂ hy₂ hy_seg ↦ ?_⟩
      obtain ⟨α₀, β₀, hα₀, hβ₀, hcomb⟩ := mem_openSegment_iff_div.mp hy_seg
      have hx_seg : x ∈ openSegment ℝ ((Δ : ℝ) • y₁) ((Δ : ℝ) • y₂) := by
        rw [mem_openSegment_iff_div]
        refine ⟨α₀, β₀, hα₀, hβ₀, ?_⟩
        calc
          (α₀ / (α₀ + β₀)) • ((Δ : ℝ) • y₁) + (β₀ / (α₀ + β₀)) • ((Δ : ℝ) • y₂)
              = (Δ : ℝ) • ((α₀ / (α₀ + β₀)) • y₁ + (β₀ / (α₀ + β₀)) • y₂) := by
                rw [smul_add, smul_comm (Δ : ℝ), smul_comm (Δ : ℝ)]
          _ = (Δ : ℝ) • y := by rw [hcomb]
          _ = x := hxy
      have heq_smul := hx.2 _ ((smul_mem_nonnegPolyhedron_iff hΔ A b y₁).mp hy₁)
        _ ((smul_mem_nonnegPolyhedron_iff hΔ A b y₂).mp hy₂) hx_seg
      calc
        y₁ = (Δ : ℝ)⁻¹ • ((Δ : ℝ) • y₁) := (inv_smul_smul₀ hΔ_ne_R y₁).symm
        _ = (Δ : ℝ)⁻¹ • x := by rw [heq_smul]
        _ = y := rfl
    have hy_grid : y ∈ Pi.scaledIntPoints Δ n := by
      rw [nonnegPolyhedron_def] at hy_ext
      exact hA.extremePoints_nonnegHalfspace_subset_scaledIntPoints b hy_ext
    rw [mem_intPoints_iff]
    intro j
    obtain ⟨z, hz⟩ := Pi.mem_scaledIntPoints_iff.mp hy_grid j
    refine ⟨z, ?_⟩
    simpa [y, mul_inv_cancel_left₀ hΔ_ne_R] using hz

/-- Every integer matrix `A ∈ ℤ^{m × n}` and integer cut vector `u ∈ ℤ^n` admit a positive scale
`μ > 0` such that `μ • u ∈ dualLattice (basisSumLattice A)` (`Ineq:LatticeApproach1`,
`section_roundingrules.tex:30-35`). -/
theorem exists_pos_smul_mem_dualLattice_basisSumLattice
    {m n : Type*} [Finite m] [Fintype n] [DecidableEq n] (A : Matrix m n ℤ) (u : n → ℤ) :
    ∃ μ : ℝ, 0 < μ ∧ (μ • fun j ↦ (u j : ℝ)) ∈ dualLattice (basisSumLattice A) := by
  have := Fintype.ofFinite m
  refine ⟨(A.hadamardDeltaBound : ℝ), Nat.cast_pos.mpr A.hadamardDeltaBound_pos, fun x hx ↦ ?_⟩
  have hsub := basisSumLattice_subset_scaledIntPoints A.isDeltaRegular_hadamardDeltaBound
  exact delta_smul_mem_dualLattice_scaledIntPoints A.hadamardDeltaBound u x (hsub hx)

/-- Definition 2.1 (`Definition:DeltaRegular:minimal`): minimal `Δ`-regularity of a rational
matrix `A`. -/
abbrev IsMinimalDeltaRegular {m n : Type*} (Δ : ℕ) (A : Matrix m n ℚ) : Prop :=
  Matrix.IsMinimalDeltaRegular Δ A

/-- Scaling remark preceding Definition 2.1 (`section_roundingrules.tex:50`): if `A` is
`Δ`-regular, then `A` is `(s * Δ)`-regular for every positive natural number `s`. -/
theorem isDeltaRegular_mul_of_pos {m n : Type*} {Δ s : ℕ} {A : Matrix m n ℚ}
    (hA : A.IsDeltaRegular Δ) (hs : 0 < s) : A.IsDeltaRegular (s * Δ) :=
  hA.mul hs

/-! ### Figure 1 (`fig:example-rounding`): Concrete `2`-regular polyhedron and rounded cut -/

/-- The `3 × 2` constraint matrix `A` from Figure 1 (`section_roundingrules.tex:58-61`). -/
def fig1Matrix : Matrix (Fin 3) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -1 | 0, 1 => -1
    | 1, 0 => -1 | 1, 1 => 1
    | 2, 0 => 0  | 2, 1 => -2

/-- The right-hand side `b = (-5, -2, -5)ᵀ` from Figure 1 (`section_roundingrules.tex:61`). -/
def fig1Rhs : Fin 3 → ℤ
  | 0 => -5
  | 1 => -2
  | 2 => -5

/-- `fig1Matrix` is minimal `2`-regular (`section_roundingrules.tex:63`). -/
theorem isMinimalDeltaRegular_fig1 :
    (fig1Matrix.map (Int.cast : ℤ → ℚ)).IsMinimalDeltaRegular 2 := by
  have hreg2 : (fig1Matrix.map (Int.cast : ℤ → ℚ)).IsDeltaRegular 2 := by
    apply Matrix.isDeltaRegular_of_submatrix_det_dvd (by decide : 0 < 2) fig1Matrix
    intro k
    match k with
    | 0 =>
      intro r c _
      simp
    | 1 =>
      intro r c hdet_ne
      have hdet1 : (fig1Matrix.submatrix r c).det = fig1Matrix (r 0) (c 0) :=
        Matrix.det_fin_one _
      rw [hdet1] at hdet_ne ⊢
      revert hdet_ne
      generalize r 0 = i₀
      generalize c 0 = j₀
      fin_cases i₀ <;> fin_cases j₀ <;> decide
    | 2 =>
      intro r c hdet_ne
      have hdet2 : (fig1Matrix.submatrix r c).det =
          fig1Matrix (r 0) (c 0) * fig1Matrix (r 1) (c 1) -
          fig1Matrix (r 0) (c 1) * fig1Matrix (r 1) (c 0) :=
        Matrix.det_fin_two _
      rw [hdet2] at hdet_ne ⊢
      revert hdet_ne
      generalize r 0 = i₀
      generalize r 1 = i₁
      generalize c 0 = j₀
      generalize c 1 = j₁
      fin_cases i₀ <;> fin_cases i₁ <;> fin_cases j₀ <;> fin_cases j₁ <;> decide
    | k' + 3 =>
      intro r c hdet_ne
      exfalso
      apply hdet_ne
      obtain ⟨a, b, hab, hc_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
      exact Matrix.det_zero_of_column_eq hab fun i ↦ by simp [hc_eq]
  rw [Matrix.isMinimalDeltaRegular_iff]
  refine ⟨hreg2, fun s hs hreg ↦ ?_⟩
  have hdvd := Matrix.natAbs_entry_dvd_of_isDeltaRegular hreg (i := 2) (j := 1) (by decide)
  have hdvd2 : 2 ∣ s := by simpa [fig1Matrix] using hdvd
  exact Nat.not_le_of_lt hs (Nat.le_of_dvd hreg.pos hdvd2)

/-- Every extreme point of `P(fig1Matrix, fig1Rhs)` belongs to `Λ_2 = 1/2 ℤ²`, and all five
plotted vertices `(0,0)`, `(2,0)`, `(7/2, 3/2)`, `(5/2, 5/2)`, `(0, 5/2)` of Figure 1 belong to
`P(fig1Matrix, fig1Rhs) ∩ 1/2 ℤ²` (`section_roundingrules.tex:64-66, 106`). -/
theorem fig1Vertices_subset_scaledIntPoints :
    Set.extremePoints ℝ (nonnegPolyhedron fig1Matrix fig1Rhs) ⊆ Pi.scaledIntPoints 2 (Fin 2) ∧
    (![(0 : ℝ), 0] ∈ nonnegPolyhedron fig1Matrix fig1Rhs ∩ Pi.scaledIntPoints 2 (Fin 2)) ∧
    (![(2 : ℝ), 0] ∈ nonnegPolyhedron fig1Matrix fig1Rhs ∩ Pi.scaledIntPoints 2 (Fin 2)) ∧
    (![(7 / 2 : ℝ), 3 / 2] ∈ nonnegPolyhedron fig1Matrix fig1Rhs ∩ Pi.scaledIntPoints 2 (Fin 2)) ∧
    (![(5 / 2 : ℝ), 5 / 2] ∈ nonnegPolyhedron fig1Matrix fig1Rhs ∩ Pi.scaledIntPoints 2 (Fin 2)) ∧
    (![(0 : ℝ), 5 / 2] ∈ nonnegPolyhedron fig1Matrix fig1Rhs ∩ Pi.scaledIntPoints 2 (Fin 2)) := by
  have hreg2 := (Matrix.isMinimalDeltaRegular_iff.mp isMinimalDeltaRegular_fig1).1
  refine ⟨hreg2.extremePoints_nonnegHalfspace_subset_scaledIntPoints fig1Rhs,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨fun i ↦ ?_, fun j ↦ ?_⟩, Pi.mem_scaledIntPoints_iff.mpr fun j ↦ ?_⟩
    · fin_cases i <;> norm_num [fig1Matrix, fig1Rhs, mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases j <;> norm_num
    · fin_cases j <;> exact ⟨0, by norm_num⟩
  · refine ⟨⟨fun i ↦ ?_, fun j ↦ ?_⟩, Pi.mem_scaledIntPoints_iff.mpr fun j ↦ ?_⟩
    · fin_cases i <;> norm_num [fig1Matrix, fig1Rhs, mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases j <;> norm_num
    · fin_cases j
      · exact ⟨4, by norm_num⟩
      · exact ⟨0, by norm_num⟩
  · refine ⟨⟨fun i ↦ ?_, fun j ↦ ?_⟩, Pi.mem_scaledIntPoints_iff.mpr fun j ↦ ?_⟩
    · fin_cases i <;> norm_num [fig1Matrix, fig1Rhs, mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases j <;> norm_num
    · fin_cases j
      · exact ⟨7, by norm_num⟩
      · exact ⟨3, by norm_num⟩
  · refine ⟨⟨fun i ↦ ?_, fun j ↦ ?_⟩, Pi.mem_scaledIntPoints_iff.mpr fun j ↦ ?_⟩
    · fin_cases i <;> norm_num [fig1Matrix, fig1Rhs, mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases j <;> norm_num
    · fin_cases j
      · exact ⟨5, by norm_num⟩
      · exact ⟨5, by norm_num⟩
  · refine ⟨⟨fun i ↦ ?_, fun j ↦ ?_⟩, Pi.mem_scaledIntPoints_iff.mpr fun j ↦ ?_⟩
    · fin_cases i <;> norm_num [fig1Matrix, fig1Rhs, mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases j <;> norm_num
    · fin_cases j
      · exact ⟨0, by norm_num⟩
      · exact ⟨5, by norm_num⟩

/-- Figure 1 cut rounding (`section_roundingrules.tex:118-122`): on `Λ_2 = 1/2 ℤ²` (and therefore
on every extreme point of `P(fig1Matrix, fig1Rhs)`), the strict inequality `x₁ + 4 x₂ > 91/10`
is equivalent to the closed inequality `x₁ + 4 x₂ ≥ 19/2`. -/
theorem fig1_strict_ineq_iff_rounded {x : Fin 2 → ℝ} (hx : x ∈ Pi.scaledIntPoints 2 (Fin 2)) :
    (91 / 10 : ℝ) < x 0 + 4 * x 1 ↔ (19 / 2 : ℝ) ≤ x 0 + 4 * x 1 := by
  let u : Fin 2 → ℤ := ![1, 4]
  have hdot : (fun j ↦ (u j : ℝ)) ⬝ᵥ x = x 0 + 4 * x 1 := by
    simp [u, dotProduct, Fin.sum_univ_two]
  have hiff := Pi.scaledIntPoints_dotProduct_gt_iff (by decide : 0 < 2) hx u (91 / 10 : ℝ)
  rw [hdot] at hiff
  have hrhs : (((⌊((2 : ℕ) : ℝ) * (91 / 10 : ℝ)⌋ + 1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)) = 19 / 2 := by
    have hfl : ⌊((2 : ℕ) : ℝ) * (91 / 10 : ℝ)⌋ = 18 := by
      rw [Int.floor_eq_iff]
      norm_num
    rw [hfl]
    norm_num
  rw [hrhs] at hiff
  exact hiff

end Papers.arxiv_2410_22147
