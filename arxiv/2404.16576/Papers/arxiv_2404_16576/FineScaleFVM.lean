module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Vasilyeva, "Implicit-Explicit schemes
   for decoupling multicontinuum problems in porous media", arXiv:2404.16576 (v1),
   https://arxiv.org/abs/2404.16576v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.BlockSplitting
public import Mathlib.Analysis.Matrix.Order

/-!
# Fine-Scale Finite-Volume Spatial Semi-Discretization

Formalizes the fine-scale finite-volume spatial approximation (Section 2.1) together with the
fine-scale block-Jacobi D-scheme splitting positivity property (Section 4) under standard Lean
axioms for Maria Vasilyeva, *Implicit-Explicit schemes for decoupling multicontinuum problems in
porous media*, `arXiv:2404.16576v1`:

1. **Fine-Scale Finite-Volume Method (`FVMMulticontinuumMesh`, `IsAdmissibleFVMMesh`)**: models
   dependently indexed cell partitions `ι : α → Type*` (covering both co-located continuum grids
   and mixed-dimensional embedded fracture networks), constructs `fvmMassBlock`, `fvmMass`,
   `fvmDiffBlock`, `fvmDiff`, `fvmCouplingBlock`, `fvmCouplingDiagBlock`, `fvmCoupling`,
   `fvmStiffness`, and `fvmRhs`, and proves exact componentwise equivalence between the cellwise
   finite-volume balance equations and the coupled matrix ODE system.
2. **Symmetry, Diagonal Dominance, Positive Definiteness, and D-Scheme Splitting**: proves
   symmetry, rowwise diagonal dominance, pairwise difference quadratic forms, positive
   definiteness of `fvmMass`, positive semidefiniteness of `fvmDiff`, `fvmCoupling`, and
   `fvmStiffness`, and positive semidefiniteness of the block-Jacobi D-scheme difference
   `A^{(1)} - A^{(2)} = A.blockDiagPart' - (A - A.blockDiagPart')`.

## Main declarations

- Fine-scale FVM discretization: `FVMMulticontinuumMesh`, `IsAdmissibleFVMMesh`, `fvmMassBlock`,
  `fvmMass`, `fvmDiffBlock`, `fvmDiff`, `fvmCouplingBlock`, `fvmCouplingDiagBlock`, `fvmCoupling`,
  `fvmStiffness`, `fvmRhs`, `fvmCouplingDiagBlock_eq_sum_of_colocated`, `fvmSemiDiscrete_iff_cell`.
- Matrix properties & D-scheme positivity: `fvmMass_posDef`, `fvmDiffBlock_diag_dominance`,
  `fvmStiffness_diag_dominance`, `fvmDiffBlock_quadForm`, `fvmCoupling_quadForm`,
  `fvmStiffness_posSemidef`, `fvmStiffness_blockDiag_sub_offDiag_quadForm`,
  `fvmStiffness_blockDiag_sub_offDiag_posSemidef`.
- Sample mesh witness: `twoContinuumSampleMesh`, `exists_admissibleFVMMesh_witness`.

## Source correspondence

Corresponds to Section 2.1 (lines 188–280) and `\label{dc-op}` (line 750) of
`paper6.tex` (`arXiv:2404.16576v1`):
- `\label{app}`, `\label{app-mc}`: `FVMMulticontinuumMesh`, `IsAdmissibleFVMMesh`,
  `fvmMass`, `fvmDiff`, `fvmCoupling`, `fvmStiffness`, `fvmRhs`, `fvmSemiDiscrete_iff_cell`,
  `fvmMass_posDef`, `fvmDiffBlock_diag_dominance`, `fvmStiffness_diag_dominance`,
  `fvmStiffness_posSemidef`.
- `\label{dc-op}`: `fvmStiffness_blockDiag_sub_offDiag_quadForm`,
  `fvmStiffness_blockDiag_sub_offDiag_posSemidef`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2404_16576

/-! ### 1. Fine-Scale Finite-Volume Mesh and Spatial Operators -/

section FineScaleFVM

/-- Fine-scale multicontinuum finite-volume mesh and physical coefficients:
- `α`: continuum index type (`1, …, L`);
- `ι a`: fine-grid cell index type for continuum `a` (allowing distinct meshes such as
  matrix grids vs fracture networks);
- `cellVol a i`: cell volume `|\varsigma^\alpha_i|`;
- `cap a i`: cell capacity `c_{\alpha, i}`;
- `trans a i j`: intra-continuum two-point flux transmissibility `T_{\alpha, ij}`;
- `coupling a b i j`: inter-continuum transfer conductance `\sigma_{\alpha\beta, ij}`
  (already vanishing when `\varsigma^\alpha_i \cap \varsigma^\beta_j = \emptyset`);
- `src a i`: cellwise source `f_{\alpha, i}`. -/
@[ext]
structure FVMMulticontinuumMesh (α : Type*) (ι : α → Type*) where
  /-- Cell volume `|\varsigma^\alpha_i|` for continuum `a` and cell `i`. -/
  cellVol : ∀ a, ι a → ℝ
  /-- Cell storage/compressibility capacity `c_{\alpha, i}` for continuum `a` and cell `i`. -/
  cap : ∀ a, ι a → ℝ
  /-- Intra-continuum two-point flux transmissibility `T_{\alpha, ij}`. -/
  trans : ∀ a, ι a → ι a → ℝ
  /-- Inter-continuum exchange conductance `\sigma_{\alpha\beta, ij}`. -/
  coupling : ∀ a b, ι a → ι b → ℝ
  /-- Cellwise volumetric source density `f_{\alpha, i}`. -/
  src : ∀ a, ι a → ℝ

/-- Physical admissibility conditions for a multicontinuum finite-volume mesh: positive cell
volumes and capacities, symmetric non-negative intra-continuum transmissibilities, and symmetric
non-negative inter-continuum exchange coefficients. -/
class IsAdmissibleFVMMesh {α : Type*} {ι : α → Type*}
    (mesh : FVMMulticontinuumMesh α ι) : Prop where
  /-- Every cell has strictly positive measure/volume. -/
  cellVol_pos : ∀ a i, 0 < mesh.cellVol a i
  /-- Every continuum cell capacity is strictly positive. -/
  cap_pos : ∀ a i, 0 < mesh.cap a i
  /-- Two-point flux transmissibilities are symmetric within each continuum. -/
  trans_symm : ∀ a i j, mesh.trans a i j = mesh.trans a j i
  /-- Two-point flux transmissibilities are non-negative. -/
  trans_nonneg : ∀ a i j, 0 ≤ mesh.trans a i j
  /-- Inter-continuum exchange conductances are symmetric across continuum pairs. -/
  coupling_symm : ∀ a b i j, mesh.coupling a b i j = mesh.coupling b a j i
  /-- Inter-continuum exchange conductances are non-negative. -/
  coupling_nonneg : ∀ a b i j, 0 ≤ mesh.coupling a b i j

section FVMBlocks

variable {α : Type*} {ι : α → Type*} (mesh : FVMMulticontinuumMesh α ι)

/-- Diagonal capacity/mass block `M^h_\alpha = \mathrm{diag}(c_{\alpha, i} |\varsigma^\alpha_i|)`
for continuum `\alpha`. -/
def fvmMassBlock (a : α) : Matrix (ι a) (ι a) ℝ := by
  classical
  exact Matrix.diagonal fun i ↦ mesh.cap a i * mesh.cellVol a i

/-- Diagonal formula for `fvmMassBlock` over a decidable cell index type. -/
theorem fvmMassBlock_def (a : α) [DecidableEq (ι a)] :
    fvmMassBlock mesh a = Matrix.diagonal fun i ↦ mesh.cap a i * mesh.cellVol a i := by
  dsimp only [fvmMassBlock]
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [@Matrix.diagonal_apply_eq (ι a) ℝ (Classical.decEq (ι a)) _ _ i, Matrix.diagonal_apply_eq]
  · rw [@Matrix.diagonal_apply_ne (ι a) ℝ (Classical.decEq (ι a)) _ _ i j hij,
      Matrix.diagonal_apply_ne _ hij]

@[simp, grind =]
theorem fvmMassBlock_apply_same (a : α) (i : ι a) :
    fvmMassBlock mesh a i i = mesh.cap a i * mesh.cellVol a i := by
  classical
  dsimp only [fvmMassBlock]
  rw [Matrix.diagonal_apply_eq]

@[simp, grind =]
theorem fvmMassBlock_apply_ne (a : α) {i j : ι a} (hij : i ≠ j) :
    fvmMassBlock mesh a i j = 0 := by
  classical
  dsimp only [fvmMassBlock]
  rw [Matrix.diagonal_apply_ne _ hij]

/-- Global fine-scale block-diagonal mass matrix `M^h = \mathrm{blockDiag}(M^h_\alpha)`. -/
def fvmMass : Matrix (Σ a, ι a) (Σ a, ι a) ℝ := by
  classical
  exact Matrix.blockDiagonal' fun a ↦ fvmMassBlock mesh a

@[simp, grind =]
theorem fvmMass_apply_eq (a : α) (i j : ι a) :
    fvmMass mesh ⟨a, i⟩ ⟨a, j⟩ = fvmMassBlock mesh a i j := by
  classical
  dsimp only [fvmMass]
  rw [Matrix.blockDiagonal'_apply_eq]

@[simp, grind =]
theorem fvmMass_apply_ne {a b : α} (hab : a ≠ b) (i : ι a) (j : ι b) :
    fvmMass mesh ⟨a, i⟩ ⟨b, j⟩ = 0 := by
  classical
  dsimp only [fvmMass]
  rw [Matrix.blockDiagonal'_apply_ne _ _ _ hab]

/-- Block-diagonal formula for `fvmMass` over a decidable continuum index type. -/
theorem fvmMass_def [DecidableEq α] :
    fvmMass mesh = Matrix.blockDiagonal' fun a ↦ fvmMassBlock mesh a := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hab : a = b
  · subst hab
    rw [Matrix.blockDiagonal'_apply_eq]
    exact fvmMass_apply_eq mesh a i j
  · rw [fvmMass_apply_ne mesh hab, Matrix.blockDiagonal'_apply_ne _ _ _ hab]

/-- Intra-continuum TPFA diffusion block `D^h_\alpha` with `(D^h_\alpha)_{ii} = \sum_{j \neq i}
T_{\alpha, ij}` and `(D^h_\alpha)_{ij} = -T_{\alpha, ij}` for `i ≠ j`. -/
def fvmDiffBlock (a : α) [Finite (ι a)] : Matrix (ι a) (ι a) ℝ := by
  classical
  have := Fintype.ofFinite (ι a)
  exact Matrix.of fun i j ↦
    if i = j then ∑ n ∈ Finset.univ.erase i, mesh.trans a i n else -mesh.trans a i j

@[simp, grind =]
theorem fvmDiffBlock_apply_same (a : α) [Fintype (ι a)] [DecidableEq (ι a)] (i : ι a) :
    fvmDiffBlock mesh a i i = ∑ n ∈ Finset.univ.erase i, mesh.trans a i n := by
  dsimp only [fvmDiffBlock]
  rw [Matrix.of_apply]
  simp only [↓reduceIte]
  convert rfl

@[simp, grind =]
theorem fvmDiffBlock_apply_ne (a : α) [Finite (ι a)] {i j : ι a} (hij : i ≠ j) :
    fvmDiffBlock mesh a i j = -mesh.trans a i j := by
  classical
  dsimp only [fvmDiffBlock]
  rw [Matrix.of_apply]
  simp only [hij, ↓reduceIte]

/-- Global fine-scale block-diagonal diffusion matrix `D^h = \mathrm{blockDiag}(D^h_\alpha)`. -/
def fvmDiff [∀ a, Finite (ι a)] : Matrix (Σ a, ι a) (Σ a, ι a) ℝ := by
  classical
  exact Matrix.blockDiagonal' fun a ↦ fvmDiffBlock mesh a

@[simp, grind =]
theorem fvmDiff_apply_eq [∀ a, Finite (ι a)] (a : α) (i j : ι a) :
    fvmDiff mesh ⟨a, i⟩ ⟨a, j⟩ = fvmDiffBlock mesh a i j := by
  classical
  dsimp only [fvmDiff]
  rw [Matrix.blockDiagonal'_apply_eq]

@[simp, grind =]
theorem fvmDiff_apply_ne [∀ a, Finite (ι a)] {a b : α} (hab : a ≠ b) (i : ι a) (j : ι b) :
    fvmDiff mesh ⟨a, i⟩ ⟨b, j⟩ = 0 := by
  classical
  dsimp only [fvmDiff]
  rw [Matrix.blockDiagonal'_apply_ne _ _ _ hab]

/-- Block-diagonal formula for `fvmDiff` over a decidable continuum index type. -/
theorem fvmDiff_def [DecidableEq α] [∀ a, Finite (ι a)] :
    fvmDiff mesh = Matrix.blockDiagonal' fun a ↦ fvmDiffBlock mesh a := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hab : a = b
  · subst hab
    rw [Matrix.blockDiagonal'_apply_eq]
    exact fvmDiff_apply_eq mesh a i j
  · rw [fvmDiff_apply_ne mesh hab, Matrix.blockDiagonal'_apply_ne _ _ _ hab]

/-- Inter-continuum rectangular coupling block `Q^h_{\alpha\beta}` (`\iota \alpha × \iota \beta`)
with entries `\sigma_{\alpha\beta, ij}`. -/
def fvmCouplingBlock (a b : α) : Matrix (ι a) (ι b) ℝ :=
  Matrix.of fun i j ↦ mesh.coupling a b i j

/-- Definitional unfolding of `fvmCouplingBlock`. -/
theorem fvmCouplingBlock_def (a b : α) :
    fvmCouplingBlock mesh a b = Matrix.of fun i j ↦ mesh.coupling a b i j := by rfl

@[simp, grind =]
theorem fvmCouplingBlock_apply (a b : α) (i : ι a) (j : ι b) :
    fvmCouplingBlock mesh a b i j = mesh.coupling a b i j := by rfl

/-- Diagonal lumping matrix on continuum `a` accounting for all exchanges with `b ≠ a`:
diagonal entry at cell `i` is `\sum_{b \neq a} \sum_j \sigma_{a b, i j}`. -/
def fvmCouplingDiagBlock [Finite α] [∀ b, Finite (ι b)] (a : α) :
    Matrix (ι a) (ι a) ℝ := by
  classical
  have := Fintype.ofFinite α
  have := fun b ↦ Fintype.ofFinite (ι b)
  exact Matrix.diagonal fun i ↦ ∑ b ∈ Finset.univ.erase a, ∑ j : ι b, mesh.coupling a b i j

@[simp, grind =]
theorem fvmCouplingDiagBlock_apply_same [Fintype α] [DecidableEq α] [∀ b, Fintype (ι b)]
    (a : α) (i : ι a) :
    fvmCouplingDiagBlock mesh a i i =
      ∑ b ∈ Finset.univ.erase a, ∑ j : ι b, mesh.coupling a b i j := by
  dsimp only [fvmCouplingDiagBlock]
  rw [@Matrix.diagonal_apply_eq (ι a) ℝ (Classical.decEq (ι a)) _ _ i]
  convert rfl

@[simp, grind =]
theorem fvmCouplingDiagBlock_apply_ne [Finite α] [∀ b, Finite (ι b)]
    (a : α) {i j : ι a} (hij : i ≠ j) :
    fvmCouplingDiagBlock mesh a i j = 0 := by
  classical
  dsimp only [fvmCouplingDiagBlock]
  rw [Matrix.diagonal_apply_ne _ hij]

/-- Global fine-scale inter-continuum coupling matrix `Q^h`: diagonal blocks are
`fvmCouplingDiagBlock mesh a` and off-diagonal `(a, b)` blocks (`a ≠ b`) are
`-fvmCouplingBlock mesh a b`. -/
def fvmCoupling [Finite α] [∀ a, Finite (ι a)] :
    Matrix (Σ a, ι a) (Σ a, ι a) ℝ := by
  classical
  exact Matrix.of fun ⟨a, i⟩ ⟨b, j⟩ ↦
    if h : a = b then
      fvmCouplingDiagBlock mesh a i (cast congr(ι $h.symm) j)
    else
      -(fvmCouplingBlock mesh a b i j)

@[simp, grind =]
theorem fvmCoupling_apply_same [Finite α] [∀ a, Finite (ι a)]
    (a : α) (i j : ι a) :
    fvmCoupling mesh ⟨a, i⟩ ⟨a, j⟩ = fvmCouplingDiagBlock mesh a i j := by
  classical
  dsimp only [fvmCoupling]
  simp

@[simp, grind =]
theorem fvmCoupling_apply_ne [Finite α] [∀ a, Finite (ι a)]
    {a b : α} (hab : a ≠ b) (i : ι a) (j : ι b) :
    fvmCoupling mesh ⟨a, i⟩ ⟨b, j⟩ = -mesh.coupling a b i j := by
  classical
  dsimp only [fvmCoupling]
  simp [hab]

/-- Global fine-scale coupled spatial matrix `A^h = D^h + Q^h`. -/
def fvmStiffness [Finite α] [∀ a, Finite (ι a)] :
    Matrix (Σ a, ι a) (Σ a, ι a) ℝ :=
  fvmDiff mesh + fvmCoupling mesh

/-- Definitional unfolding of `fvmStiffness`. -/
theorem fvmStiffness_def [Finite α] [∀ a, Finite (ι a)] :
    fvmStiffness mesh = fvmDiff mesh + fvmCoupling mesh := by rfl

/-- Global fine-scale right-hand side vector `F^h` with `(F^h)_{\alpha, i} = f_{\alpha, i}
|\varsigma^\alpha_i|`. -/
def fvmRhs : (Σ a, ι a) → ℝ :=
  fun ⟨a, i⟩ ↦ mesh.src a i * mesh.cellVol a i

/-- Definitional unfolding of `fvmRhs`. -/
theorem fvmRhs_def : fvmRhs mesh = fun ⟨a, i⟩ ↦ mesh.src a i * mesh.cellVol a i := by rfl

@[simp, grind =]
theorem fvmRhs_apply (a : α) (i : ι a) :
    fvmRhs mesh ⟨a, i⟩ = mesh.src a i * mesh.cellVol a i := by rfl

/-- Co-located grid specialization: when all continua share the same mesh `I` and
`mesh.coupling a b i j = 0` for `i ≠ j` (pointwise overlap), `fvmCouplingDiagBlock mesh' a`
equals the block sum `∑ b ∈ Finset.univ.erase a, fvmCouplingBlock mesh' a b`. -/
theorem fvmCouplingDiagBlock_eq_sum_of_colocated [Fintype α] [DecidableEq α]
    {I : Type*} [Finite I]
    (mesh' : FVMMulticontinuumMesh α (fun _ ↦ I))
    (hcoloc : ∀ a b (i j : I), i ≠ j → mesh'.coupling a b i j = 0) (a : α) :
    fvmCouplingDiagBlock mesh' a = ∑ b ∈ Finset.univ.erase a, fvmCouplingBlock mesh' a b := by
  classical
  have := Fintype.ofFinite I
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [fvmCouplingDiagBlock_apply_same, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      exact hcoloc a b i k (Ne.symm hki)
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · rw [fvmCouplingDiagBlock_apply_ne mesh' a hij, Matrix.sum_apply]
    symm
    exact Finset.sum_eq_zero fun b _ ↦ hcoloc a b i j hij

/-- Extraction of the `(a, a)` diagonal block of `fvmMass` gives `fvmMassBlock mesh a`. -/
@[simp, grind =]
theorem fvmMass_blockDiagExtract (a : α) :
    (fvmMass mesh).blockDiagExtract a = fvmMassBlock mesh a := by
  ext i j
  simp

/-- Extraction of the `(a, a)` diagonal block of `fvmStiffness` gives `D^h_a + Q^h_{aa}`. -/
@[simp, grind =]
theorem fvmStiffness_blockDiagExtract [Finite α] [∀ a, Finite (ι a)] (a : α) :
    (fvmStiffness mesh).blockDiagExtract a = fvmDiffBlock mesh a + fvmCouplingDiagBlock mesh a := by
  ext i j
  simp [fvmStiffness_def]

/-- Extraction of the `(a, b)` off-diagonal block (`a ≠ b`) of `fvmStiffness` equals
`-fvmCouplingBlock mesh a b`. -/
theorem fvmStiffness_submatrix_ne [Finite α] [∀ a, Finite (ι a)] {a b : α} (hab : a ≠ b) :
    (fvmStiffness mesh).submatrix (Sigma.mk a) (Sigma.mk b) = -fvmCouplingBlock mesh a b := by
  ext i j
  simp [fvmStiffness_def, hab]

end FVMBlocks

/-! ### 2. Semi-Discrete Balance Equivalence, Positivity, and D-Scheme Splitting -/

section FVMMatrixProperties

variable {α : Type*} {ι : α → Type*} (mesh : FVMMulticontinuumMesh α ι)

private lemma sum_sigma_eq_sum_univ_sum [Fintype α] [∀ a, Fintype (ι a)] {β : Type*}
    [AddCommMonoid β] (f : (Σ a, ι a) → β) :
    ∑ x : Σ a, ι a, f x = ∑ a : α, ∑ j : ι a, f ⟨a, j⟩ := by
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma]

private lemma sum_univ_erase_sum_sub_self {a : α} [Fintype (ι a)] [DecidableEq (ι a)]
    (i : ι a) (u : (Σ c, ι c) → ℝ) :
    (∑ n ∈ Finset.univ.erase i, mesh.trans a i n) * u ⟨a, i⟩ +
        ∑ j ∈ Finset.univ.erase i, (-mesh.trans a i j) * u ⟨a, j⟩ =
      ∑ j : ι a, mesh.trans a i j * (u ⟨a, i⟩ - u ⟨a, j⟩) := by
  have hdiag : (∑ n ∈ Finset.univ.erase i, mesh.trans a i n) * u ⟨a, i⟩ =
      ∑ j ∈ Finset.univ.erase i, mesh.trans a i j * u ⟨a, i⟩ := by
    rw [Finset.sum_mul]
  rw [hdiag, ← Finset.sum_add_distrib]
  have heq : (∑ j ∈ Finset.univ.erase i,
        (mesh.trans a i j * u ⟨a, i⟩ + (-mesh.trans a i j) * u ⟨a, j⟩)) =
      ∑ j ∈ Finset.univ.erase i, mesh.trans a i j * (u ⟨a, i⟩ - u ⟨a, j⟩) := by
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq, Finset.sum_erase_eq_sub (a := i) (Finset.mem_univ i)]
  simp

private lemma sum_univ_sum_erase_swap [Fintype α] [DecidableEq α] {β : Type*}
    [AddCommMonoid β] (f : α → α → β) :
    ∑ a : α, ∑ b ∈ Finset.univ.erase a, f a b =
      ∑ a : α, ∑ b ∈ Finset.univ.erase a, f b a := by
  have hfilter (c : α) : Finset.univ.erase c = Finset.univ.filter (· ≠ c) := by
    ext d
    simp [Finset.mem_erase]
  simp_rw [hfilter, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hab : a = b
  · subst hab; simp
  · have hba : b ≠ a := Ne.symm hab
    simp [hab, hba]

/-- Componentwise evaluation of `(fvmDiff mesh *ᵥ u) ⟨a, i⟩` equals the TPFA flux balance sum
`\sum_j T_{\alpha, ij} (u_{\alpha, i} - u_{\alpha, j})`. -/
theorem fvmDiff_mulVec_apply [Fintype α] [∀ a, Fintype (ι a)]
    (u : (Σ a, ι a) → ℝ) (a : α) (i : ι a) :
    (fvmDiff mesh *ᵥ u) ⟨a, i⟩ =
      ∑ j : ι a, mesh.trans a i j * (u ⟨a, i⟩ - u ⟨a, j⟩) := by
  classical
  rw [Matrix.mulVec, dotProduct, sum_sigma_eq_sum_univ_sum]
  rw [Finset.sum_eq_single a]
  · simp_rw [fvmDiff_apply_eq]
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (ι a))
      (fun j ↦ fvmDiffBlock mesh a i j * u ⟨a, j⟩) (Finset.mem_univ i)
    rw [← hsplit, fvmDiffBlock_apply_same]
    have hoff : (∑ j ∈ Finset.univ.erase i, fvmDiffBlock mesh a i j * u ⟨a, j⟩) =
        ∑ j ∈ Finset.univ.erase i, (-mesh.trans a i j) * u ⟨a, j⟩ := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [fvmDiffBlock_apply_ne mesh a (Finset.ne_of_mem_erase hj).symm]
    rw [hoff]
    exact sum_univ_erase_sum_sub_self mesh i u
  · intro b _ hba
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [fvmDiff_apply_ne mesh hba.symm, zero_mul]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- Componentwise evaluation of `(fvmCoupling mesh *ᵥ u) ⟨a, i⟩` equals the inter-continuum
exchange balance `\sum_{b \neq a} \sum_j \sigma_{a b, i j} (u_{a, i} - u_{b, j})`. -/
theorem fvmCoupling_mulVec_apply [Fintype α] [DecidableEq α] [∀ a, Fintype (ι a)]
    (u : (Σ a, ι a) → ℝ) (a : α) (i : ι a) :
    (fvmCoupling mesh *ᵥ u) ⟨a, i⟩ =
      ∑ b ∈ Finset.univ.erase a, ∑ j : ι b, mesh.coupling a b i j * (u ⟨a, i⟩ - u ⟨b, j⟩) := by
  classical
  rw [Matrix.mulVec, dotProduct, sum_sigma_eq_sum_univ_sum]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
  have hdiag : (∑ j : ι a, fvmCoupling mesh ⟨a, i⟩ ⟨a, j⟩ * u ⟨a, j⟩) =
      (∑ b ∈ Finset.univ.erase a, ∑ j : ι b, mesh.coupling a b i j) * u ⟨a, i⟩ := by
    rw [Finset.sum_eq_single i]
    · rw [fvmCoupling_apply_same, fvmCouplingDiagBlock_apply_same]
    · intro j _ hji
      rw [fvmCoupling_apply_same, fvmCouplingDiagBlock_apply_ne mesh a hji.symm, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hoff : (∑ b ∈ Finset.univ.erase a, ∑ j : ι b,
        fvmCoupling mesh ⟨a, i⟩ ⟨b, j⟩ * u ⟨b, j⟩) =
      ∑ b ∈ Finset.univ.erase a, ∑ j : ι b, -(mesh.coupling a b i j * u ⟨b, j⟩) := by
    refine Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fvmCoupling_apply_ne mesh (Finset.ne_of_mem_erase hb).symm]
    ring
  rw [hdiag, hoff, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact equivalence between the semi-discrete fine-scale matrix ODE system
`M^h u' + A^h u = F^h` and the cellwise finite-volume balance equations. -/
theorem fvmSemiDiscrete_iff_cell [Fintype α] [DecidableEq α] [∀ a, Fintype (ι a)]
    (u u' : (Σ a, ι a) → ℝ) :
    fvmMass mesh *ᵥ u' + fvmStiffness mesh *ᵥ u = fvmRhs mesh ↔
      ∀ (a : α) (i : ι a),
        mesh.cap a i * u' ⟨a, i⟩ * mesh.cellVol a i +
          ∑ j : ι a, mesh.trans a i j * (u ⟨a, i⟩ - u ⟨a, j⟩) +
          ∑ b ∈ Finset.univ.erase a, ∑ j : ι b,
            mesh.coupling a b i j * (u ⟨a, i⟩ - u ⟨b, j⟩) =
          mesh.src a i * mesh.cellVol a i := by
  classical
  have hM (a : α) (i : ι a) :
      (fvmMass mesh *ᵥ u') ⟨a, i⟩ = mesh.cap a i * u' ⟨a, i⟩ * mesh.cellVol a i := by
    rw [Matrix.mulVec, dotProduct, sum_sigma_eq_sum_univ_sum, Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single i]
      · rw [fvmMass_apply_eq, fvmMassBlock_apply_same]
        ring
      · intro j _ hji
        rw [fvmMass_apply_eq, fvmMassBlock_apply_ne mesh a hji.symm, zero_mul]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · intro b _ hba
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [fvmMass_apply_ne mesh hba.symm, zero_mul]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  simp only [funext_iff, Sigma.forall, Pi.add_apply, fvmStiffness_def, Matrix.add_mulVec,
    fvmRhs_apply]
  refine forall₂_congr fun a i ↦ ?_
  rw [hM a i, fvmDiff_mulVec_apply, fvmCoupling_mulVec_apply, add_assoc]

/-- `fvmMass` is symmetric. -/
theorem isSymm_fvmMass : (fvmMass mesh).IsSymm := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hab : a = b
  · subst hab
    simp only [transpose_apply, fvmMass_apply_eq]
    by_cases hij : i = j
    · subst hij; rfl
    · simp [hij, Ne.symm hij]
  · simp [transpose_apply, hab, Ne.symm hab]

/-- Under `IsAdmissibleFVMMesh mesh`, `fvmMassBlock mesh a` is positive definite. -/
theorem fvmMassBlock_posDef [IsAdmissibleFVMMesh mesh] (a : α) [Finite (ι a)] :
    (fvmMassBlock mesh a).PosDef := by
  classical
  have := Fintype.ofFinite (ι a)
  rw [fvmMassBlock_def, Matrix.posDef_diagonal_iff]
  intro i
  exact mul_pos (IsAdmissibleFVMMesh.cap_pos (mesh := mesh) a i)
    (IsAdmissibleFVMMesh.cellVol_pos (mesh := mesh) a i)

/-- Under `IsAdmissibleFVMMesh mesh`, the global mass matrix `fvmMass mesh` is positive definite
(`M^h = (M^h)^T > 0`). -/
theorem fvmMass_posDef [IsAdmissibleFVMMesh mesh] [Finite α] [∀ a, Finite (ι a)] :
    (fvmMass mesh).PosDef := by
  classical
  have := Fintype.ofFinite α
  have := fun a ↦ Fintype.ofFinite (ι a)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by simpa using isSymm_fvmMass mesh) fun x hx ↦ ?_
  have hx_ne : ∃ a i, x ⟨a, i⟩ ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext fun ⟨a, i⟩ ↦ h a i)
  obtain ⟨a₀, i₀, hne⟩ := hx_ne
  have hdiag : ∀ (a : α) (i : ι a),
      star x ⟨a, i⟩ * ((fvmMass mesh *ᵥ x) ⟨a, i⟩) =
        mesh.cap a i * mesh.cellVol a i * (x ⟨a, i⟩) ^ 2 := fun a i ↦ by
    have hMx : (fvmMass mesh *ᵥ x) ⟨a, i⟩ =
        mesh.cap a i * mesh.cellVol a i * x ⟨a, i⟩ := by
      rw [Matrix.mulVec, dotProduct, sum_sigma_eq_sum_univ_sum, Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single i]
        · rw [fvmMass_apply_eq, fvmMassBlock_apply_same]
        · intro j _ hji
          rw [fvmMass_apply_eq, fvmMassBlock_apply_ne mesh a hji.symm, zero_mul]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      · intro b _ hba
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [fvmMass_apply_ne mesh hba.symm, zero_mul]
      · intro ha
        exact absurd (Finset.mem_univ a) ha
    rw [star_trivial, hMx]
    ring
  rw [dotProduct, sum_sigma_eq_sum_univ_sum]
  simp_rw [hdiag]
  refine Finset.sum_pos' (fun a _ ↦ Finset.sum_nonneg fun i _ ↦ ?_)
    ⟨a₀, Finset.mem_univ a₀, Finset.sum_pos' (fun i _ ↦ ?_)
      ⟨i₀, Finset.mem_univ i₀, ?_⟩⟩
  · exact mul_nonneg (mul_pos (IsAdmissibleFVMMesh.cap_pos (mesh := mesh) a i)
      (IsAdmissibleFVMMesh.cellVol_pos (mesh := mesh) a i)).le (sq_nonneg _)
  · exact mul_nonneg (mul_pos (IsAdmissibleFVMMesh.cap_pos (mesh := mesh) a₀ i)
      (IsAdmissibleFVMMesh.cellVol_pos (mesh := mesh) a₀ i)).le (sq_nonneg _)
  · exact mul_pos (mul_pos (IsAdmissibleFVMMesh.cap_pos (mesh := mesh) a₀ i₀)
      (IsAdmissibleFVMMesh.cellVol_pos (mesh := mesh) a₀ i₀)) (sq_pos_of_ne_zero hne)

/-- Under transmissibility symmetry, each TPFA block `fvmDiffBlock mesh a` is symmetric. -/
theorem isSymm_fvmDiffBlock [IsAdmissibleFVMMesh mesh] (a : α) [Finite (ι a)] :
    (fvmDiffBlock mesh a).IsSymm := by
  classical
  ext i j
  by_cases hij : i = j
  · subst hij; rfl
  · simp [transpose_apply, hij, Ne.symm hij, IsAdmissibleFVMMesh.trans_symm (mesh := mesh) a j i]

/-- Under transmissibility symmetry, the global diffusion matrix `fvmDiff mesh` is symmetric. -/
theorem isSymm_fvmDiff [IsAdmissibleFVMMesh mesh] [∀ a, Finite (ι a)] : (fvmDiff mesh).IsSymm := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hab : a = b
  · subst hab
    simp only [transpose_apply, fvmDiff_apply_eq]
    exact (isSymm_fvmDiffBlock mesh a).apply i j
  · simp [transpose_apply, hab, Ne.symm hab]

/-- Under coupling symmetry, the global coupling matrix `fvmCoupling mesh` is symmetric. -/
theorem isSymm_fvmCoupling [IsAdmissibleFVMMesh mesh] [Finite α] [∀ a, Finite (ι a)] :
    (fvmCoupling mesh).IsSymm := by
  classical
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hab : a = b
  · subst hab
    simp only [transpose_apply, fvmCoupling_apply_same]
    by_cases hij : i = j
    · subst hij; rfl
    · simp [hij, Ne.symm hij]
  · simp [transpose_apply, hab, Ne.symm hab,
      IsAdmissibleFVMMesh.coupling_symm (mesh := mesh) b a j i]

/-- Under `IsAdmissibleFVMMesh mesh`, the coupled fine-scale matrix `fvmStiffness mesh` is
symmetric. -/
theorem isSymm_fvmStiffness [IsAdmissibleFVMMesh mesh] [Finite α] [∀ a, Finite (ι a)] :
    (fvmStiffness mesh).IsSymm :=
  (isSymm_fvmDiff mesh).add (isSymm_fvmCoupling mesh)

/-- Diagonal-dominance inequality for each intra-continuum diffusion block `D^h_a`:
`\sum_{j \neq i} |D^h_{a, ij}| ≤ D^h_{a, ii}`. -/
theorem fvmDiffBlock_diag_dominance [IsAdmissibleFVMMesh mesh] (a : α) [Fintype (ι a)]
    [DecidableEq (ι a)] (i : ι a) :
    (∑ j ∈ Finset.univ.erase i, |fvmDiffBlock mesh a i j|) ≤ fvmDiffBlock mesh a i i := by
  rw [fvmDiffBlock_apply_same]
  refine le_of_eq (Finset.sum_congr (by ext j; simp) fun j hj ↦ ?_)
  rw [fvmDiffBlock_apply_ne mesh a (Finset.ne_of_mem_erase hj).symm, abs_neg,
    abs_of_nonneg (IsAdmissibleFVMMesh.trans_nonneg (mesh := mesh) a i j)]

/-- Global diagonal-dominance inequality for `fvmStiffness mesh`:
`\sum_{y \neq x} |A^h_{xy}| ≤ A^h_{xx}`. -/
theorem fvmStiffness_diag_dominance [IsAdmissibleFVMMesh mesh] [Fintype α] [DecidableEq α]
    [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)] (x : Σ a, ι a) :
    (∑ y ∈ Finset.univ.erase x, |fvmStiffness mesh x y|) ≤ fvmStiffness mesh x x := by
  rcases x with ⟨a, i⟩
  have hinj (c : α) : Function.Injective (Sigma.mk c : ι c → Σ d, ι d) :=
    fun _ _ h ↦ by cases h; rfl
  let emb (c : α) : ι c ↪ Σ d, ι d := ⟨Sigma.mk c, hinj c⟩
  have heq : (∑ y ∈ Finset.univ.erase ⟨a, i⟩, |fvmStiffness mesh ⟨a, i⟩ y|) =
      (∑ j ∈ Finset.univ.erase i, |fvmDiffBlock mesh a i j|) +
        ∑ b ∈ Finset.univ.erase a, ∑ j : ι b, |mesh.coupling a b i j| := by
    have hsplit : Finset.univ.erase (⟨a, i⟩ : Σ c, ι c) =
        (Finset.univ.erase i).map (emb a) ∪
          (Finset.univ.erase a).biUnion fun b ↦ Finset.univ.map (emb b) := by
      ext ⟨b, j⟩
      simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_union, Finset.mem_map,
        Finset.mem_biUnion, emb, Function.Embedding.coeFn_mk, and_true, true_and]
      constructor
      · intro hne
        by_cases hab : a = b
        · subst hab
          left
          refine ⟨j, fun hji ↦ hne (congrArg (Sigma.mk a) hji), rfl⟩
        · right
          exact ⟨b, Ne.symm hab, j, rfl⟩
      · rintro (⟨j', hji, hmk⟩ | ⟨b', hb', j', hmk⟩)
        · cases hmk
          intro heq
          cases heq
          exact hji rfl
        · cases hmk
          intro heq
          cases heq
          exact hb' rfl
    have hdisj : Disjoint ((Finset.univ.erase i).map (emb a))
        ((Finset.univ.erase a).biUnion fun b ↦ Finset.univ.map (emb b)) := by
      rw [Finset.disjoint_left]
      rintro ⟨b, j⟩ hm₁ hm₂
      simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, emb,
        Function.Embedding.coeFn_mk, and_true, Finset.mem_biUnion, true_and] at hm₁ hm₂
      obtain ⟨_, _, hmk₁⟩ := hm₁
      obtain ⟨b', hb', _, hmk₂⟩ := hm₂
      cases hmk₁
      cases hmk₂
      exact hb' rfl
    have hpair : Set.Pairwise (↑(Finset.univ.erase a) : Set α)
        fun b₁ b₂ ↦ Disjoint (Finset.map (emb b₁) Finset.univ)
          (Finset.map (emb b₂) Finset.univ) := by
      intro b₁ _ b₂ _ hne
      rw [Finset.disjoint_left]
      rintro ⟨b, j⟩ hm₁ hm₂
      simp only [Finset.mem_map, Finset.mem_univ, emb, Function.Embedding.coeFn_mk,
        true_and] at hm₁ hm₂
      obtain ⟨_, hmk₁⟩ := hm₁
      obtain ⟨_, hmk₂⟩ := hm₂
      cases hmk₁
      cases hmk₂
      exact hne rfl
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_biUnion hpair]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      change |fvmStiffness mesh ⟨a, i⟩ ⟨a, j⟩| = |fvmDiffBlock mesh a i j|
      rw [fvmStiffness_def, Matrix.add_apply, fvmDiff_apply_eq, fvmCoupling_apply_same,
        fvmCouplingDiagBlock_apply_ne mesh a hji, add_zero]
    · refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
      change |fvmStiffness mesh ⟨a, i⟩ ⟨b, j⟩| = |mesh.coupling a b i j|
      rw [fvmStiffness_def, Matrix.add_apply, fvmDiff_apply_ne mesh hab, zero_add,
        fvmCoupling_apply_ne mesh hab, abs_neg]
  rw [heq]
  have hdiag : fvmStiffness mesh ⟨a, i⟩ ⟨a, i⟩ =
      fvmDiffBlock mesh a i i + ∑ b ∈ Finset.univ.erase a, ∑ j : ι b, mesh.coupling a b i j := by
    simp [fvmStiffness_def]
  rw [hdiag]
  refine add_le_add (fvmDiffBlock_diag_dominance mesh a i) ?_
  refine Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [abs_of_nonneg (IsAdmissibleFVMMesh.coupling_nonneg (mesh := mesh) a b i j)]

/-- Exact pairwise quadratic-form identity for `fvmDiffBlock mesh a`:
`u ⬝ᵥ fvmDiffBlock mesh a *ᵥ u = (1 / 2) ∑_i ∑_j T_{a, ij} (u_i - u_j)^2`. -/
theorem fvmDiffBlock_quadForm [IsAdmissibleFVMMesh mesh] (a : α) [Fintype (ι a)]
    (u : ι a → ℝ) :
    u ⬝ᵥ fvmDiffBlock mesh a *ᵥ u =
      (1 / 2 : ℝ) * ∑ i : ι a, ∑ j : ι a, mesh.trans a i j * (u i - u j) ^ 2 := by
  classical
  have hrow (i : ι a) : (fvmDiffBlock mesh a *ᵥ u) i =
      ∑ j : ι a, mesh.trans a i j * (u i - u j) := by
    rw [Matrix.mulVec, dotProduct]
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (ι a))
      (fun j ↦ fvmDiffBlock mesh a i j * u j) (Finset.mem_univ i)
    rw [← hsplit, fvmDiffBlock_apply_same]
    have hoff : (∑ j ∈ Finset.univ.erase i, fvmDiffBlock mesh a i j * u j) =
        ∑ j ∈ Finset.univ.erase i, (-mesh.trans a i j) * u j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [fvmDiffBlock_apply_ne mesh a (Finset.ne_of_mem_erase hj).symm]
    rw [hoff]
    have hdiag : (∑ n ∈ Finset.univ.erase i, mesh.trans a i n) * u i =
        ∑ j ∈ Finset.univ.erase i, mesh.trans a i j * u i := by
      rw [Finset.sum_mul]
    rw [hdiag, ← Finset.sum_add_distrib]
    have heq : (∑ j ∈ Finset.univ.erase i,
          (mesh.trans a i j * u i + (-mesh.trans a i j) * u j)) =
        ∑ j ∈ Finset.univ.erase i, mesh.trans a i j * (u i - u j) := by
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq, Finset.sum_erase_eq_sub (a := i) (Finset.mem_univ i)]
    simp
  have h1 : u ⬝ᵥ fvmDiffBlock mesh a *ᵥ u =
      ∑ i : ι a, ∑ j : ι a, mesh.trans a i j * u i * (u i - u j) := by
    rw [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hrow i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : u ⬝ᵥ fvmDiffBlock mesh a *ᵥ u =
      ∑ i : ι a, ∑ j : ι a, mesh.trans a i j * (-u j) * (u i - u j) := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [IsAdmissibleFVMMesh.trans_symm (mesh := mesh) a j i]
    ring
  have hdouble : 2 * (u ⬝ᵥ fvmDiffBlock mesh a *ᵥ u) =
      ∑ i : ι a, ∑ j : ι a, mesh.trans a i j * (u i - u j) ^ 2 := by
    calc 2 * (u ⬝ᵥ fvmDiffBlock mesh a *ᵥ u)
        = (∑ i : ι a, ∑ j : ι a, mesh.trans a i j * u i * (u i - u j)) +
            ∑ i : ι a, ∑ j : ι a, mesh.trans a i j * (-u j) * (u i - u j) := by linarith [h1, h2]
      _ = ∑ i : ι a, ∑ j : ι a,
            (mesh.trans a i j * u i * (u i - u j) +
              mesh.trans a i j * (-u j) * (u i - u j)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_distrib).symm
      _ = ∑ i : ι a, ∑ j : ι a, mesh.trans a i j * (u i - u j) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- Under `IsAdmissibleFVMMesh mesh`, each TPFA diffusion block `fvmDiffBlock mesh a` is positive
semidefinite. -/
theorem fvmDiffBlock_posSemidef [IsAdmissibleFVMMesh mesh] (a : α) [Finite (ι a)] :
    (fvmDiffBlock mesh a).PosSemidef := by
  have := Fintype.ofFinite (ι a)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by simpa using isSymm_fvmDiffBlock mesh a) fun u ↦ ?_
  rw [star_trivial, fvmDiffBlock_quadForm mesh a u]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  exact mul_nonneg (IsAdmissibleFVMMesh.trans_nonneg (mesh := mesh) a i j) (sq_nonneg _)

/-- Under `IsAdmissibleFVMMesh mesh`, the global block-diagonal diffusion matrix `fvmDiff mesh` is
positive semidefinite. -/
theorem fvmDiff_posSemidef [IsAdmissibleFVMMesh mesh] [Finite α] [∀ a, Finite (ι a)] :
    (fvmDiff mesh).PosSemidef := by
  classical
  have := Fintype.ofFinite α
  have := fun a ↦ Fintype.ofFinite (ι a)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by simpa using isSymm_fvmDiff mesh) fun u ↦ ?_
  have hsum : star u ⬝ᵥ fvmDiff mesh *ᵥ u =
      ∑ a : α, (fun i ↦ u ⟨a, i⟩) ⬝ᵥ fvmDiffBlock mesh a *ᵥ (fun i ↦ u ⟨a, i⟩) := by
    rw [star_trivial, dotProduct, sum_sigma_eq_sum_univ_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, sum_sigma_eq_sum_univ_sum,
      Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [fvmDiff_apply_eq]
    · intro b _ hba
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [fvmDiff_apply_ne mesh hba.symm, zero_mul]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  rw [hsum]
  exact Finset.sum_nonneg fun a _ ↦ by
    simpa only [star_trivial] using (fvmDiffBlock_posSemidef mesh a).dotProduct_mulVec_nonneg _

/-- Exact pairwise quadratic-form identity for the global coupling matrix `fvmCoupling mesh`:
`u ⬝ᵥ fvmCoupling mesh *ᵥ u = (1 / 2) ∑_a ∑_{b ≠ a} ∑_{i, j} \sigma_{ab, ij} (u_{a, i} -
u_{b, j})^2`. -/
theorem fvmCoupling_quadForm [IsAdmissibleFVMMesh mesh] [Fintype α] [DecidableEq α]
    [∀ a, Fintype (ι a)] (u : (Σ a, ι a) → ℝ) :
    u ⬝ᵥ fvmCoupling mesh *ᵥ u =
      (1 / 2 : ℝ) * ∑ a : α, ∑ b ∈ Finset.univ.erase a,
        ∑ i : ι a, ∑ j : ι b, mesh.coupling a b i j * (u ⟨a, i⟩ - u ⟨b, j⟩) ^ 2 := by
  have h1 : u ⬝ᵥ fvmCoupling mesh *ᵥ u =
      ∑ a : α, ∑ b ∈ Finset.univ.erase a, ∑ i : ι a, ∑ j : ι b,
        mesh.coupling a b i j * u ⟨a, i⟩ * (u ⟨a, i⟩ - u ⟨b, j⟩) := by
    rw [dotProduct, sum_sigma_eq_sum_univ_sum]
    have hswap (a : α) : (∑ i : ι a, u ⟨a, i⟩ * (fvmCoupling mesh *ᵥ u) ⟨a, i⟩) =
        ∑ b ∈ Finset.univ.erase a, ∑ i : ι a, ∑ j : ι b,
          mesh.coupling a b i j * u ⟨a, i⟩ * (u ⟨a, i⟩ - u ⟨b, j⟩) := by
      simp_rw [fvmCoupling_mulVec_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by ring
    exact Finset.sum_congr rfl fun a _ ↦ hswap a
  have h2 : u ⬝ᵥ fvmCoupling mesh *ᵥ u =
      ∑ a : α, ∑ b ∈ Finset.univ.erase a, ∑ i : ι a, ∑ j : ι b,
        mesh.coupling a b i j * (-u ⟨b, j⟩) * (u ⟨a, i⟩ - u ⟨b, j⟩) := by
    rw [h1, sum_univ_sum_erase_swap (fun a b ↦ ∑ i : ι a, ∑ j : ι b,
      mesh.coupling a b i j * u ⟨a, i⟩ * (u ⟨a, i⟩ - u ⟨b, j⟩))]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [IsAdmissibleFVMMesh.coupling_symm (mesh := mesh) b a j i]
    ring
  have hdouble : 2 * (u ⬝ᵥ fvmCoupling mesh *ᵥ u) =
      ∑ a : α, ∑ b ∈ Finset.univ.erase a, ∑ i : ι a, ∑ j : ι b,
        mesh.coupling a b i j * (u ⟨a, i⟩ - u ⟨b, j⟩) ^ 2 := by
    calc 2 * (u ⬝ᵥ fvmCoupling mesh *ᵥ u)
        = (∑ a : α, ∑ b ∈ Finset.univ.erase a, ∑ i : ι a, ∑ j : ι b,
            mesh.coupling a b i j * u ⟨a, i⟩ * (u ⟨a, i⟩ - u ⟨b, j⟩)) +
          (∑ a : α, ∑ b ∈ Finset.univ.erase a, ∑ i : ι a, ∑ j : ι b,
            mesh.coupling a b i j * (-u ⟨b, j⟩) * (u ⟨a, i⟩ - u ⟨b, j⟩)) := by linarith [h1, h2]
      _ = ∑ a : α, ∑ b ∈ Finset.univ.erase a, ∑ i : ι a, ∑ j : ι b,
            (mesh.coupling a b i j * u ⟨a, i⟩ * (u ⟨a, i⟩ - u ⟨b, j⟩) +
              mesh.coupling a b i j * (-u ⟨b, j⟩) * (u ⟨a, i⟩ - u ⟨b, j⟩)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_distrib).symm
      _ = ∑ a : α, ∑ b ∈ Finset.univ.erase a, ∑ i : ι a, ∑ j : ι b,
            mesh.coupling a b i j * (u ⟨a, i⟩ - u ⟨b, j⟩) ^ 2 := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- Under `IsAdmissibleFVMMesh mesh`, the global coupling matrix `fvmCoupling mesh` is positive
semidefinite (`Q^h = (Q^h)^T ≥ 0`). -/
theorem fvmCoupling_posSemidef [IsAdmissibleFVMMesh mesh] [Finite α] [∀ a, Finite (ι a)] :
    (fvmCoupling mesh).PosSemidef := by
  classical
  have := Fintype.ofFinite α
  have := fun a ↦ Fintype.ofFinite (ι a)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by simpa using isSymm_fvmCoupling mesh) fun u ↦ ?_
  rw [star_trivial, fvmCoupling_quadForm mesh u]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  exact mul_nonneg (IsAdmissibleFVMMesh.coupling_nonneg (mesh := mesh) a b i j) (sq_nonneg _)

/-- Under `IsAdmissibleFVMMesh mesh`, the global stiffness matrix `fvmStiffness mesh = D^h + Q^h`
is symmetric and positive semidefinite (`A^h = (A^h)^T ≥ 0`). -/
theorem fvmStiffness_posSemidef [IsAdmissibleFVMMesh mesh] [Finite α] [∀ a, Finite (ι a)] :
    (fvmStiffness mesh).PosSemidef :=
  (fvmDiff_posSemidef mesh).add (fvmCoupling_posSemidef mesh)

/-- **Block-Jacobi D-scheme Splitting Identity**: for `A = fvmStiffness mesh`, writing
`A^{(1)} = A.blockDiagPart'` and `A^{(2)} = A - A.blockDiagPart'`, the difference
`A^{(1)} - A^{(2)}` has quadratic form
`u ⬝ᵥ (A^{(1)} - A^{(2)}) *ᵥ u = u ⬝ᵥ D^h *ᵥ u + (1 / 2) ∑_a ∑_{b ≠ a} ∑_{i, j}
\sigma_{ab, ij} (u_{a, i} + u_{b, j})^2`. -/
theorem fvmStiffness_blockDiag_sub_offDiag_quadForm [IsAdmissibleFVMMesh mesh]
    [Fintype α] [DecidableEq α] [∀ a, Fintype (ι a)]
    (u : (Σ a, ι a) → ℝ) :
    u ⬝ᵥ (fvmStiffness mesh).blockDiagPart' *ᵥ u -
        u ⬝ᵥ (fvmStiffness mesh - (fvmStiffness mesh).blockDiagPart') *ᵥ u =
      u ⬝ᵥ fvmDiff mesh *ᵥ u +
        (1 / 2 : ℝ) * ∑ a : α, ∑ b ∈ Finset.univ.erase a, ∑ i : ι a, ∑ j : ι b,
          mesh.coupling a b i j * (u ⟨a, i⟩ + u ⟨b, j⟩) ^ 2 := by
  let A := fvmStiffness mesh
  let Dpart := A.blockDiagPart'
  have hQ_eq : (A - Dpart) =
      Matrix.of fun ⟨a, i⟩ ⟨b, j⟩ ↦ if a = b then 0 else -mesh.coupling a b i j := by
    ext ⟨a, i⟩ ⟨b, j⟩
    by_cases hab : a = b
    · subst hab
      simp [Dpart, Matrix.blockDiagPart'_apply_eq]
    · simp [A, Dpart, Matrix.blockDiagPart'_apply_ne _ hab, fvmStiffness_def,
        fvmDiff_apply_ne mesh hab, fvmCoupling_apply_ne mesh hab, hab]
  have hDpart_eq : Dpart = fvmDiff mesh + Matrix.blockDiagonal' (fvmCouplingDiagBlock mesh) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    by_cases hab : a = b
    · subst hab
      simp [Dpart, A, fvmStiffness_def]
    · simp [Dpart, A, Matrix.blockDiagPart'_apply_ne _ hab, fvmDiff_apply_ne mesh hab,
        Matrix.blockDiagonal'_apply_ne _ _ _ hab]
  have h1 : u ⬝ᵥ (Dpart - (A - Dpart)) *ᵥ u =
      u ⬝ᵥ fvmDiff mesh *ᵥ u + u ⬝ᵥ (Matrix.blockDiagonal' (fvmCouplingDiagBlock mesh) -
        (A - Dpart)) *ᵥ u := by
    have hmat : Dpart - (A - Dpart) =
        fvmDiff mesh + (Matrix.blockDiagonal' (fvmCouplingDiagBlock mesh) - (A - Dpart)) := by
      rw [hDpart_eq]; abel
    rw [hmat, Matrix.add_mulVec, dotProduct_add]
  have hplus_quad :
      u ⬝ᵥ (Matrix.blockDiagonal' (fvmCouplingDiagBlock mesh) - (A - Dpart)) *ᵥ u =
        (1 / 2 : ℝ) * ∑ a : α, ∑ b ∈ Finset.univ.erase a, ∑ i : ι a, ∑ j : ι b,
          mesh.coupling a b i j * (u ⟨a, i⟩ + u ⟨b, j⟩) ^ 2 := by
    let Qplus : Matrix (Σ a, ι a) (Σ a, ι a) ℝ :=
      Matrix.blockDiagonal' (fvmCouplingDiagBlock mesh) - (A - Dpart)
    have hrow (a : α) (i : ι a) : (Qplus *ᵥ u) ⟨a, i⟩ =
        ∑ b ∈ Finset.univ.erase a, ∑ j : ι b,
          mesh.coupling a b i j * (u ⟨a, i⟩ + u ⟨b, j⟩) := by
      rw [Matrix.mulVec, dotProduct, sum_sigma_eq_sum_univ_sum,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      have hd : (∑ j : ι a, Qplus ⟨a, i⟩ ⟨a, j⟩ * u ⟨a, j⟩) =
          (∑ b ∈ Finset.univ.erase a, ∑ j : ι b, mesh.coupling a b i j) * u ⟨a, i⟩ := by
        let _ := Classical.decEq (ι a)
        rw [Finset.sum_eq_single i]
        · simp [Qplus, hQ_eq]
        · intro j _ hji
          simp [Qplus, hQ_eq, fvmCouplingDiagBlock_apply_ne mesh a hji.symm]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      have ho : (∑ b ∈ Finset.univ.erase a, ∑ j : ι b, Qplus ⟨a, i⟩ ⟨b, j⟩ * u ⟨b, j⟩) =
          ∑ b ∈ Finset.univ.erase a, ∑ j : ι b, mesh.coupling a b i j * u ⟨b, j⟩ := by
        refine Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
        simp [Qplus, hQ_eq, Matrix.blockDiagonal'_apply_ne _ _ _ hab, hab]
      rw [hd, ho, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have ha1 : u ⬝ᵥ Qplus *ᵥ u =
        ∑ a : α, ∑ b ∈ Finset.univ.erase a, ∑ i : ι a, ∑ j : ι b,
          mesh.coupling a b i j * u ⟨a, i⟩ * (u ⟨a, i⟩ + u ⟨b, j⟩) := by
      rw [dotProduct, sum_sigma_eq_sum_univ_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp_rw [hrow, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by ring
    have ha2 : u ⬝ᵥ Qplus *ᵥ u =
        ∑ a : α, ∑ b ∈ Finset.univ.erase a, ∑ i : ι a, ∑ j : ι b,
          mesh.coupling a b i j * u ⟨b, j⟩ * (u ⟨a, i⟩ + u ⟨b, j⟩) := by
      rw [ha1, sum_univ_sum_erase_swap (fun a b ↦ ∑ i : ι a, ∑ j : ι b,
        mesh.coupling a b i j * u ⟨a, i⟩ * (u ⟨a, i⟩ + u ⟨b, j⟩))]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [IsAdmissibleFVMMesh.coupling_symm (mesh := mesh) b a j i]
      ring
    have hdbl : 2 * (u ⬝ᵥ Qplus *ᵥ u) =
        ∑ a : α, ∑ b ∈ Finset.univ.erase a, ∑ i : ι a, ∑ j : ι b,
          mesh.coupling a b i j * (u ⟨a, i⟩ + u ⟨b, j⟩) ^ 2 := by
      calc 2 * (u ⬝ᵥ Qplus *ᵥ u)
          = (∑ a : α, ∑ b ∈ Finset.univ.erase a, ∑ i : ι a, ∑ j : ι b,
              mesh.coupling a b i j * u ⟨a, i⟩ * (u ⟨a, i⟩ + u ⟨b, j⟩)) +
            (∑ a : α, ∑ b ∈ Finset.univ.erase a, ∑ i : ι a, ∑ j : ι b,
              mesh.coupling a b i j * u ⟨b, j⟩ * (u ⟨a, i⟩ + u ⟨b, j⟩)) := by linarith [ha1, ha2]
        _ = ∑ a : α, ∑ b ∈ Finset.univ.erase a, ∑ i : ι a, ∑ j : ι b,
              (mesh.coupling a b i j * u ⟨a, i⟩ * (u ⟨a, i⟩ + u ⟨b, j⟩) +
                mesh.coupling a b i j * u ⟨b, j⟩ * (u ⟨a, i⟩ + u ⟨b, j⟩)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_distrib).symm
        _ = ∑ a : α, ∑ b ∈ Finset.univ.erase a, ∑ i : ι a, ∑ j : ι b,
              mesh.coupling a b i j * (u ⟨a, i⟩ + u ⟨b, j⟩) ^ 2 := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    linarith [hdbl]
  rw [← dotProduct_sub, ← Matrix.sub_mulVec, h1, hplus_quad]

/-- **Block-Jacobi D-scheme Positivity**: for `A = fvmStiffness mesh` under `IsAdmissibleFVMMesh`,
`A^{(1)} - A^{(2)} = A.blockDiagPart' - (A - A.blockDiagPart')` is symmetric and positive
semidefinite. -/
theorem fvmStiffness_blockDiag_sub_offDiag_posSemidef [IsAdmissibleFVMMesh mesh]
    [Finite α] [DecidableEq α] [∀ a, Finite (ι a)] :
    ((fvmStiffness mesh).blockDiagPart' -
      (fvmStiffness mesh - (fvmStiffness mesh).blockDiagPart')).PosSemidef := by
  have := Fintype.ofFinite α
  have := fun a ↦ Fintype.ofFinite (ι a)
  have hsymm : ((fvmStiffness mesh).blockDiagPart' -
      (fvmStiffness mesh - (fvmStiffness mesh).blockDiagPart')).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_sub,
      ← Matrix.blockDiagPart'_transpose, (isSymm_fvmStiffness mesh).eq]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by simpa using hsymm) fun u ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub,
    fvmStiffness_blockDiag_sub_offDiag_quadForm mesh u]
  refine add_nonneg
    (by simpa only [star_trivial] using (fvmDiff_posSemidef mesh).dotProduct_mulVec_nonneg u)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (IsAdmissibleFVMMesh.coupling_nonneg (mesh := mesh) a b i j) (sq_nonneg _)))

end FVMMatrixProperties

end FineScaleFVM

/-! ### 3. Non-Vacuity & Physical Mesh Witness -/

section Witnesses

/-- Concrete non-degenerate `2`-continuum finite-volume mesh witness on `Fin 2` cells with
positive capacities, distinct permeabilities `k_0 < k_1`, positive transmissibility, and
non-vanishing inter-continuum exchange. -/
def twoContinuumSampleMesh : FVMMulticontinuumMesh (Fin 2) (fun _ ↦ Fin 2) where
  cellVol _ _ := 1
  cap a _ := if a = 0 then 1 else 2
  trans a i j := if i = j then 0 else if a = 0 then 1 else 10
  coupling a b i j := if a = b then 0 else if i = j then 1 / 2 else 0
  src a _ := if a = 0 then 1 else 0

/-- `twoContinuumSampleMesh` satisfies all physical admissibility conditions. -/
instance instIsAdmissibleFVMMeshTwoContinuumSample :
    IsAdmissibleFVMMesh twoContinuumSampleMesh where
  cellVol_pos _ _ := one_pos
  cap_pos a _ := by dsimp [twoContinuumSampleMesh]; split_ifs <;> norm_num
  trans_symm a i j := by
    dsimp [twoContinuumSampleMesh]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  trans_nonneg a i j := by dsimp [twoContinuumSampleMesh]; split_ifs <;> norm_num
  coupling_symm a b i j := by
    dsimp [twoContinuumSampleMesh]
    by_cases hab : a = b
    · subst hab; simp
    · by_cases hij : i = j
      · subst hij; simp [hab, Ne.symm hab]
      · simp [hab, Ne.symm hab, hij, Ne.symm hij]
  coupling_nonneg a b i j := by dsimp [twoContinuumSampleMesh]; split_ifs <;> norm_num

/-- Non-vacuity witness for fine-scale FVM operators and block-diagonal splitting on a concrete
`2`-continuum, `2`-cell admissible mesh. -/
theorem exists_admissibleFVMMesh_witness :
    ∃ (mesh : FVMMulticontinuumMesh (Fin 2) (fun _ ↦ Fin 2)),
      IsAdmissibleFVMMesh mesh ∧
      (fvmMass mesh).PosDef ∧
      (fvmStiffness mesh).PosSemidef ∧
      ((fvmStiffness mesh).blockDiagPart' -
        (fvmStiffness mesh - (fvmStiffness mesh).blockDiagPart')).PosSemidef :=
  ⟨twoContinuumSampleMesh, inferInstance, fvmMass_posDef twoContinuumSampleMesh,
    fvmStiffness_posSemidef twoContinuumSampleMesh,
    fvmStiffness_blockDiag_sub_offDiag_posSemidef twoContinuumSampleMesh⟩

end Witnesses

end Papers.arxiv_2404_16576
