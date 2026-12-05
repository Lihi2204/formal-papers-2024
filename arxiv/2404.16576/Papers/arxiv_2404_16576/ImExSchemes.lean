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
public import Papers.arxiv_2404_16576.FineScaleFVM
public import Papers.arxiv_2404_16576.ImplicitSchemes
public import Papers.arxiv_2404_16576.MultiscaleNLMC
public import Papers.arxiv_2404_16576.ProblemFormulation

import PaperLib.Analysis.InnerProductSpace.BlockOperator
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Decoupled Implicit-Explicit Time-Stepping Schemes for Multicontinuum Evolution

Formalizes Section 4 ("Implicit-Explicit scheme (decoupled scheme)") of Maria Vasilyeva,
*Implicit-Explicit schemes for decoupling multicontinuum problems in porous media*,
`arXiv:2404.16576v1`, on real Hilbert spaces and continuum-indexed block matrices under standard
Lean axioms.

## Main declarations
* `Papers.arxiv_2404_16576.IsImExMultistepStep`, `imexDiagImplicit`, `imexDiagExplicit`,
  `imexLowerImplicit`, `imexLowerExplicit`, `imexUpperImplicit`, `imexUpperExplicit`,
  `imexLower_quadForm_identity`, `imexUpper_quadForm_identity`: multistep ImEx (`\eqref{cm4}`) and
  decoupled `D`/`L`/`U` block splittings (`\eqref{cmD}`–`\eqref{cmU}`).
* `Papers.arxiv_2404_16576.IsTwoLevelImExConsistentWeights`, `IsTwoLevelImExStep`, `IsImEx1Step`,
  `existsUnique_twoLevelImExStep`, `two_level_imex_stability_of_quadForm`,
  `two_level_imex_stability`, `two_level_imex_stability_steps`, `exists_two_level_imex_instability`:
  two-level ImEx scheme (`\eqref{cm5}`), Theorem 3, and FVM/NLMC corollaries.
* `Papers.arxiv_2404_16576.IsThreeLevelImExConsistentWeights`, `IsThreeLevelImExStep`,
  `imexThreeLevelAI`, `imexThreeLevelAII`, `imexThreeLevelS`, `existsUnique_threeLevelImExStep`,
  `three_level_imex_energy_identity`, `three_level_imex_stability`, `IsSymmetricImExStep`,
  `IsImExLeapFrogStep`, `IsCnlfStep`, `IsCnabFamilyStep`, `IsCnabStep`, `IsSbdfFamilyStep`,
  `IsSbdfStep`, `exists_twoContinuum_imex_witness`: three-level ImEx scheme (`\eqref{cm6}`),
  Theorem 4, `LF`/`CNLF`/`CNAB`/`SBDF` specializations, and porous-media witness.

## Source correspondence
* Section 4, `\eqref{cm4}`–`\eqref{cmU}` (lines 713–799): `IsImExMultistepStep` and `imex*` blocks.
* Subsection 4.1, `\eqref{cm5}` & Theorem 3 (`\label{t:t3}`, lines 802–849): `IsTwoLevelImExStep`,
  `two_level_imex_stability`.
* Subsection 4.2, `\eqref{cm6}` & Theorem 4 (`\label{t:t4}`, lines 852–1025):
  `IsThreeLevelImExStep`, `imexThreeLevelS`, `three_level_imex_stability`, and named schemes.

## Formalization Notes
None.
-/

public section
noncomputable section
open Matrix
open scoped InnerProductSpace MatrixOrder

namespace Papers.arxiv_2404_16576

/-! ### 1. General `(s + 1)`-Level Linear Multistep ImEx Scheme -/
section MultistepImEx
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
/-- General `(s + 1)`-level linear multistep Implicit-Explicit time discretization for
`M du/dt + (A₁ + A₂) u = F` with implicit part `A₁` and explicit part `A₂`. -/
def IsImExMultistepStep (M A₁ A₂ : V →L[ℝ] V) (τ : ℝ) (s : ℕ) (a c : Fin (s + 1) → ℝ)
    (d : Fin s → ℝ) (F : V) (u : ℕ → V) (n : ℕ) : Prop :=
  (1 / τ) • M (∑ i : Fin (s + 1), a i • u (n + 1 - i.val)) +
    A₁ (∑ i : Fin (s + 1), c i • u (n + 1 - i.val)) + A₂ (∑ j : Fin s, d j • u (n - j.val)) = F
/-- Definitional unfolding of `IsImExMultistepStep`. -/
theorem isImExMultistepStep_def (M A₁ A₂ : V →L[ℝ] V) (τ : ℝ) (s : ℕ) (a c : Fin (s + 1) → ℝ)
    (d : Fin s → ℝ) (F : V) (u : ℕ → V) (n : ℕ) : IsImExMultistepStep M A₁ A₂ τ s a c d F u n =
      ((1 / τ) • M (∑ i : Fin (s + 1), a i • u (n + 1 - i.val)) +
        A₁ (∑ i : Fin (s + 1), c i • u (n + 1 - i.val)) +
        A₂ (∑ j : Fin s, d j • u (n - j.val)) = F) := by rfl
@[simp, grind =] theorem isImExMultistepStep_iff (M A₁ A₂ : V →L[ℝ] V) (τ : ℝ) (s : ℕ)
    (a c : Fin (s + 1) → ℝ) (d : Fin s → ℝ) (F : V) (u : ℕ → V) (n : ℕ) :
    IsImExMultistepStep M A₁ A₂ τ s a c d F u n ↔
      (1 / τ) • M (∑ i : Fin (s + 1), a i • u (n + 1 - i.val)) +
        A₁ (∑ i : Fin (s + 1), c i • u (n + 1 - i.val)) +
        A₂ (∑ j : Fin s, d j • u (n - j.val)) = F := by rfl
/-- When `A₂ = 0`, `IsImExMultistepStep` reduces to `IsCoupledMultistepStep`. -/
theorem isImExMultistepStep_zero_explicit_iff (M A₁ : V →L[ℝ] V) (τ : ℝ) (s : ℕ)
    (a c : Fin (s + 1) → ℝ) (d : Fin s → ℝ) (F : V) (u : ℕ → V) (n : ℕ) :
    IsImExMultistepStep M A₁ 0 τ s a c d F u n ↔ IsCoupledMultistepStep M A₁ τ s a c F u n := by
  simp [isImExMultistepStep_iff, isCoupledMultistepStep_iff]
end MultistepImEx

/-! ### 2. Decoupled Block-Matrix Splittings (`D`, `L`, and `U` Schemes) -/
section BlockSplittings
variable {α : Type*} {ι : α → Type*}
section DiagSplitting
variable [DecidableEq α]
/-- Implicit block-diagonal operator `A^{(1)} = \mathrm{diag}(A_{11}, …, A_{LL})` of the
decoupled `D`-scheme. -/
def imexDiagImplicit (A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ) : Matrix (Σ a, ι a) (Σ a, ι a) ℝ :=
  A.blockDiagPart'
/-- Definitional formula for `imexDiagImplicit`. -/
theorem imexDiagImplicit_def (A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ) :
    imexDiagImplicit A = A.blockDiagPart' := by rfl
/-- Explicit off-diagonal coupling operator `A^{(2)} = A - A^{(1)}` of the decoupled `D`-scheme. -/
def imexDiagExplicit (A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ) : Matrix (Σ a, ι a) (Σ a, ι a) ℝ :=
  A - A.blockDiagPart'
/-- Definitional formula for `imexDiagExplicit`. -/
theorem imexDiagExplicit_def (A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ) :
    imexDiagExplicit A = A - A.blockDiagPart' := by rfl
@[simp, grind =] theorem imexDiagImplicit_add_explicit (A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ) :
    imexDiagImplicit A + imexDiagExplicit A = A := add_sub_cancel _ _
/-- Symmetry preservation for `imexDiagImplicit`. -/
theorem isSymm_imexDiagImplicit {A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ} (hA : A.IsSymm) :
    (imexDiagImplicit A).IsSymm := by
  rw [Matrix.IsSymm, imexDiagImplicit_def, ← Matrix.blockDiagPart'_transpose, hA.eq]
/-- Symmetry preservation for `imexDiagExplicit`. -/
theorem isSymm_imexDiagExplicit {A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ} (hA : A.IsSymm) :
    (imexDiagExplicit A).IsSymm := hA.sub (isSymm_imexDiagImplicit hA)
end DiagSplitting
/-- Every continuum diagonal block of a positive semidefinite matrix is positive semidefinite. -/
theorem posSemidef_blockDiagExtract {A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ}
    (hA : A.PosSemidef) (a : α) : (A.blockDiagExtract a).PosSemidef := by
  rw [Matrix.blockDiagExtract_def]; exact hA.submatrix (Sigma.mk a)
/-- Quadratic form of `imexDiagImplicit A` as the sum of diagonal-block quadratic forms. -/
theorem dotProduct_imexDiagImplicit_mulVec [Fintype α] [DecidableEq α] [∀ a, Fintype (ι a)]
    (A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ) (u : (Σ a, ι a) → ℝ) : u ⬝ᵥ imexDiagImplicit A *ᵥ u =
      ∑ a : α, (fun i ↦ u ⟨a, i⟩) ⬝ᵥ A.blockDiagExtract a *ᵥ (fun i ↦ u ⟨a, i⟩) := by
  simp only [dotProduct, Matrix.mulVec, imexDiagImplicit_def, ← Finset.univ_sigma_univ,
    Finset.sum_sigma, Matrix.blockDiagExtract_apply]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; rw [Finset.sum_eq_single a]
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.blockDiagPart'_apply_eq]
  · intro b _ hba; exact Finset.sum_eq_zero fun j _ ↦ by
      rw [Matrix.blockDiagPart'_apply_ne _ hba.symm, zero_mul]
  · intro ha; exact absurd (Finset.mem_univ a) ha
/-- Whenever `A` is positive semidefinite, `imexDiagImplicit A` is positive semidefinite. -/
theorem posSemidef_imexDiagImplicit [Finite α] [DecidableEq α] [∀ a, Finite (ι a)]
    {A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ} (hA : A.PosSemidef) : (imexDiagImplicit A).PosSemidef := by
  have := Fintype.ofFinite α; have := fun a ↦ Fintype.ofFinite (ι a)
  have hsymm := isSymm_imexDiagImplicit (by simpa using hA.isHermitian : A.IsSymm)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by simpa using hsymm) fun u ↦ ?_
  rw [star_trivial, dotProduct_imexDiagImplicit_mulVec]; exact Finset.sum_nonneg fun a _ ↦ by
    simpa only [star_trivial] using
      (posSemidef_blockDiagExtract hA a).dotProduct_mulVec_nonneg (fun i ↦ u ⟨a, i⟩)
/-- Fine-scale FVM block-diagonal splitting sum positivity `0 ≤ A^{(1)} + A^{(2)}`. -/
theorem nonneg_matrixToCLM_fvm_imexDiag_add [Fintype α] [DecidableEq α] [∀ a, Fintype (ι a)]
    [∀ a, DecidableEq (ι a)] (mesh : FVMMulticontinuumMesh α ι) [IsAdmissibleFVMMesh mesh] :
    0 ≤ matrixToCLM (imexDiagImplicit (fvmStiffness mesh) +
      imexDiagExplicit (fvmStiffness mesh)) := by
  rw [imexDiagImplicit_add_explicit, nonneg_matrixToCLM_iff]; exact fvmStiffness_posSemidef mesh
/-- Fine-scale FVM block-diagonal splitting difference positivity `0 ≤ A^{(1)} - A^{(2)}`. -/
theorem nonneg_matrixToCLM_fvm_imexDiag_sub [Fintype α] [DecidableEq α] [∀ a, Fintype (ι a)]
    [∀ a, DecidableEq (ι a)] (mesh : FVMMulticontinuumMesh α ι) [IsAdmissibleFVMMesh mesh] :
    0 ≤ matrixToCLM (imexDiagImplicit (fvmStiffness mesh) -
      imexDiagExplicit (fvmStiffness mesh)) := by
  rw [nonneg_matrixToCLM_iff, imexDiagImplicit_def, imexDiagExplicit_def]
  exact fvmStiffness_blockDiag_sub_offDiag_posSemidef mesh
/-- Coarse-scale NLMC `D`-scheme implicit block positivity for `nlmcCoarseStiffness mesh R`. -/
theorem posSemidef_imexDiagImplicit_nlmcCoarseStiffness [Finite α] [DecidableEq α]
    [∀ a, Finite (ι a)] {κ : α → Type*} [∀ a, Finite (κ a)] (mesh : FVMMulticontinuumMesh α ι)
    [IsAdmissibleFVMMesh mesh] (R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ) :
    (imexDiagImplicit (nlmcCoarseStiffness mesh R)).PosSemidef := by
  have := Fintype.ofFinite α; have := fun a ↦ Fintype.ofFinite (κ a)
  exact posSemidef_imexDiagImplicit (nlmcCoarseStiffness_posSemidef mesh R)
/-- Decoupled blockwise invertibility of the `D`-scheme step pencil. -/
theorem isUnit_blockDiagonal'_add_smul_imexDiagImplicit_iff [Fintype α] [DecidableEq α]
    [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)] (M_blk : ∀ a, Matrix (ι a) (ι a) ℝ)
    (A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ) (c : ℝ) :
    IsUnit (Matrix.blockDiagonal' M_blk + c • imexDiagImplicit A) ↔
      ∀ a, IsUnit (M_blk a + c • A.blockDiagExtract a) := by
  have heq : Matrix.blockDiagonal' M_blk + c • imexDiagImplicit A =
      (Matrix.blockDiagonal' M_blk + c • A).blockDiagPart' := by
    ext ⟨a, i⟩ ⟨b, j⟩; by_cases hab : a = b
    · subst hab; simp [imexDiagImplicit_def]
    · simp [imexDiagImplicit_def, Matrix.blockDiagonal'_apply_ne _ _ _ hab,
        Matrix.blockDiagPart'_apply_ne _ hab]
  have hextr (a : α) : (Matrix.blockDiagonal' M_blk + c • A).blockDiagExtract a =
      M_blk a + c • A.blockDiagExtract a := by ext i j; simp
  rw [heq, Matrix.isUnit_blockDiagPart'_iff]; simp_rw [hextr]
section PreorderSplittings
variable [Preorder α] [DecidableLT α] [DecidableEq α]
/-- Implicit lower-block-triangular operator `A^{(1)} = D - L` of the `L`-scheme. -/
def imexLowerImplicit (A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ) : Matrix (Σ a, ι a) (Σ a, ι a) ℝ :=
  A.blockFGSPrecond
/-- Definitional formula for `imexLowerImplicit`. -/
theorem imexLowerImplicit_def (A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ) :
    imexLowerImplicit A = A.blockFGSPrecond := by rfl
/-- Explicit upper-block-triangular operator `A^{(2)} = A - A^{(1)}` of the `L`-scheme. -/
def imexLowerExplicit (A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ) : Matrix (Σ a, ι a) (Σ a, ι a) ℝ :=
  A - A.blockFGSPrecond
/-- Definitional formula for `imexLowerExplicit`. -/
theorem imexLowerExplicit_def (A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ) :
    imexLowerExplicit A = A - A.blockFGSPrecond := by rfl
/-- Implicit upper-block-triangular operator `A^{(1)} = D - U` of the `U`-scheme. -/
def imexUpperImplicit (A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ) : Matrix (Σ a, ι a) (Σ a, ι a) ℝ :=
  A.blockBGSPrecond
/-- Definitional formula for `imexUpperImplicit`. -/
theorem imexUpperImplicit_def (A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ) :
    imexUpperImplicit A = A.blockBGSPrecond := by rfl
/-- Explicit lower-block-triangular operator `A^{(2)} = A - A^{(1)}` of the `U`-scheme. -/
def imexUpperExplicit (A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ) : Matrix (Σ a, ι a) (Σ a, ι a) ℝ :=
  A - A.blockBGSPrecond
/-- Definitional formula for `imexUpperExplicit`. -/
theorem imexUpperExplicit_def (A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ) :
    imexUpperExplicit A = A - A.blockBGSPrecond := by rfl
@[simp, grind =] theorem imexLowerImplicit_add_explicit (A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ) :
    imexLowerImplicit A + imexLowerExplicit A = A := add_sub_cancel _ _
@[simp, grind =] theorem imexUpperImplicit_add_explicit (A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ) :
    imexUpperImplicit A + imexUpperExplicit A = A := add_sub_cancel _ _
/-- `imexLowerImplicit A` equals `A.blockDiagPart' - A.blockStrictLowerNegPart`. -/
theorem imexLowerImplicit_eq_sub (A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ) :
    imexLowerImplicit A = A.blockDiagPart' - A.blockStrictLowerNegPart :=
  Matrix.blockFGSPrecond_def A
/-- `imexUpperImplicit A` equals `A.blockDiagPart' - A.blockStrictUpperNegPart`. -/
theorem imexUpperImplicit_eq_sub (A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ) :
    imexUpperImplicit A = A.blockDiagPart' - A.blockStrictUpperNegPart :=
  Matrix.blockBGSPrecond_def A
/-- Lower block-triangularity of `imexLowerImplicit A`. -/
theorem blockTriangular_imexLowerImplicit (A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ) :
    (imexLowerImplicit A).BlockTriangular (OrderDual.toDual ∘ Sigma.fst) :=
  Matrix.blockTriangular_blockFGSPrecond A
/-- Upper block-triangularity of `imexUpperImplicit A`. -/
theorem blockTriangular_imexUpperImplicit (A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ) :
    (imexUpperImplicit A).BlockTriangular Sigma.fst := Matrix.blockTriangular_blockBGSPrecond A
@[simp, grind =] theorem imexLowerImplicit_transpose (A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ) :
    (imexLowerImplicit A)ᵀ = imexUpperImplicit Aᵀ := by
  rw [imexLowerImplicit_def, imexUpperImplicit_def, Matrix.blockBGSPrecond_transpose]
@[simp, grind =] theorem imexUpperImplicit_transpose (A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ) :
    (imexUpperImplicit A)ᵀ = imexLowerImplicit Aᵀ := by
  rw [imexUpperImplicit_def, imexLowerImplicit_def, Matrix.blockFGSPrecond_transpose]
private lemma imexUpperExplicit_transpose (A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ) :
    (imexUpperExplicit A)ᵀ = imexLowerExplicit Aᵀ := by
  rw [imexUpperExplicit_def, imexLowerExplicit_def, Matrix.transpose_sub,
    Matrix.blockFGSPrecond_transpose]
end PreorderSplittings
private lemma dotProduct_transpose_mulVec_self {I : Type*} [Fintype I]
    (B : Matrix I I ℝ) (v : I → ℝ) : v ⬝ᵥ Bᵀ *ᵥ v = v ⬝ᵥ B *ᵥ v := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
section LinearOrderSplittings
variable [LinearOrder α]
/-- Over a linearly ordered continuum set, `imexLowerExplicit A = -A.blockStrictUpperNegPart`. -/
theorem imexLowerExplicit_eq_neg (A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ) :
    imexLowerExplicit A = -A.blockStrictUpperNegPart := by
  rw [imexLowerExplicit_def, Matrix.blockFGSPrecond_def]; conv_lhs =>
    arg 1; rw [Matrix.eq_blockDiagPart'_sub_blockStrictLowerNegPart_sub_blockStrictUpperNegPart A]
  abel
/-- Over a linearly ordered continuum set, `imexUpperExplicit A = -A.blockStrictLowerNegPart`. -/
theorem imexUpperExplicit_eq_neg (A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ) :
    imexUpperExplicit A = -A.blockStrictLowerNegPart := by
  rw [imexUpperExplicit_def, Matrix.blockBGSPrecond_def]; conv_lhs =>
    arg 1; rw [Matrix.eq_blockDiagPart'_sub_blockStrictLowerNegPart_sub_blockStrictUpperNegPart A]
  abel
variable [Fintype α] [∀ a, Fintype (ι a)]
/-- Decoupled forward-substitution invertibility of the `L`-scheme step pencil. -/
theorem isUnit_blockDiagonal'_add_smul_imexLowerImplicit_iff [∀ a, DecidableEq (ι a)]
    (M_blk : ∀ a, Matrix (ι a) (ι a) ℝ) (A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ) (c : ℝ) :
    IsUnit (Matrix.blockDiagonal' M_blk + c • imexLowerImplicit A) ↔
      ∀ a, IsUnit (M_blk a + c • A.blockDiagExtract a) := by
  have heq : Matrix.blockDiagonal' M_blk + c • imexLowerImplicit A =
      (Matrix.blockDiagonal' M_blk + c • A).blockFGSPrecond := by
    ext ⟨a, i⟩ ⟨b, j⟩; rcases lt_trichotomy b a with hba | rfl | hab
    · simp [imexLowerImplicit_def, Matrix.blockFGSPrecond_def, hba,
        Matrix.blockDiagonal'_apply_ne _ _ _ hba.ne', Matrix.blockDiagPart'_apply_ne _ hba.ne']
    · simp [imexLowerImplicit_def, Matrix.blockFGSPrecond_def]
    · simp [imexLowerImplicit_def, Matrix.blockFGSPrecond_def, not_lt_of_gt hab,
        Matrix.blockDiagonal'_apply_ne _ _ _ hab.ne, Matrix.blockDiagPart'_apply_ne _ hab.ne]
  have hextr (a : α) : (Matrix.blockDiagonal' M_blk + c • A).blockDiagExtract a =
      M_blk a + c • A.blockDiagExtract a := by ext i j; simp
  rw [heq, Matrix.isUnit_blockFGSPrecond_iff]; simp_rw [hextr]
/-- Decoupled backward-substitution invertibility of the `U`-scheme step pencil. -/
theorem isUnit_blockDiagonal'_add_smul_imexUpperImplicit_iff [∀ a, DecidableEq (ι a)]
    (M_blk : ∀ a, Matrix (ι a) (ι a) ℝ) (A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ) (c : ℝ) :
    IsUnit (Matrix.blockDiagonal' M_blk + c • imexUpperImplicit A) ↔
      ∀ a, IsUnit (M_blk a + c • A.blockDiagExtract a) := by
  rw [← Matrix.isUnit_transpose, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.blockDiagonal'_transpose, imexUpperImplicit_transpose,
    isUnit_blockDiagonal'_add_smul_imexLowerImplicit_iff]; exact forall_congr' fun a ↦ by
    rw [← Matrix.isUnit_transpose, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.blockDiagExtract_transpose, Matrix.transpose_transpose, Matrix.transpose_transpose]
private lemma dotProduct_imexLowerImplicit_mulVec_of_isSymm {A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ}
    (hA : A.IsSymm) (v : (Σ a, ι a) → ℝ) :
    v ⬝ᵥ imexLowerImplicit A *ᵥ v = (1 / 2) * (v ⬝ᵥ A.blockDiagPart' *ᵥ v + v ⬝ᵥ A *ᵥ v) := by
  have hU_eq_Lt : A.blockStrictUpperNegPart = A.blockStrictLowerNegPartᵀ := by
    rw [← Matrix.blockStrictUpperNegPart_transpose, hA.eq]
  have hquad_LU : v ⬝ᵥ A.blockStrictUpperNegPart *ᵥ v = v ⬝ᵥ A.blockStrictLowerNegPart *ᵥ v := by
    rw [hU_eq_Lt, dotProduct_transpose_mulVec_self]
  have hA_decomp := congrArg (fun M ↦ v ⬝ᵥ M *ᵥ v)
    (Matrix.eq_blockDiagPart'_sub_blockStrictLowerNegPart_sub_blockStrictUpperNegPart A)
  simp only [Matrix.sub_mulVec, dotProduct_sub] at hA_decomp
  rw [imexLowerImplicit_eq_sub, Matrix.sub_mulVec, dotProduct_sub]; linarith
/-- Exact real quadratic-form identity for the `L`-scheme splitting of a symmetric matrix `A`. -/
theorem imexLower_quadForm_identity {A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ} (hA : A.IsSymm) (θ : ℝ)
    (v : (Σ a, ι a) → ℝ) :
    (θ - 1 / 2) * (v ⬝ᵥ imexLowerImplicit A *ᵥ v) - (1 / 2) * (v ⬝ᵥ imexLowerExplicit A *ᵥ v) =
      (θ / 2) * (v ⬝ᵥ A.blockDiagPart' *ᵥ v) + ((θ - 1) / 2) * (v ⬝ᵥ A *ᵥ v) := by
  rw [imexLowerExplicit_def, ← imexLowerImplicit_def, Matrix.sub_mulVec, dotProduct_sub,
    dotProduct_imexLowerImplicit_mulVec_of_isSymm hA v]; ring
/-- Exact real quadratic-form identity for the `U`-scheme splitting of a symmetric matrix `A`. -/
theorem imexUpper_quadForm_identity {A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ} (hA : A.IsSymm) (θ : ℝ)
    (v : (Σ a, ι a) → ℝ) :
    (θ - 1 / 2) * (v ⬝ᵥ imexUpperImplicit A *ᵥ v) - (1 / 2) * (v ⬝ᵥ imexUpperExplicit A *ᵥ v) =
      (θ / 2) * (v ⬝ᵥ A.blockDiagPart' *ᵥ v) + ((θ - 1) / 2) * (v ⬝ᵥ A *ᵥ v) := by
  rw [← dotProduct_transpose_mulVec_self (imexUpperImplicit A) v,
    ← dotProduct_transpose_mulVec_self (imexUpperExplicit A) v, imexUpperImplicit_transpose,
    imexUpperExplicit_transpose, hA.eq, imexLower_quadForm_identity hA]
/-- For `A.PosSemidef` and `1 ≤ θ`, the `L`-scheme satisfies the quadratic-form bound. -/
theorem imexLower_quadForm_le_of_posSemidef {A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ}
    (hA : A.PosSemidef) {θ : ℝ} (hθ : 1 ≤ θ) (v : (Σ a, ι a) → ℝ) :
    (1 / 2) * (v ⬝ᵥ imexLowerExplicit A *ᵥ v) ≤ (θ - 1 / 2) * (v ⬝ᵥ imexLowerImplicit A *ᵥ v) := by
  have hid := imexLower_quadForm_identity (by simpa using hA.isHermitian : A.IsSymm) θ v
  have hD : 0 ≤ v ⬝ᵥ A.blockDiagPart' *ᵥ v := by
    simpa only [star_trivial, imexDiagImplicit_def] using
      (posSemidef_imexDiagImplicit hA).dotProduct_mulVec_nonneg v
  have hAv : 0 ≤ v ⬝ᵥ A *ᵥ v := by simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg v
  have := mul_nonneg (by linarith : 0 ≤ θ / 2) hD
  have := mul_nonneg (by linarith : 0 ≤ (θ - 1) / 2) hAv; linarith
/-- For `A.PosSemidef` and `1 ≤ θ`, the `U`-scheme satisfies the quadratic-form bound. -/
theorem imexUpper_quadForm_le_of_posSemidef {A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ}
    (hA : A.PosSemidef) {θ : ℝ} (hθ : 1 ≤ θ) (v : (Σ a, ι a) → ℝ) :
    (1 / 2) * (v ⬝ᵥ imexUpperExplicit A *ᵥ v) ≤ (θ - 1 / 2) * (v ⬝ᵥ imexUpperImplicit A *ᵥ v) := by
  have hsymm : A.IsSymm := by simpa using hA.isHermitian
  rw [← dotProduct_transpose_mulVec_self (imexUpperImplicit A) v,
    ← dotProduct_transpose_mulVec_self (imexUpperExplicit A) v,
    imexUpperImplicit_transpose, imexUpperExplicit_transpose, hsymm.eq]
  exact imexLower_quadForm_le_of_posSemidef hA hθ v
end LinearOrderSplittings
end BlockSplittings

/-! ### 3. Two-Level ImEx Scheme and Theorem 3 -/
private lemma eq_iff_eq_of_inner_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y F : V} (h : ∀ w : V, ⟪w, x⟫_ℝ = ⟪w, y⟫_ℝ) : (x = F ↔ y = F) := by rw [ext_inner_left ℝ h]
section TwoLevelImEx
/-- Two-level (`s = 1`) ImEx order-consistency constraints (`a₀ + a₁ = 0`, `a₀ = c₀ + c₁ = d₀`). -/
def IsTwoLevelImExConsistentWeights (a c : Fin 2 → ℝ) (d : Fin 1 → ℝ) : Prop :=
  a 0 + a 1 = 0 ∧ a 0 = c 0 + c 1 ∧ a 0 = d 0
/-- Definitional equivalence for `IsTwoLevelImExConsistentWeights`. -/
theorem isTwoLevelImExConsistentWeights_def (a c : Fin 2 → ℝ) (d : Fin 1 → ℝ) :
    IsTwoLevelImExConsistentWeights a c d ↔ a 0 + a 1 = 0 ∧ a 0 = c 0 + c 1 ∧ a 0 = d 0 := by rfl
/-- Canonical normalized explicit weight `![1]` for the two-level ImEx scheme (`s = 1`). -/
def twoLevelImExWeightD : Fin 1 → ℝ := ![1]
/-- Definitional formula for `twoLevelImExWeightD`. -/
theorem twoLevelImExWeightD_def : twoLevelImExWeightD = ![1] := by rfl
/-- `twoLevelWeightA`, `twoLevelWeightC θ`, and `twoLevelImExWeightD` are consistent. -/
theorem isTwoLevelImExConsistentWeights_twoLevelWeight (θ : ℝ) :
    IsTwoLevelImExConsistentWeights twoLevelWeightA (twoLevelWeightC θ) twoLevelImExWeightD := by
  rw [twoLevelWeightA_def, twoLevelWeightC_def]
  simp [isTwoLevelImExConsistentWeights_def, twoLevelImExWeightD]
/-- Normalized (`a 0 = 1`) solutions of `IsTwoLevelImExConsistentWeights` parameterized by `θ`. -/
theorem isTwoLevelImExConsistentWeights_and_norm_iff {a c : Fin 2 → ℝ} {d : Fin 1 → ℝ} :
    (IsTwoLevelImExConsistentWeights a c d ∧ a 0 = 1) ↔
      ∃ θ : ℝ, a = twoLevelWeightA ∧ c = twoLevelWeightC θ ∧ d = twoLevelImExWeightD := by
  refine ⟨fun ⟨⟨ha, hc, hd⟩, ha0⟩ ↦ ⟨c 0, ?_, ?_, funext fun | 0 => ?_⟩, ?_⟩
  · rw [twoLevelWeightA_def]; exact funext fun | 0 => ha0 | 1 => by simp; linarith
  · rw [twoLevelWeightC_def]; exact funext fun | 0 => rfl | 1 => by simp; linarith
  · simp only [twoLevelImExWeightD, Matrix.cons_val_zero]; linarith
  · rintro ⟨θ, rfl, rfl, rfl⟩
    refine ⟨isTwoLevelImExConsistentWeights_twoLevelWeight θ, ?_⟩; rw [twoLevelWeightA_def]; rfl
section TwoLevelImExDefs
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
/-- Single step of the two-level weighted (`θ`) ImEx scheme:
`M ((1 / τ) • (u_next - u_curr)) + A₁ (θ • u_next + (1 - θ) • u_curr) + A₂ u_curr = F`. -/
def IsTwoLevelImExStep (M A₁ A₂ : V →L[ℝ] V) (τ θ : ℝ) (F u_curr u_next : V) : Prop :=
  M ((1 / τ) • (u_next - u_curr)) + A₁ (θ • u_next + (1 - θ) • u_curr) + A₂ u_curr = F
/-- Definitional unfolding of `IsTwoLevelImExStep`. -/
theorem isTwoLevelImExStep_def (M A₁ A₂ : V →L[ℝ] V) (τ θ : ℝ) (F u_curr u_next : V) :
    IsTwoLevelImExStep M A₁ A₂ τ θ F u_curr u_next = (M ((1 / τ) • (u_next - u_curr)) +
      A₁ (θ • u_next + (1 - θ) • u_curr) + A₂ u_curr = F) := by rfl
@[simp, grind =] theorem isTwoLevelImExStep_iff (M A₁ A₂ : V →L[ℝ] V) (τ θ : ℝ)
    (F u_curr u_next : V) : IsTwoLevelImExStep M A₁ A₂ τ θ F u_curr u_next ↔
      M ((1 / τ) • (u_next - u_curr)) + A₁ (θ • u_next + (1 - θ) • u_curr) + A₂ u_curr = F := by rfl
/-- Equivalence between `IsImExMultistepStep` at `s = 1` and `IsTwoLevelImExStep`. -/
theorem isImExMultistepStep_one_iff (M A₁ A₂ : V →L[ℝ] V) (τ θ : ℝ) (F : V) (u : ℕ → V) (n : ℕ) :
    IsImExMultistepStep M A₁ A₂ τ 1 twoLevelWeightA (twoLevelWeightC θ) twoLevelImExWeightD F u n ↔
      IsTwoLevelImExStep M A₁ A₂ τ θ F (u n) (u (n + 1)) := by
  rw [twoLevelWeightA_def, twoLevelWeightC_def, isImExMultistepStep_iff, isTwoLevelImExStep_iff,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_one]
  simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.add_sub_cancel, twoLevelImExWeightD,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_smul, neg_one_smul,
    ← sub_eq_add_neg, map_smul]
/-- First-order pure ImEx step (`ImEx1`, `θ = 1`). -/
def IsImEx1Step (M A₁ A₂ : V →L[ℝ] V) (τ : ℝ) (F u_curr u_next : V) : Prop :=
  M ((1 / τ) • (u_next - u_curr)) + A₁ u_next + A₂ u_curr = F
@[simp, grind =] theorem isImEx1Step_iff (M A₁ A₂ : V →L[ℝ] V) (τ : ℝ) (F u_curr u_next : V) :
    IsImEx1Step M A₁ A₂ τ F u_curr u_next ↔
      M ((1 / τ) • (u_next - u_curr)) + A₁ u_next + A₂ u_curr = F := by rfl
/-- At `θ = 1`, `IsTwoLevelImExStep` specializes to `IsImEx1Step`. -/
theorem isTwoLevelImExStep_one_iff (M A₁ A₂ : V →L[ℝ] V) (τ : ℝ) (F u_curr u_next : V) :
    IsTwoLevelImExStep M A₁ A₂ τ 1 F u_curr u_next ↔ IsImEx1Step M A₁ A₂ τ F u_curr u_next := by
  simp [isTwoLevelImExStep_iff, isImEx1Step_iff]
/-- Operator-pencil form of `IsTwoLevelImExStep`. -/
theorem isTwoLevelImExStep_iff_pencil {M A₁ A₂ : V →L[ℝ] V} {τ : ℝ} (hτ : τ ≠ 0) (θ : ℝ)
    (F u_curr u_next : V) : IsTwoLevelImExStep M A₁ A₂ τ θ F u_curr u_next ↔
      (M + (τ * θ) • A₁) ((1 / τ) • (u_next - u_curr)) + (A₁ + A₂) u_curr = F := by
  rw [isTwoLevelImExStep_iff]; refine eq_iff_eq_of_inner_eq fun w ↦ ?_
  simp only [_root_.add_apply, _root_.smul_apply, map_add, map_sub, map_smul,
    inner_add_right, inner_sub_right, real_inner_smul_right]; field_simp; ring
/-- Linear isolation of `u_next` in `IsTwoLevelImExStep`. -/
theorem isTwoLevelImExStep_iff_linear_eq {M A₁ A₂ : V →L[ℝ] V} {τ : ℝ} (hτ : τ ≠ 0) (θ : ℝ)
    (F u_curr u_next : V) : IsTwoLevelImExStep M A₁ A₂ τ θ F u_curr u_next ↔
      (M + (τ * θ) • A₁) u_next = τ • F + (M - (τ * (1 - θ)) • A₁ - τ • A₂) u_curr := by
  rw [isTwoLevelImExStep_iff]; constructor <;> intro h <;> refine ext_inner_left ℝ fun w ↦ ?_ <;>
    have hw := congrArg (fun z : V ↦ ⟪w, z⟫_ℝ) h <;>
    simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, map_add, map_sub, map_smul,
      inner_add_right, inner_sub_right, real_inner_smul_right] at hw ⊢
  · linear_combination (norm := skip) τ * hw; field_simp; ring
  · linear_combination (norm := skip) (1 / τ) * hw; field_simp; ring
end TwoLevelImExDefs
private lemma existsUnique_apply_eq_of_isUnit_clm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {L : V →L[ℝ] V} (hL : IsUnit L) (y : V) : ∃! x : V, L x = y := by
  obtain ⟨u, rfl⟩ := hL; refine ⟨(↑u⁻¹ : V →L[ℝ] V) y, ?_, fun x hx ↦ ?_⟩
  · simpa only [mul_apply_eq_comp, one_apply_eq_self] using DFunLike.congr_fun u.mul_inv y
  · have h1 := congrArg (fun w : V ↦ (↑u⁻¹ : V →L[ℝ] V) w) hx
    have h2 : (↑u⁻¹ : V →L[ℝ] V) ((u : V →L[ℝ] V) x) = x := by
      simpa only [mul_apply_eq_comp, one_apply_eq_self] using DFunLike.congr_fun u.inv_mul x
    exact h2.symm.trans h1
private lemma isStrictlyPositive_add_nonneg {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {P Q : V →L[ℝ] V}
    (hP : IsStrictlyPositive P) (hQ : 0 ≤ Q) : IsStrictlyPositive (P + Q) := by
  obtain ⟨hPsa, c, hc, hcoer⟩ := ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mp hP
  have hQpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hQ
  refine ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mpr
    ⟨hPsa.add hQpos.isSelfAdjoint, c, hc, fun x ↦ ?_⟩
  have hQx : 0 ≤ ⟪x, Q x⟫_ℝ := hQpos.inner_nonneg_right x
  have hPx : c * ‖x‖ ^ 2 ≤ ⟪x, P x⟫_ℝ := hcoer x
  change c * ‖x‖ ^ 2 ≤ ⟪x, (P + Q) x⟫_ℝ; rw [_root_.add_apply, inner_add_right]; linarith

section HilbertTwoLevel
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
/-- Unique solvability of `IsTwoLevelImExStep` under `0 < τ`, `IsStrictlyPositive M`,
`0 ≤ A₁ + A₂`, and `(1 / 2) • A₂ ≤ (θ - 1 / 2) • A₁`. -/
theorem existsUnique_twoLevelImExStep {M A₁ A₂ : V →L[ℝ] V} {τ θ : ℝ}
    (hτ : 0 < τ) (hM : IsStrictlyPositive M) (hA : 0 ≤ A₁ + A₂)
    (hsplit : (1 / 2 : ℝ) • A₂ ≤ (θ - 1 / 2) • A₁) (F u_curr : V) :
    ∃! u_next : V, IsTwoLevelImExStep M A₁ A₂ τ θ F u_curr u_next := by
  have hθA₁_eq : θ • A₁ = ((θ - 1 / 2) • A₁ - (1 / 2 : ℝ) • A₂) + (1 / 2 : ℝ) • (A₁ + A₂) := by
    ext x; simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply]; module
  have hθA₁ : 0 ≤ θ • A₁ := by
    rw [hθA₁_eq]; exact add_nonneg (sub_nonneg.mpr hsplit) (smul_nonneg (by positivity) hA)
  have hτθA₁ : 0 ≤ (τ * θ) • A₁ := by rw [mul_smul]; exact smul_nonneg hτ.le hθA₁
  simp_rw [isTwoLevelImExStep_iff_linear_eq hτ.ne' θ F u_curr]
  exact existsUnique_apply_eq_of_isUnit_clm (isStrictlyPositive_add_nonneg hM hτθA₁).isUnit _
/-- Two-level ImEx energy stability under the real quadratic-form bound
`∀ v, (1 / 2) * ⟪v, A₂ v⟫_ℝ ≤ (θ - 1 / 2) * ⟪v, A₁ v⟫_ℝ`. -/
theorem two_level_imex_stability_of_quadForm {M A₁ A₂ : V →L[ℝ] V} {τ θ : ℝ} {F u_curr u_next : V}
    (hτ : 0 < τ) (hM : IsStrictlyPositive M) (hA : 0 ≤ A₁ + A₂)
    (hquad : ∀ v : V, (1 / 2) * ⟪v, A₂ v⟫_ℝ ≤ (θ - 1 / 2) * ⟪v, A₁ v⟫_ℝ)
    (hstep : IsTwoLevelImExStep M A₁ A₂ τ θ F u_curr u_next) : opSeminorm (A₁ + A₂) u_next ^ 2 ≤
      opSeminorm (A₁ + A₂) u_curr ^ 2 + (τ / 2) * opSeminorm (Ring.inverse M) F ^ 2 := by
  set A : V →L[ℝ] V := A₁ + A₂; have hApos := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  set v : V := (1 / τ) • (u_next - u_curr); have hτ0 : τ ≠ 0 := hτ.ne'
  have hF_eq : F = M v + ((τ * (θ - 1 / 2)) • A₁ v - (τ / 2) • A₂ v) +
      (1 / 2 : ℝ) • A (u_next + u_curr) := by
    rw [← hstep]; refine ext_inner_left ℝ fun w ↦ ?_; dsimp only [v, A]
    simp only [_root_.add_apply, map_add, map_sub, map_smul, inner_add_right, inner_sub_right,
      real_inner_smul_right]; field_simp; ring
  have hinner_eq : ⟪F, v⟫_ℝ = ⟪v, M v⟫_ℝ +
      τ * ((θ - 1 / 2) * ⟪v, A₁ v⟫_ℝ - (1 / 2) * ⟪v, A₂ v⟫_ℝ) +
      (1 / (2 * τ)) * (⟪u_next, A u_next⟫_ℝ - ⟪u_curr, A u_curr⟫_ℝ) := by
    rw [real_inner_comm]; conv_lhs => rw [hF_eq]
    rw [inner_add_right, inner_add_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right]
    have hv_last : (1 / 2 : ℝ) * ⟪v, A (u_next + u_curr)⟫_ℝ =
        (1 / (2 * τ)) * (⟪u_next, A u_next⟫_ℝ - ⟪u_curr, A u_curr⟫_ℝ) := by
      dsimp only [v]
      rw [real_inner_smul_left, inner_apply_add_sub_of_isSelfAdjoint hApos.isSelfAdjoint]; ring
    rw [hv_last]; ring
  have hcauchy := inner_le_eps_opSeminorm_sq_add_dual hM zero_lt_one F v
  rw [one_mul, mul_one, opSeminorm_sq_of_nonneg hM.nonneg v] at hcauchy
  have hdiss := mul_nonneg hτ.le (sub_nonneg.mpr (hquad v))
  have hmul := mul_le_mul_of_nonneg_left (by linarith :
    (1 / (2 * τ)) * (⟪u_next, A u_next⟫_ℝ - ⟪u_curr, A u_curr⟫_ℝ) ≤
      (1 / 4) * opSeminorm (Ring.inverse M) F ^ 2) (by positivity : 0 ≤ 2 * τ)
  rw [show (2 * τ) * ((1 / (2 * τ)) * (⟪u_next, A u_next⟫_ℝ - ⟪u_curr, A u_curr⟫_ℝ)) =
      ⟪u_next, A u_next⟫_ℝ - ⟪u_curr, A u_curr⟫_ℝ by field_simp,
    show (2 * τ) * ((1 / 4) * opSeminorm (Ring.inverse M) F ^ 2) =
      (τ / 2) * opSeminorm (Ring.inverse M) F ^ 2 by ring,
    ← opSeminorm_sq_of_nonneg hA u_next, ← opSeminorm_sq_of_nonneg hA u_curr] at hmul; linarith
/-- Energy stability of the two-level weighted (`θ`) ImEx scheme under `0 < τ`,
`IsStrictlyPositive M`, `0 ≤ A₁ + A₂`, and `(1 / 2) • A₂ ≤ (θ - 1 / 2) • A₁`. -/
theorem two_level_imex_stability {M A₁ A₂ : V →L[ℝ] V} {τ θ : ℝ} {F u_curr u_next : V}
    (hτ : 0 < τ) (hM : IsStrictlyPositive M) (hA : 0 ≤ A₁ + A₂)
    (hsplit : (1 / 2 : ℝ) • A₂ ≤ (θ - 1 / 2) • A₁)
    (hstep : IsTwoLevelImExStep M A₁ A₂ τ θ F u_curr u_next) : opSeminorm (A₁ + A₂) u_next ^ 2 ≤
      opSeminorm (A₁ + A₂) u_curr ^ 2 + (τ / 2) * opSeminorm (Ring.inverse M) F ^ 2 := by
  refine two_level_imex_stability_of_quadForm hτ hM hA (fun v ↦ ?_) hstep
  have hv := inner_self_nonneg_of_nonneg (sub_nonneg.mpr hsplit) v
  simp only [_root_.sub_apply, _root_.smul_apply, inner_sub_right,
    real_inner_smul_right] at hv; linarith
/-- Energy stability of the two-level ImEx scheme under `1 ≤ θ`, `0 ≤ A₁ + A₂`, and `0 ≤ A₁ - A₂`.
-/
theorem two_level_imex_stability_of_sub_nonneg {M A₁ A₂ : V →L[ℝ] V} {τ θ : ℝ} {F u_curr u_next : V}
    (hτ : 0 < τ) (hM : IsStrictlyPositive M) (hA : 0 ≤ A₁ + A₂) (hdiff : 0 ≤ A₁ - A₂) (hθ : 1 ≤ θ)
    (hstep : IsTwoLevelImExStep M A₁ A₂ τ θ F u_curr u_next) : opSeminorm (A₁ + A₂) u_next ^ 2 ≤
      opSeminorm (A₁ + A₂) u_curr ^ 2 + (τ / 2) * opSeminorm (Ring.inverse M) F ^ 2 := by
  have hsplit_eq : (θ - 1 / 2) • A₁ - (1 / 2 : ℝ) • A₂ =
      ((θ - 1) / 2) • (A₁ + A₂) + (θ / 2) • (A₁ - A₂) := by
    ext x; simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply]; module
  refine two_level_imex_stability hτ hM hA ?_ hstep; rw [← sub_nonneg, hsplit_eq]
  exact add_nonneg (smul_nonneg (by linarith) hA) (smul_nonneg (by linarith) hdiff)
/-- Energy stability of the first-order `ImEx1` (`θ = 1`) scheme under `0 ≤ A₁ + A₂` and
`0 ≤ A₁ - A₂`. -/
theorem imex1_stability {M A₁ A₂ : V →L[ℝ] V} {τ : ℝ} {F u_curr u_next : V}
    (hτ : 0 < τ) (hM : IsStrictlyPositive M) (hA : 0 ≤ A₁ + A₂) (hdiff : 0 ≤ A₁ - A₂)
    (hstep : IsImEx1Step M A₁ A₂ τ F u_curr u_next) : opSeminorm (A₁ + A₂) u_next ^ 2 ≤
      opSeminorm (A₁ + A₂) u_curr ^ 2 + (τ / 2) * opSeminorm (Ring.inverse M) F ^ 2 :=
  two_level_imex_stability_of_sub_nonneg hτ hM hA hdiff le_rfl
    ((isTwoLevelImExStep_one_iff M A₁ A₂ τ F u_curr u_next).mpr hstep)
/-- Iterated `N`-step energy stability bound for `IsTwoLevelImExStep`. -/
theorem two_level_imex_stability_steps {M A₁ A₂ : V →L[ℝ] V} {τ θ : ℝ} {F : V} {u : ℕ → V}
    (hτ : 0 < τ) (hM : IsStrictlyPositive M) (hA : 0 ≤ A₁ + A₂)
    (hquad : ∀ v : V, (1 / 2) * ⟪v, A₂ v⟫_ℝ ≤ (θ - 1 / 2) * ⟪v, A₁ v⟫_ℝ) (N : ℕ)
    (hsteps : ∀ k < N, IsTwoLevelImExStep M A₁ A₂ τ θ F (u k) (u (k + 1))) :
    opSeminorm (A₁ + A₂) (u N) ^ 2 ≤
      opSeminorm (A₁ + A₂) (u 0) ^ 2 + (N * τ / 2) * opSeminorm (Ring.inverse M) F ^ 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    have := ih fun k hk ↦ hsteps k (Nat.lt_succ_of_lt hk)
    have := two_level_imex_stability_of_quadForm hτ hM hA hquad (hsteps n (Nat.lt_succ_self n))
    push_cast; linarith
end HilbertTwoLevel
/-- Sharpness witness on `V = ℝ`: violating `(θ - 1 / 2) • A₁ ≥ (1 / 2) • A₂` grows energy. -/
theorem exists_two_level_imex_instability :
    let M : ℝ →L[ℝ] ℝ := 1; let A₁ : ℝ →L[ℝ] ℝ := 1; let A₂ : ℝ →L[ℝ] ℝ := (2 : ℝ) • 1
    let τ : ℝ := 3; let θ : ℝ := 1; let F : ℝ := 0; let u_curr : ℝ := 1; let u_next : ℝ := -5 / 4
    0 < τ ∧ IsStrictlyPositive M ∧ 0 ≤ A₁ + A₂ ∧ ¬ ((1 / 2 : ℝ) • A₂ ≤ (θ - 1 / 2) • A₁) ∧
      IsTwoLevelImExStep M A₁ A₂ τ θ F u_curr u_next ∧
      opSeminorm (A₁ + A₂) u_curr ^ 2 + (τ / 2) * opSeminorm (Ring.inverse M) F ^ 2 <
        opSeminorm (A₁ + A₂) u_next ^ 2 := by
  have h1 : (0 : ℝ →L[ℝ] ℝ) ≤ 1 :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one
  have hA : (0 : ℝ →L[ℝ] ℝ) ≤ 1 + (2 : ℝ) • 1 := add_nonneg h1 (smul_nonneg (by norm_num) h1)
  refine ⟨by norm_num, isUnit_one.isStrictlyPositive h1, hA, ?_, ?_, ?_⟩
  · intro hle; have hv := inner_self_nonneg_of_nonneg (sub_nonneg.mpr hle) (1 : ℝ)
    simp only [_root_.sub_apply, _root_.smul_apply, one_apply_eq_self, smul_eq_mul,
      RCLike.inner_apply] at hv; norm_num at hv
  · rw [isTwoLevelImExStep_iff]; simp only [_root_.smul_apply, one_apply_eq_self, smul_eq_mul]
    norm_num
  · rw [opSeminorm_sq_of_nonneg hA, opSeminorm_sq_of_nonneg hA, opSeminorm_zero_right]
    simp only [_root_.add_apply, _root_.smul_apply, one_apply_eq_self, smul_eq_mul,
      RCLike.inner_apply, conj_trivial]; norm_num
private lemma isUnit_blockDiagExtract_add_smul {α : Type*} {ι : α → Type*}
    [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)] {M_blk : ∀ a, Matrix (ι a) (ι a) ℝ}
    {A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ} (hM : ∀ a, (M_blk a).PosDef) (hA : A.PosSemidef) {c : ℝ}
    (hc : 0 ≤ c) (a : α) : IsUnit (M_blk a + c • A.blockDiagExtract a) :=
  ((hM a).add_posSemidef ((posSemidef_blockDiagExtract hA a).smul hc)).isUnit
section MatrixTwoLevel
variable {α : Type*} {ι : α → Type*} [Fintype α] [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]
/-- Decoupled matrix-level unique solvability of the two-level `D`-scheme for all `0 ≤ θ`. -/
theorem existsUnique_twoLevelImExStep_matrix_D [DecidableEq α] {M_blk : ∀ a, Matrix (ι a) (ι a) ℝ}
    {A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ} {τ θ : ℝ} (hτ : 0 < τ) (hθ : 0 ≤ θ)
    (hM : ∀ a, (M_blk a).PosDef) (hA : A.PosSemidef) (F u_curr : EuclideanSpace ℝ (Σ a, ι a)) :
    ∃! u_next : EuclideanSpace ℝ (Σ a, ι a),
      IsTwoLevelImExStep (matrixToCLM (Matrix.blockDiagonal' M_blk))
        (matrixToCLM (imexDiagImplicit A)) (matrixToCLM (imexDiagExplicit A))
        τ θ F u_curr u_next := by
  simp_rw [isTwoLevelImExStep_iff_linear_eq hτ.ne' θ F u_curr]
  refine existsUnique_apply_eq_of_isUnit_clm ?_ _; rw [← matrixToCLM_smul, ← matrixToCLM_add,
    isUnit_matrixToCLM_iff, isUnit_blockDiagonal'_add_smul_imexDiagImplicit_iff]
  exact isUnit_blockDiagExtract_add_smul hM hA (mul_nonneg hτ.le hθ)
/-- Decoupled matrix-level unique solvability of the two-level `L`-scheme for all `0 ≤ θ`. -/
theorem existsUnique_twoLevelImExStep_matrix_L [LinearOrder α] {M_blk : ∀ a, Matrix (ι a) (ι a) ℝ}
    {A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ} {τ θ : ℝ} (hτ : 0 < τ) (hθ : 0 ≤ θ)
    (hM : ∀ a, (M_blk a).PosDef) (hA : A.PosSemidef) (F u_curr : EuclideanSpace ℝ (Σ a, ι a)) :
    ∃! u_next : EuclideanSpace ℝ (Σ a, ι a),
      IsTwoLevelImExStep (matrixToCLM (Matrix.blockDiagonal' M_blk))
        (matrixToCLM (imexLowerImplicit A)) (matrixToCLM (imexLowerExplicit A))
        τ θ F u_curr u_next := by
  simp_rw [isTwoLevelImExStep_iff_linear_eq hτ.ne' θ F u_curr]
  refine existsUnique_apply_eq_of_isUnit_clm ?_ _; rw [← matrixToCLM_smul, ← matrixToCLM_add,
    isUnit_matrixToCLM_iff, isUnit_blockDiagonal'_add_smul_imexLowerImplicit_iff]
  exact isUnit_blockDiagExtract_add_smul hM hA (mul_nonneg hτ.le hθ)
/-- Decoupled matrix-level unique solvability of the two-level `U`-scheme for all `0 ≤ θ`. -/
theorem existsUnique_twoLevelImExStep_matrix_U [LinearOrder α] {M_blk : ∀ a, Matrix (ι a) (ι a) ℝ}
    {A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ} {τ θ : ℝ} (hτ : 0 < τ) (hθ : 0 ≤ θ)
    (hM : ∀ a, (M_blk a).PosDef) (hA : A.PosSemidef) (F u_curr : EuclideanSpace ℝ (Σ a, ι a)) :
    ∃! u_next : EuclideanSpace ℝ (Σ a, ι a),
      IsTwoLevelImExStep (matrixToCLM (Matrix.blockDiagonal' M_blk))
        (matrixToCLM (imexUpperImplicit A)) (matrixToCLM (imexUpperExplicit A))
        τ θ F u_curr u_next := by
  simp_rw [isTwoLevelImExStep_iff_linear_eq hτ.ne' θ F u_curr]
  refine existsUnique_apply_eq_of_isUnit_clm ?_ _; rw [← matrixToCLM_smul, ← matrixToCLM_add,
    isUnit_matrixToCLM_iff, isUnit_blockDiagonal'_add_smul_imexUpperImplicit_iff]
  exact isUnit_blockDiagExtract_add_smul hM hA (mul_nonneg hτ.le hθ)
/-- Unconditional energy stability of the two-level `L`-scheme (`1 ≤ θ`, `M.PosDef`). -/
theorem two_level_imex_matrix_L_stability [LinearOrder α] {M A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ}
    {τ θ : ℝ} {F u_curr u_next : EuclideanSpace ℝ (Σ a, ι a)}
    (hτ : 0 < τ) (hθ : 1 ≤ θ) (hM : M.PosDef) (hA : A.PosSemidef)
    (hstep : IsTwoLevelImExStep (matrixToCLM M) (matrixToCLM (imexLowerImplicit A))
      (matrixToCLM (imexLowerExplicit A)) τ θ F u_curr u_next) :
    opSeminorm (matrixToCLM A) u_next ^ 2 ≤ opSeminorm (matrixToCLM A) u_curr ^ 2 +
      (τ / 2) * opSeminorm (Ring.inverse (matrixToCLM M)) F ^ 2 := by
  have hsum : matrixToCLM (imexLowerImplicit A) + matrixToCLM (imexLowerExplicit A) =
      matrixToCLM A := by rw [← matrixToCLM_add, imexLowerImplicit_add_explicit]
  rw [← hsum]; refine two_level_imex_stability_of_quadForm hτ
    (isStrictlyPositive_matrixToCLM_iff M |>.mpr hM)
    (by rw [hsum, nonneg_matrixToCLM_iff]; exact hA) (fun v ↦ ?_) hstep
  rw [inner_matrixToCLM_right, inner_matrixToCLM_right]
  exact imexLower_quadForm_le_of_posSemidef hA hθ v.ofLp
/-- Unconditional energy stability of the two-level `U`-scheme (`1 ≤ θ`, `M.PosDef`). -/
theorem two_level_imex_matrix_U_stability [LinearOrder α] {M A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ}
    {τ θ : ℝ} {F u_curr u_next : EuclideanSpace ℝ (Σ a, ι a)}
    (hτ : 0 < τ) (hθ : 1 ≤ θ) (hM : M.PosDef) (hA : A.PosSemidef)
    (hstep : IsTwoLevelImExStep (matrixToCLM M) (matrixToCLM (imexUpperImplicit A))
      (matrixToCLM (imexUpperExplicit A)) τ θ F u_curr u_next) :
    opSeminorm (matrixToCLM A) u_next ^ 2 ≤ opSeminorm (matrixToCLM A) u_curr ^ 2 +
      (τ / 2) * opSeminorm (Ring.inverse (matrixToCLM M)) F ^ 2 := by
  have hsum : matrixToCLM (imexUpperImplicit A) + matrixToCLM (imexUpperExplicit A) =
      matrixToCLM A := by rw [← matrixToCLM_add, imexUpperImplicit_add_explicit]
  rw [← hsum]; refine two_level_imex_stability_of_quadForm hτ
    (isStrictlyPositive_matrixToCLM_iff M |>.mpr hM)
    (by rw [hsum, nonneg_matrixToCLM_iff]; exact hA) (fun v ↦ ?_) hstep
  rw [inner_matrixToCLM_right, inner_matrixToCLM_right]
  exact imexUpper_quadForm_le_of_posSemidef hA hθ v.ofLp
/-- Unconditional energy stability of the fine-scale FVM two-level `D`-scheme for `1 ≤ θ`. -/
theorem two_level_imex_fvm_diag_stability [DecidableEq α] (mesh : FVMMulticontinuumMesh α ι)
    [IsAdmissibleFVMMesh mesh] {τ θ : ℝ} {F u_curr u_next : EuclideanSpace ℝ (Σ a, ι a)}
    (hτ : 0 < τ) (hθ : 1 ≤ θ) (hstep : IsTwoLevelImExStep (matrixToCLM (fvmMass mesh))
      (matrixToCLM (imexDiagImplicit (fvmStiffness mesh)))
      (matrixToCLM (imexDiagExplicit (fvmStiffness mesh))) τ θ F u_curr u_next) :
    opSeminorm (matrixToCLM (fvmStiffness mesh)) u_next ^ 2 ≤
      opSeminorm (matrixToCLM (fvmStiffness mesh)) u_curr ^ 2 +
        (τ / 2) * opSeminorm (Ring.inverse (matrixToCLM (fvmMass mesh))) F ^ 2 := by
  have hsum : matrixToCLM (imexDiagImplicit (fvmStiffness mesh)) +
      matrixToCLM (imexDiagExplicit (fvmStiffness mesh)) = matrixToCLM (fvmStiffness mesh) := by
    rw [← matrixToCLM_add, imexDiagImplicit_add_explicit]
  rw [← hsum]; exact two_level_imex_stability_of_sub_nonneg hτ
    (isStrictlyPositive_matrixToCLM_iff _ |>.mpr (fvmMass_posDef mesh))
    (by rw [← matrixToCLM_add]; exact nonneg_matrixToCLM_fvm_imexDiag_add mesh)
    (by rw [← matrixToCLM_sub]; exact nonneg_matrixToCLM_fvm_imexDiag_sub mesh) hθ hstep
end MatrixTwoLevel
section NlmcTwoLevel
variable {α : Type*} {ι κ : α → Type*} [LinearOrder α] [Fintype α] [∀ a, Finite (ι a)]
  [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)] (mesh : FVMMulticontinuumMesh α ι)
  [IsAdmissibleFVMMesh mesh] (R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ) {c_H vol_H : ∀ a, κ a → ℝ}
/-- Unconditional energy stability of the coarse-scale NLMC two-level `L`-scheme for `1 ≤ θ`. -/
theorem two_level_imex_nlmc_L_stability (hc : ∀ a i, 0 < c_H a i) (hvol : ∀ a i, 0 < vol_H a i)
    {τ θ : ℝ} {F u_curr u_next : EuclideanSpace ℝ (Σ a, κ a)} (hτ : 0 < τ) (hθ : 1 ≤ θ)
    (hstep : IsTwoLevelImExStep (matrixToCLM (nlmcCoarseMass c_H vol_H))
      (matrixToCLM (imexLowerImplicit (nlmcCoarseStiffness mesh R)))
      (matrixToCLM (imexLowerExplicit (nlmcCoarseStiffness mesh R))) τ θ F u_curr u_next) :
    opSeminorm (matrixToCLM (nlmcCoarseStiffness mesh R)) u_next ^ 2 ≤
      opSeminorm (matrixToCLM (nlmcCoarseStiffness mesh R)) u_curr ^ 2 +
        (τ / 2) * opSeminorm (Ring.inverse (matrixToCLM (nlmcCoarseMass c_H vol_H))) F ^ 2 :=
  two_level_imex_matrix_L_stability hτ hθ (nlmcCoarseMass_posDef hc hvol)
    (nlmcCoarseStiffness_posSemidef mesh R) hstep
/-- Unconditional energy stability of the coarse-scale NLMC two-level `U`-scheme for `1 ≤ θ`. -/
theorem two_level_imex_nlmc_U_stability (hc : ∀ a i, 0 < c_H a i) (hvol : ∀ a i, 0 < vol_H a i)
    {τ θ : ℝ} {F u_curr u_next : EuclideanSpace ℝ (Σ a, κ a)} (hτ : 0 < τ) (hθ : 1 ≤ θ)
    (hstep : IsTwoLevelImExStep (matrixToCLM (nlmcCoarseMass c_H vol_H))
      (matrixToCLM (imexUpperImplicit (nlmcCoarseStiffness mesh R)))
      (matrixToCLM (imexUpperExplicit (nlmcCoarseStiffness mesh R))) τ θ F u_curr u_next) :
    opSeminorm (matrixToCLM (nlmcCoarseStiffness mesh R)) u_next ^ 2 ≤
      opSeminorm (matrixToCLM (nlmcCoarseStiffness mesh R)) u_curr ^ 2 +
        (τ / 2) * opSeminorm (Ring.inverse (matrixToCLM (nlmcCoarseMass c_H vol_H))) F ^ 2 :=
  two_level_imex_matrix_U_stability hτ hθ (nlmcCoarseMass_posDef hc hvol)
    (nlmcCoarseStiffness_posSemidef mesh R) hstep
end NlmcTwoLevel
end TwoLevelImEx

/-! ### 4. Three-Level ImEx Scheme and Named Specializations -/
section ThreeLevelImEx
/-- Three-level (`s = 2`) ImEx Taylor order-consistency constraints. -/
def IsThreeLevelImExConsistentWeights (a c : Fin 3 → ℝ) (d : Fin 2 → ℝ) : Prop :=
  a 0 + a 1 + a 2 = 0 ∧ a 0 - a 2 = c 0 + c 1 + c 2 ∧ a 0 - a 2 = d 0 + d 1 ∧
    (a 0 + a 2) / 2 = c 0 - c 2 ∧ (a 0 + a 2) / 2 = -d 1
/-- Definitional equivalence for `IsThreeLevelImExConsistentWeights`. -/
theorem isThreeLevelImExConsistentWeights_def (a c : Fin 3 → ℝ) (d : Fin 2 → ℝ) :
    IsThreeLevelImExConsistentWeights a c d ↔ a 0 + a 1 + a 2 = 0 ∧ a 0 - a 2 = c 0 + c 1 + c 2 ∧
      a 0 - a 2 = d 0 + d 1 ∧ (a 0 + a 2) / 2 = c 0 - c 2 ∧ (a 0 + a 2) / 2 = -d 1 := by rfl
/-- Canonical explicit stiffness weights `![1 / 2 + μ, 1 / 2 - μ]` for `s = 2`. -/
def threeLevelImExWeightD (μ : ℝ) : Fin 2 → ℝ := ![1 / 2 + μ, 1 / 2 - μ]
/-- Definitional formula for `threeLevelImExWeightD`. -/
theorem threeLevelImExWeightD_def (μ : ℝ) :
    threeLevelImExWeightD μ = ![1 / 2 + μ, 1 / 2 - μ] := by rfl
/-- `threeLevelWeightA μ`, `threeLevelWeightC μ σ`, and `threeLevelImExWeightD μ` are consistent. -/
theorem isThreeLevelImExConsistentWeights_threeLevelWeight (μ σ : ℝ) :
    IsThreeLevelImExConsistentWeights (threeLevelWeightA μ) (threeLevelWeightC μ σ)
      (threeLevelImExWeightD μ) := by
  rw [threeLevelWeightA_def, threeLevelWeightC_def]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [threeLevelImExWeightD, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; ring)
/-- Normalized (`a 0 - a 2 = 1`) solutions of `IsThreeLevelImExConsistentWeights`. -/
theorem isThreeLevelImExConsistentWeights_and_norm_iff {a c : Fin 3 → ℝ} {d : Fin 2 → ℝ} :
    (IsThreeLevelImExConsistentWeights a c d ∧ a 0 - a 2 = 1) ↔
      ∃ μ σ : ℝ, a = threeLevelWeightA μ ∧ c = threeLevelWeightC μ σ ∧
        d = threeLevelImExWeightD μ := by
  refine ⟨fun ⟨⟨ha_sum, hc_sum, hd_sum, hc_diff, hd_diff⟩, hnorm⟩ ↦ ⟨a 0, c 2, ?_, ?_, ?_⟩, ?_⟩
  · rw [threeLevelWeightA_def]; funext i; fin_cases i <;> simp <;> linarith
  · rw [threeLevelWeightC_def]; funext i; fin_cases i <;> simp <;> linarith
  · funext i; fin_cases i <;> simp [threeLevelImExWeightD] <;> linarith
  · rintro ⟨μ, σ, rfl, rfl, rfl⟩
    refine ⟨isThreeLevelImExConsistentWeights_threeLevelWeight μ σ, ?_⟩
    rw [threeLevelWeightA_def]; simp only [Matrix.cons_val_zero, Matrix.cons_val]; ring
section ThreeLevelDefsAndDecomposition
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
/-- Single step of the three-level `(μ, σ)` ImEx scheme. -/
def IsThreeLevelImExStep (M A₁ A₂ : V →L[ℝ] V) (τ μ σ : ℝ) (F u_prev u_curr u_next : V) : Prop :=
  M (μ • ((1 / τ) • (u_next - u_curr)) + (1 - μ) • ((1 / τ) • (u_curr - u_prev))) +
    A₁ ((σ + μ - 1 / 2) • u_next - (2 * σ + μ - 3 / 2) • u_curr + σ • u_prev) +
    A₂ ((μ + 1 / 2) • u_curr - (μ - 1 / 2) • u_prev) = F
/-- Definitional unfolding of `IsThreeLevelImExStep`. -/
theorem isThreeLevelImExStep_def (M A₁ A₂ : V →L[ℝ] V) (τ μ σ : ℝ) (F u_prev u_curr u_next : V) :
    IsThreeLevelImExStep M A₁ A₂ τ μ σ F u_prev u_curr u_next =
      (M (μ • ((1 / τ) • (u_next - u_curr)) + (1 - μ) • ((1 / τ) • (u_curr - u_prev))) +
        A₁ ((σ + μ - 1 / 2) • u_next - (2 * σ + μ - 3 / 2) • u_curr + σ • u_prev) +
        A₂ ((μ + 1 / 2) • u_curr - (μ - 1 / 2) • u_prev) = F) := by rfl
@[simp, grind =] theorem isThreeLevelImExStep_iff (M A₁ A₂ : V →L[ℝ] V) (τ μ σ : ℝ)
    (F u_prev u_curr u_next : V) : IsThreeLevelImExStep M A₁ A₂ τ μ σ F u_prev u_curr u_next ↔
      M (μ • ((1 / τ) • (u_next - u_curr)) + (1 - μ) • ((1 / τ) • (u_curr - u_prev))) +
        A₁ ((σ + μ - 1 / 2) • u_next - (2 * σ + μ - 3 / 2) • u_curr + σ • u_prev) +
        A₂ ((μ + 1 / 2) • u_curr - (μ - 1 / 2) • u_prev) = F := by rfl
/-- At step `n + 1`, `IsImExMultistepStep` for `s = 2` is equivalent to `IsThreeLevelImExStep`. -/
theorem isImExMultistepStep_two_succ_iff (M A₁ A₂ : V →L[ℝ] V) (τ μ σ : ℝ) (F : V) (u : ℕ → V)
    (n : ℕ) : IsImExMultistepStep M A₁ A₂ τ 2 (threeLevelWeightA μ) (threeLevelWeightC μ σ)
      (threeLevelImExWeightD μ) F u (n + 1) ↔
      IsThreeLevelImExStep M A₁ A₂ τ μ σ F (u n) (u (n + 1)) (u (n + 2)) := by
  rw [threeLevelWeightA_def, threeLevelWeightC_def, isImExMultistepStep_iff,
    isThreeLevelImExStep_iff, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_two,
    show n + 1 + 1 - (0 : Fin 3).val = n + 2 from rfl,
    show n + 1 + 1 - (1 : Fin 3).val = n + 1 by omega,
    show n + 1 + 1 - (2 : Fin 3).val = n by omega,
    show n + 1 - (0 : Fin 2).val = n + 1 from rfl, show n + 1 - (1 : Fin 2).val = n by omega]
  simp only [threeLevelImExWeightD, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine eq_iff_eq_of_inner_eq fun w ↦ ?_
  simp only [map_add, map_sub, map_smul, inner_add_right, inner_sub_right,
    real_inner_smul_right]; ring
/-- For `1 ≤ n`, `IsImExMultistepStep` for `s = 2` is equivalent to `IsThreeLevelImExStep`. -/
theorem isImExMultistepStep_two_iff (M A₁ A₂ : V →L[ℝ] V) (τ μ σ : ℝ) (F : V) (u : ℕ → V) {n : ℕ}
    (hn : 1 ≤ n) : IsImExMultistepStep M A₁ A₂ τ 2 (threeLevelWeightA μ) (threeLevelWeightC μ σ)
      (threeLevelImExWeightD μ) F u n ↔
      IsThreeLevelImExStep M A₁ A₂ τ μ σ F (u (n - 1)) (u n) (u (n + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using isImExMultistepStep_two_succ_iff M A₁ A₂ τ μ σ F u m
/-- Auxiliary second-difference operator `A_{\mathrm{I}} = μ • M + (τ * σ) • A₁`. -/
def imexThreeLevelAI (M A₁ : V →L[ℝ] V) (τ μ σ : ℝ) : V →L[ℝ] V := μ • M + (τ * σ) • A₁
/-- Definitional formula for `imexThreeLevelAI`. -/
theorem imexThreeLevelAI_def (M A₁ : V →L[ℝ] V) (τ μ σ : ℝ) :
    imexThreeLevelAI M A₁ τ μ σ = μ • M + (τ * σ) • A₁ := by rfl
/-- Auxiliary backward-difference operator `A_{\mathrm{II}} = M + (τ * (μ - 1 / 2)) • A₂`. -/
def imexThreeLevelAII (M A₂ : V →L[ℝ] V) (τ μ : ℝ) : V →L[ℝ] V := M + (τ * (μ - 1 / 2)) • A₂
/-- Definitional formula for `imexThreeLevelAII`. -/
theorem imexThreeLevelAII_def (M A₂ : V →L[ℝ] V) (τ μ : ℝ) :
    imexThreeLevelAII M A₂ τ μ = M + (τ * (μ - 1 / 2)) • A₂ := by rfl
/-- Four-term difference-operator decomposition of `IsThreeLevelImExStep` in terms of
`imexThreeLevelAI`, `imexThreeLevelAII`, `A₁`, and `A₁ + A₂`. -/
theorem isThreeLevelImExStep_iff_fourTerm {M A₁ A₂ : V →L[ℝ] V} {τ : ℝ} (hτ : τ ≠ 0) (μ σ : ℝ)
    (F u_prev u_curr u_next : V) : IsThreeLevelImExStep M A₁ A₂ τ μ σ F u_prev u_curr u_next ↔
      (1 / τ) • imexThreeLevelAI M A₁ τ μ σ (u_next - (2 : ℝ) • u_curr + u_prev) +
        (1 / τ) • imexThreeLevelAII M A₂ τ μ (u_curr - u_prev) +
        (μ - 1 / 2) • A₁ (u_next - u_curr) + (A₁ + A₂) u_curr = F := by
  rw [isThreeLevelImExStep_iff]; refine eq_iff_eq_of_inner_eq fun w ↦ ?_
  simp only [imexThreeLevelAI_def, imexThreeLevelAII_def, _root_.add_apply, _root_.smul_apply,
    map_add, map_sub, map_smul, inner_add_right, inner_sub_right,
    real_inner_smul_right]; field_simp; ring
/-- Three-level ImEx difference-energy operator
`S^{ImEx} = ((1 / τ) * (μ - 1 / 2)) • M + (σ + (μ - 1) / 2) • A₁ - (μ / 2) • A₂`. -/
def imexThreeLevelS (M A₁ A₂ : V →L[ℝ] V) (τ μ σ : ℝ) : V →L[ℝ] V :=
  ((1 / τ) * (μ - 1 / 2)) • M + (σ + (μ - 1) / 2) • A₁ - (μ / 2) • A₂
/-- Definitional formula for `imexThreeLevelS`. -/
theorem imexThreeLevelS_def (M A₁ A₂ : V →L[ℝ] V) (τ μ σ : ℝ) : imexThreeLevelS M A₁ A₂ τ μ σ =
    ((1 / τ) * (μ - 1 / 2)) • M + (σ + (μ - 1) / 2) • A₁ - (μ / 2) • A₂ := by rfl
@[simp, grind =] theorem imexThreeLevelS_apply (M A₁ A₂ : V →L[ℝ] V) (τ μ σ : ℝ) (v : V) :
    imexThreeLevelS M A₁ A₂ τ μ σ v =
      ((1 / τ) * (μ - 1 / 2)) • M v + (σ + (μ - 1) / 2) • A₁ v - (μ / 2) • A₂ v := by rfl
/-- Algebraic identity expressing `imexThreeLevelS` as a linear combination of `imexThreeLevelAI`,
`imexThreeLevelAII`, `A₁`, and `A₁ + A₂`. -/
theorem imexThreeLevelS_eq_fourTerm {M A₁ A₂ : V →L[ℝ] V} {τ : ℝ} (hτ : τ ≠ 0) (μ σ : ℝ) :
    imexThreeLevelS M A₁ A₂ τ μ σ =
      (1 / τ) • imexThreeLevelAI M A₁ τ μ σ - (1 / (2 * τ)) • imexThreeLevelAII M A₂ τ μ +
        (μ / 2 - 1 / 4) • A₁ - (1 / 4 : ℝ) • (A₁ + A₂) := by
  ext v; refine ext_inner_left ℝ fun w ↦ ?_
  simp only [imexThreeLevelS_apply, imexThreeLevelAI_def, imexThreeLevelAII_def,
    _root_.add_apply, _root_.sub_apply, _root_.smul_apply, inner_add_right, inner_sub_right,
    real_inner_smul_right]; field_simp; ring
/-- Positivity of `imexThreeLevelS` under `0 < τ`, `0 ≤ M`, `1 / 2 ≤ μ`, and the splitting bound. -/
theorem imexThreeLevelS_nonneg {M A₁ A₂ : V →L[ℝ] V} {τ μ σ : ℝ} (hτ : 0 < τ) (hM : 0 ≤ M)
    (hμ : 1 / 2 ≤ μ) (hsplit : (μ / 2) • A₂ ≤ (σ + (μ - 1) / 2) • A₁) :
    0 ≤ imexThreeLevelS M A₁ A₂ τ μ σ := by
  rw [imexThreeLevelS_def, add_sub_assoc]
  exact add_nonneg (smul_nonneg (mul_nonneg (one_div_nonneg.mpr hτ.le) (sub_nonneg.mpr hμ)) hM)
    (sub_nonneg.mpr hsplit)
/-- Linear isolation of `u_next` in `IsThreeLevelImExStep`. -/
theorem isThreeLevelImExStep_iff_linear_eq (M A₁ A₂ : V →L[ℝ] V) (τ μ σ : ℝ)
    (F u_prev u_curr u_next : V) : IsThreeLevelImExStep M A₁ A₂ τ μ σ F u_prev u_curr u_next ↔
      ((μ / τ) • M + (σ + μ - 1 / 2) • A₁) u_next =
        F + M ((μ / τ) • u_curr - ((1 - μ) / τ) • (u_curr - u_prev)) +
          A₁ ((2 * σ + μ - 3 / 2) • u_curr - σ • u_prev) -
          A₂ ((μ + 1 / 2) • u_curr - (μ - 1 / 2) • u_prev) := by
  rw [isThreeLevelImExStep_iff]; constructor <;> intro h <;> refine ext_inner_left ℝ fun w ↦ ?_ <;>
    have hw := congrArg (fun z : V ↦ ⟪w, z⟫_ℝ) h <;>
    simp only [_root_.add_apply, _root_.smul_apply, map_add, map_sub, map_smul,
      inner_add_right, inner_sub_right, real_inner_smul_right] at hw ⊢ <;> linear_combination hw
end ThreeLevelDefsAndDecomposition
section HilbertThreeLevel
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
/-- Unique solvability of `IsThreeLevelImExStep` under `0 < τ`, `IsStrictlyPositive M`,
`0 ≤ A₁ + A₂`, `1 / 2 ≤ μ`, and `(μ / 2) • A₂ ≤ (σ + (μ - 1) / 2) • A₁`. -/
theorem existsUnique_threeLevelImExStep {M A₁ A₂ : V →L[ℝ] V} {τ μ σ : ℝ}
    (hτ : 0 < τ) (hM : IsStrictlyPositive M) (hA : 0 ≤ A₁ + A₂)
    (hμ : 1 / 2 ≤ μ) (hsplit : (μ / 2) • A₂ ≤ (σ + (μ - 1) / 2) • A₁) (F u_prev u_curr : V) :
    ∃! u_next : V, IsThreeLevelImExStep M A₁ A₂ τ μ σ F u_prev u_curr u_next := by
  have hA₁_eq : (σ + μ - 1 / 2) • A₁ =
      ((σ + (μ - 1) / 2) • A₁ - (μ / 2) • A₂) + (μ / 2) • (A₁ + A₂) := by
    ext x; simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply]; module
  have hA₁_nonneg : 0 ≤ (σ + μ - 1 / 2) • A₁ := by
    rw [hA₁_eq]; exact add_nonneg (sub_nonneg.mpr hsplit) (smul_nonneg (by linarith) hA)
  have hL := isStrictlyPositive_add_nonneg (hM.smul (div_pos (by linarith) hτ)) hA₁_nonneg
  simp_rw [isThreeLevelImExStep_iff_linear_eq M A₁ A₂ τ μ σ F u_prev u_curr]
  exact existsUnique_apply_eq_of_isUnit_clm hL.isUnit _

/-- Exact quadratic energy identity for `IsThreeLevelImExStep` when `A₁ + A₂` and
`imexThreeLevelS M A₁ A₂ τ μ σ` are self-adjoint. -/
theorem three_level_imex_energy_identity {M A₁ A₂ : V →L[ℝ] V} {τ μ σ : ℝ}
    {F u_prev u_curr u_next : V} (hAsa : IsSelfAdjoint (A₁ + A₂))
    (hSsa : IsSelfAdjoint (imexThreeLevelS M A₁ A₂ τ μ σ))
    (hstep : IsThreeLevelImExStep M A₁ A₂ τ μ σ F u_prev u_curr u_next) :
    (1 / 2) * ⟪u_next - u_prev, ((1 / τ) • M + (μ - 1 / 2) • (A₁ + A₂)) (u_next - u_prev)⟫_ℝ +
      (⟪u_next - u_curr, imexThreeLevelS M A₁ A₂ τ μ σ (u_next - u_curr)⟫_ℝ +
        (1 / 4) * ⟪u_next + u_curr, (A₁ + A₂) (u_next + u_curr)⟫_ℝ) -
      (⟪u_curr - u_prev, imexThreeLevelS M A₁ A₂ τ μ σ (u_curr - u_prev)⟫_ℝ +
        (1 / 4) * ⟪u_curr + u_prev, (A₁ + A₂) (u_curr + u_prev)⟫_ℝ) = ⟪F, u_next - u_prev⟫_ℝ := by
  set w_next : V := u_next - u_curr; set w_curr : V := u_curr - u_prev
  have hw_sum : w_next + w_curr = u_next - u_prev := by dsimp only [w_next, w_curr]; abel
  have hF_decomp : F = (1 / 2 : ℝ) • (((1 / τ) • M + (μ - 1 / 2) • (A₁ + A₂)) (w_next + w_curr)) +
      imexThreeLevelS M A₁ A₂ τ μ σ (w_next - w_curr) +
      (1 / 4 : ℝ) • (A₁ + A₂) ((u_next + u_curr) + (u_curr + u_prev)) := by
    rw [← hstep]; refine ext_inner_left ℝ fun z ↦ ?_; dsimp only [w_next, w_curr]
    simp only [imexThreeLevelS_apply, _root_.add_apply, _root_.smul_apply, map_add, map_sub,
      map_smul, inner_add_right, inner_sub_right, real_inner_smul_right]; ring
  have hpol_S := inner_add_apply_sub_right_of_isSelfAdjoint hSsa w_next w_curr
  have hpol_A : ⟪w_next + w_curr, (A₁ + A₂) ((u_next + u_curr) + (u_curr + u_prev))⟫_ℝ =
      ⟪u_next + u_curr, (A₁ + A₂) (u_next + u_curr)⟫_ℝ -
        ⟪u_curr + u_prev, (A₁ + A₂) (u_curr + u_prev)⟫_ℝ := by
    rw [← show (u_next + u_curr) - (u_curr + u_prev) = w_next + w_curr by
      dsimp only [w_next, w_curr]; abel]; exact inner_apply_add_sub_of_isSelfAdjoint hAsa _ _
  have hinner := congrArg (fun z ↦ ⟪w_next + w_curr, z⟫_ℝ) hF_decomp
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    hpol_S, hpol_A, hw_sum, real_inner_comm F (u_next - u_prev)] at hinner; linarith
/-- Energy stability of the three-level `(μ, σ)` ImEx scheme under `0 < τ`,
`IsStrictlyPositive M`, `0 ≤ A₁ + A₂`, `1 / 2 ≤ μ`, and `(μ / 2) • A₂ ≤ (σ + (μ - 1) / 2) • A₁`. -/
theorem three_level_imex_stability {M A₁ A₂ : V →L[ℝ] V} {τ μ σ : ℝ} {F u_prev u_curr u_next : V}
    (hτ : 0 < τ) (hM : IsStrictlyPositive M) (hA : 0 ≤ A₁ + A₂)
    (hμ : 1 / 2 ≤ μ) (hsplit : (μ / 2) • A₂ ≤ (σ + (μ - 1) / 2) • A₁)
    (hstep : IsThreeLevelImExStep M A₁ A₂ τ μ σ F u_prev u_curr u_next) :
    (1 / 4) * opSeminorm (A₁ + A₂) (u_next + u_curr) ^ 2 +
        opSeminorm (imexThreeLevelS M A₁ A₂ τ μ σ) (u_next - u_curr) ^ 2 ≤
      (1 / 4) * opSeminorm (A₁ + A₂) (u_curr + u_prev) ^ 2 +
        opSeminorm (imexThreeLevelS M A₁ A₂ τ μ σ) (u_curr - u_prev) ^ 2 +
        (τ / 2) * opSeminorm (Ring.inverse M) F ^ 2 := by
  have hApos := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  have hS0 := imexThreeLevelS_nonneg hτ hM.nonneg hμ hsplit
  have hSpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hS0
  have hid := three_level_imex_energy_identity hApos.isSelfAdjoint hSpos.isSelfAdjoint hstep
  have hlead : (1 / 2) * ⟪u_next - u_prev,
        ((1 / τ) • M + (μ - 1 / 2) • (A₁ + A₂)) (u_next - u_prev)⟫_ℝ =
      (1 / (2 * τ)) * opSeminorm M (u_next - u_prev) ^ 2 +
        ((1 / 2) * (μ - 1 / 2)) * ⟪u_next - u_prev, (A₁ + A₂) (u_next - u_prev)⟫_ℝ := by
    rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, opSeminorm_sq_of_nonneg hM.nonneg]; ring
  have hdiss := mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)) (sub_nonneg.mpr hμ))
    (hApos.inner_nonneg_right (u_next - u_prev))
  have hcauchy := inner_le_eps_opSeminorm_sq_add_dual hM (by positivity : 0 < 1 / (2 * τ)) F
    (u_next - u_prev)
  rw [show 1 / (4 * (1 / (2 * τ))) = τ / 2 by have := hτ.ne'; field_simp; ring] at hcauchy
  rw [hlead, ← opSeminorm_sq_of_nonneg hS0 (u_next - u_curr),
    ← opSeminorm_sq_of_nonneg hS0 (u_curr - u_prev), ← opSeminorm_sq_of_nonneg hA (u_next + u_curr),
    ← opSeminorm_sq_of_nonneg hA (u_curr + u_prev)] at hid; linarith
/-- Iterated `N`-step telescoping stability bound for `IsThreeLevelImExStep`. -/
theorem three_level_imex_stability_steps {M A₁ A₂ : V →L[ℝ] V} {τ μ σ : ℝ} {F : V} {u : ℕ → V}
    (hτ : 0 < τ) (hM : IsStrictlyPositive M) (hA : 0 ≤ A₁ + A₂)
    (hμ : 1 / 2 ≤ μ) (hsplit : (μ / 2) • A₂ ≤ (σ + (μ - 1) / 2) • A₁) (N : ℕ)
    (hsteps : ∀ k < N, IsThreeLevelImExStep M A₁ A₂ τ μ σ F (u k) (u (k + 1)) (u (k + 2))) :
    (1 / 4) * opSeminorm (A₁ + A₂) (u (N + 1) + u N) ^ 2 +
        opSeminorm (imexThreeLevelS M A₁ A₂ τ μ σ) (u (N + 1) - u N) ^ 2 ≤
      (1 / 4) * opSeminorm (A₁ + A₂) (u 1 + u 0) ^ 2 +
        opSeminorm (imexThreeLevelS M A₁ A₂ τ μ σ) (u 1 - u 0) ^ 2 +
        (N * τ / 2) * opSeminorm (Ring.inverse M) F ^ 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hprev := ih fun k hk ↦ hsteps k (Nat.lt_succ_of_lt hk)
    have := three_level_imex_stability hτ hM hA hμ hsplit (hsteps n (Nat.lt_succ_self n))
    push_cast; linarith
/-- Energy stability of the three-level `(μ, σ)` ImEx scheme under `0 ≤ A₁ + A₂`, `0 ≤ A₁ - A₂`,
`1 / 2 ≤ μ`, and `1 / 2 ≤ σ`. -/
theorem three_level_imex_stability_of_sub_nonneg {M A₁ A₂ : V →L[ℝ] V} {τ μ σ : ℝ}
    {F u_prev u_curr u_next : V} (hτ : 0 < τ) (hM : IsStrictlyPositive M) (hA : 0 ≤ A₁ + A₂)
    (hdiff : 0 ≤ A₁ - A₂) (hμ : 1 / 2 ≤ μ) (hσ : 1 / 2 ≤ σ)
    (hstep : IsThreeLevelImExStep M A₁ A₂ τ μ σ F u_prev u_curr u_next) :
    (1 / 4) * opSeminorm (A₁ + A₂) (u_next + u_curr) ^ 2 +
        opSeminorm (imexThreeLevelS M A₁ A₂ τ μ σ) (u_next - u_curr) ^ 2 ≤
      (1 / 4) * opSeminorm (A₁ + A₂) (u_curr + u_prev) ^ 2 +
        opSeminorm (imexThreeLevelS M A₁ A₂ τ μ σ) (u_curr - u_prev) ^ 2 +
        (τ / 2) * opSeminorm (Ring.inverse M) F ^ 2 := by
  have hsplit_eq : (σ + (μ - 1) / 2) • A₁ - (μ / 2) • A₂ =
      ((σ - 1 / 2) / 2) • (A₁ + A₂) + ((σ + μ - 1 / 2) / 2) • (A₁ - A₂) := by
    ext x; simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply]; module
  refine three_level_imex_stability hτ hM hA hμ ?_ hstep; rw [← sub_nonneg, hsplit_eq]
  exact add_nonneg (smul_nonneg (by linarith) hA) (smul_nonneg (by linarith) hdiff)
end HilbertThreeLevel

section MatrixThreeLevel
variable {α : Type*} {ι : α → Type*} [Fintype α] [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]
/-- Decoupled matrix-level unique solvability of the three-level `D`-scheme. -/
theorem existsUnique_threeLevelImExStep_matrix_D [DecidableEq α] {M_blk : ∀ a, Matrix (ι a) (ι a) ℝ}
    {A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ} {τ μ σ : ℝ} (hτ : 0 < τ) (hμ : 0 < μ)
    (hσμ : 0 ≤ σ + μ - 1 / 2) (hM : ∀ a, (M_blk a).PosDef) (hA : A.PosSemidef)
    (F u_prev u_curr : EuclideanSpace ℝ (Σ a, ι a)) : ∃! u_next : EuclideanSpace ℝ (Σ a, ι a),
      IsThreeLevelImExStep (matrixToCLM (Matrix.blockDiagonal' M_blk))
        (matrixToCLM (imexDiagImplicit A)) (matrixToCLM (imexDiagExplicit A))
        τ μ σ F u_prev u_curr u_next := by
  simp_rw [isThreeLevelImExStep_iff_linear_eq]; refine existsUnique_apply_eq_of_isUnit_clm ?_ _
  rw [← matrixToCLM_smul, ← matrixToCLM_smul, ← matrixToCLM_add,
    ← Matrix.blockDiagonal'_smul (μ / τ) M_blk, isUnit_matrixToCLM_iff,
    isUnit_blockDiagonal'_add_smul_imexDiagImplicit_iff]
  exact isUnit_blockDiagExtract_add_smul (fun a ↦ (hM a).smul (div_pos hμ hτ)) hA hσμ
/-- Decoupled matrix-level unique solvability of the three-level `L`-scheme. -/
theorem existsUnique_threeLevelImExStep_matrix_L [LinearOrder α] {M_blk : ∀ a, Matrix (ι a) (ι a) ℝ}
    {A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ} {τ μ σ : ℝ} (hτ : 0 < τ) (hμ : 0 < μ)
    (hσμ : 0 ≤ σ + μ - 1 / 2) (hM : ∀ a, (M_blk a).PosDef) (hA : A.PosSemidef)
    (F u_prev u_curr : EuclideanSpace ℝ (Σ a, ι a)) : ∃! u_next : EuclideanSpace ℝ (Σ a, ι a),
      IsThreeLevelImExStep (matrixToCLM (Matrix.blockDiagonal' M_blk))
        (matrixToCLM (imexLowerImplicit A)) (matrixToCLM (imexLowerExplicit A))
        τ μ σ F u_prev u_curr u_next := by
  simp_rw [isThreeLevelImExStep_iff_linear_eq]; refine existsUnique_apply_eq_of_isUnit_clm ?_ _
  rw [← matrixToCLM_smul, ← matrixToCLM_smul, ← matrixToCLM_add,
    ← Matrix.blockDiagonal'_smul (μ / τ) M_blk, isUnit_matrixToCLM_iff,
    isUnit_blockDiagonal'_add_smul_imexLowerImplicit_iff]
  exact isUnit_blockDiagExtract_add_smul (fun a ↦ (hM a).smul (div_pos hμ hτ)) hA hσμ
/-- Decoupled matrix-level unique solvability of the three-level `U`-scheme. -/
theorem existsUnique_threeLevelImExStep_matrix_U [LinearOrder α] {M_blk : ∀ a, Matrix (ι a) (ι a) ℝ}
    {A : Matrix (Σ a, ι a) (Σ a, ι a) ℝ} {τ μ σ : ℝ} (hτ : 0 < τ) (hμ : 0 < μ)
    (hσμ : 0 ≤ σ + μ - 1 / 2) (hM : ∀ a, (M_blk a).PosDef) (hA : A.PosSemidef)
    (F u_prev u_curr : EuclideanSpace ℝ (Σ a, ι a)) : ∃! u_next : EuclideanSpace ℝ (Σ a, ι a),
      IsThreeLevelImExStep (matrixToCLM (Matrix.blockDiagonal' M_blk))
        (matrixToCLM (imexUpperImplicit A)) (matrixToCLM (imexUpperExplicit A))
        τ μ σ F u_prev u_curr u_next := by
  simp_rw [isThreeLevelImExStep_iff_linear_eq]; refine existsUnique_apply_eq_of_isUnit_clm ?_ _
  rw [← matrixToCLM_smul, ← matrixToCLM_smul, ← matrixToCLM_add,
    ← Matrix.blockDiagonal'_smul (μ / τ) M_blk, isUnit_matrixToCLM_iff,
    isUnit_blockDiagonal'_add_smul_imexUpperImplicit_iff]
  exact isUnit_blockDiagExtract_add_smul (fun a ↦ (hM a).smul (div_pos hμ hτ)) hA hσμ
/-- Unconditional energy stability of the fine-scale FVM three-level `D`-scheme (`1 / 2 ≤ μ, σ`). -/
theorem three_level_imex_fvm_diag_stability [DecidableEq α] (mesh : FVMMulticontinuumMesh α ι)
    [IsAdmissibleFVMMesh mesh] {τ μ σ : ℝ} {F u_prev u_curr u_next : EuclideanSpace ℝ (Σ a, ι a)}
    (hτ : 0 < τ) (hμ : 1 / 2 ≤ μ) (hσ : 1 / 2 ≤ σ)
    (hstep : IsThreeLevelImExStep (matrixToCLM (fvmMass mesh))
      (matrixToCLM (imexDiagImplicit (fvmStiffness mesh)))
      (matrixToCLM (imexDiagExplicit (fvmStiffness mesh))) τ μ σ F u_prev u_curr u_next) :
    (1 / 4) * opSeminorm (matrixToCLM (fvmStiffness mesh)) (u_next + u_curr) ^ 2 +
        opSeminorm (imexThreeLevelS (matrixToCLM (fvmMass mesh))
          (matrixToCLM (imexDiagImplicit (fvmStiffness mesh)))
          (matrixToCLM (imexDiagExplicit (fvmStiffness mesh))) τ μ σ) (u_next - u_curr) ^ 2 ≤
      (1 / 4) * opSeminorm (matrixToCLM (fvmStiffness mesh)) (u_curr + u_prev) ^ 2 +
        opSeminorm (imexThreeLevelS (matrixToCLM (fvmMass mesh))
          (matrixToCLM (imexDiagImplicit (fvmStiffness mesh)))
          (matrixToCLM (imexDiagExplicit (fvmStiffness mesh))) τ μ σ) (u_curr - u_prev) ^ 2 +
        (τ / 2) * opSeminorm (Ring.inverse (matrixToCLM (fvmMass mesh))) F ^ 2 := by
  have hsum : matrixToCLM (imexDiagImplicit (fvmStiffness mesh)) +
      matrixToCLM (imexDiagExplicit (fvmStiffness mesh)) = matrixToCLM (fvmStiffness mesh) := by
    rw [← matrixToCLM_add, imexDiagImplicit_add_explicit]
  rw [← hsum]; exact three_level_imex_stability_of_sub_nonneg hτ
    (isStrictlyPositive_matrixToCLM_iff _ |>.mpr (fvmMass_posDef mesh))
    (by rw [← matrixToCLM_add]; exact nonneg_matrixToCLM_fvm_imexDiag_add mesh)
    (by rw [← matrixToCLM_sub]; exact nonneg_matrixToCLM_fvm_imexDiag_sub mesh) hμ hσ hstep
end MatrixThreeLevel

section NamedThreeLevelSpecializations
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
/-- Symmetric three-level ImEx family (`μ = 1 / 2`). -/
def IsSymmetricImExStep (M A₁ A₂ : V →L[ℝ] V) (τ σ : ℝ) (F u_prev u_curr u_next : V) : Prop :=
  M ((1 / (2 * τ)) • (u_next - u_prev)) +
    A₁ (σ • u_next + (1 - 2 * σ) • u_curr + σ • u_prev) + A₂ u_curr = F
@[simp, grind =] theorem isSymmetricImExStep_iff (M A₁ A₂ : V →L[ℝ] V) (τ σ : ℝ)
    (F u_prev u_curr u_next : V) : IsSymmetricImExStep M A₁ A₂ τ σ F u_prev u_curr u_next ↔
      M ((1 / (2 * τ)) • (u_next - u_prev)) +
        A₁ (σ • u_next + (1 - 2 * σ) • u_curr + σ • u_prev) + A₂ u_curr = F := by rfl
/-- At `μ = 1 / 2`, `IsThreeLevelImExStep` specializes to `IsSymmetricImExStep`. -/
theorem isThreeLevelImExStep_half_iff (M A₁ A₂ : V →L[ℝ] V) (τ σ : ℝ) (F u_prev u_curr u_next : V) :
    IsThreeLevelImExStep M A₁ A₂ τ (1 / 2) σ F u_prev u_curr u_next ↔
      IsSymmetricImExStep M A₁ A₂ τ σ F u_prev u_curr u_next := by
  rw [isThreeLevelImExStep_iff, isSymmetricImExStep_iff]; refine eq_iff_eq_of_inner_eq fun w ↦ ?_
  simp only [map_add, map_sub, map_smul, inner_add_right, inner_sub_right,
    real_inner_smul_right]; ring
/-- At `μ = 1 / 2`, `imexThreeLevelS` simplifies to `(σ - 1 / 4) • A₁ - (1 / 4) • A₂`. -/
@[grind =] theorem imexThreeLevelS_half (M A₁ A₂ : V →L[ℝ] V) (τ σ : ℝ) :
    imexThreeLevelS M A₁ A₂ τ (1 / 2) σ = (σ - 1 / 4) • A₁ - (1 / 4 : ℝ) • A₂ := by
  rw [imexThreeLevelS_def, show (1 / τ) * ((1 / 2 : ℝ) - 1 / 2) = 0 by ring,
    show σ + ((1 / 2 : ℝ) - 1) / 2 = σ - 1 / 4 by ring,
    show ((1 / 2 : ℝ) / 2) = 1 / 4 by ring, zero_smul, zero_add]
/-- Leap Frog (`LF`) three-level ImEx step (`μ = 1 / 2`, `σ = 0`). -/
def IsImExLeapFrogStep (M A₁ A₂ : V →L[ℝ] V) (τ : ℝ) (F u_prev u_curr u_next : V) : Prop :=
  M ((1 / (2 * τ)) • (u_next - u_prev)) + A₁ u_curr + A₂ u_curr = F
@[simp, grind =] theorem isImExLeapFrogStep_iff (M A₁ A₂ : V →L[ℝ] V) (τ : ℝ)
    (F u_prev u_curr u_next : V) : IsImExLeapFrogStep M A₁ A₂ τ F u_prev u_curr u_next ↔
      M ((1 / (2 * τ)) • (u_next - u_prev)) + A₁ u_curr + A₂ u_curr = F := by rfl
/-- At `σ = 0`, `IsSymmetricImExStep` specializes to `IsImExLeapFrogStep`. -/
theorem isSymmetricImExStep_zero_iff (M A₁ A₂ : V →L[ℝ] V) (τ : ℝ) (F u_prev u_curr u_next : V) :
    IsSymmetricImExStep M A₁ A₂ τ 0 F u_prev u_curr u_next ↔
      IsImExLeapFrogStep M A₁ A₂ τ F u_prev u_curr u_next := by
  simp [isSymmetricImExStep_iff, isImExLeapFrogStep_iff]
/-- Crank-Nicolson Leap-Frog (`CNLF`) three-level ImEx step (`μ = 1 / 2`, `σ = 1 / 2`). -/
def IsCnlfStep (M A₁ A₂ : V →L[ℝ] V) (τ : ℝ) (F u_prev u_curr u_next : V) : Prop :=
  M ((1 / (2 * τ)) • (u_next - u_prev)) +
    A₁ ((1 / 2 : ℝ) • u_next + (1 / 2 : ℝ) • u_prev) + A₂ u_curr = F
@[simp, grind =] theorem isCnlfStep_iff (M A₁ A₂ : V →L[ℝ] V) (τ : ℝ) (F u_prev u_curr u_next : V) :
    IsCnlfStep M A₁ A₂ τ F u_prev u_curr u_next ↔ M ((1 / (2 * τ)) • (u_next - u_prev)) +
      A₁ ((1 / 2 : ℝ) • u_next + (1 / 2 : ℝ) • u_prev) + A₂ u_curr = F := by rfl
/-- At `σ = 1 / 2`, `IsSymmetricImExStep` specializes to `IsCnlfStep`. -/
theorem isSymmetricImExStep_half_iff (M A₁ A₂ : V →L[ℝ] V) (τ : ℝ) (F u_prev u_curr u_next : V) :
    IsSymmetricImExStep M A₁ A₂ τ (1 / 2) F u_prev u_curr u_next ↔
      IsCnlfStep M A₁ A₂ τ F u_prev u_curr u_next := by
  rw [isSymmetricImExStep_iff, isCnlfStep_iff, show (1 - 2 * (1 / 2 : ℝ)) = 0 by ring, zero_smul,
    add_zero]
/-- Crank-Nicolson Adams-Bashforth (`CNAB`) three-level ImEx family (`μ = 1`). -/
def IsCnabFamilyStep (M A₁ A₂ : V →L[ℝ] V) (τ σ : ℝ) (F u_prev u_curr u_next : V) : Prop :=
  M ((1 / τ) • (u_next - u_curr)) + A₁ ((σ + 1 / 2) • u_next - (2 * σ - 1 / 2) • u_curr +
    σ • u_prev) + A₂ ((3 / 2 : ℝ) • u_curr - (1 / 2 : ℝ) • u_prev) = F
@[simp, grind =] theorem isCnabFamilyStep_iff (M A₁ A₂ : V →L[ℝ] V) (τ σ : ℝ)
    (F u_prev u_curr u_next : V) : IsCnabFamilyStep M A₁ A₂ τ σ F u_prev u_curr u_next ↔
      M ((1 / τ) • (u_next - u_curr)) + A₁ ((σ + 1 / 2) • u_next - (2 * σ - 1 / 2) • u_curr +
        σ • u_prev) + A₂ ((3 / 2 : ℝ) • u_curr - (1 / 2 : ℝ) • u_prev) = F := by rfl
/-- At `μ = 1`, `IsThreeLevelImExStep` specializes to `IsCnabFamilyStep`. -/
theorem isThreeLevelImExStep_one_iff (M A₁ A₂ : V →L[ℝ] V) (τ σ : ℝ) (F u_prev u_curr u_next : V) :
    IsThreeLevelImExStep M A₁ A₂ τ 1 σ F u_prev u_curr u_next ↔
      IsCnabFamilyStep M A₁ A₂ τ σ F u_prev u_curr u_next := by
  rw [isThreeLevelImExStep_iff, isCnabFamilyStep_iff]; simp only [one_smul, sub_self, zero_smul,
    add_zero, show (σ + 1 - 1 / 2 : ℝ) = σ + 1 / 2 by ring,
    show (2 * σ + 1 - 3 / 2 : ℝ) = 2 * σ - 1 / 2 by ring,
    show (1 + 1 / 2 : ℝ) = 3 / 2 by ring, show (1 - 1 / 2 : ℝ) = 1 / 2 by ring]
@[simp, grind =] theorem imexThreeLevelS_one (M A₁ A₂ : V →L[ℝ] V) (τ σ : ℝ) :
    imexThreeLevelS M A₁ A₂ τ 1 σ = (1 / (2 * τ)) • M + σ • A₁ - (1 / 2 : ℝ) • A₂ := by
  rw [imexThreeLevelS_def, show (1 / τ) * ((1 : ℝ) - 1 / 2) = 1 / (2 * τ) by ring,
    show σ + ((1 : ℝ) - 1) / 2 = σ by ring]
/-- Second-order Crank-Nicolson Adams-Bashforth (`ImEx2-CNAB`) step (`μ = 1`, `σ = 0`). -/
def IsCnabStep (M A₁ A₂ : V →L[ℝ] V) (τ : ℝ) (F u_prev u_curr u_next : V) : Prop :=
  M ((1 / τ) • (u_next - u_curr)) + A₁ ((1 / 2 : ℝ) • u_next + (1 / 2 : ℝ) • u_curr) +
    A₂ ((3 / 2 : ℝ) • u_curr - (1 / 2 : ℝ) • u_prev) = F
@[simp, grind =] theorem isCnabStep_iff (M A₁ A₂ : V →L[ℝ] V) (τ : ℝ) (F u_prev u_curr u_next : V) :
    IsCnabStep M A₁ A₂ τ F u_prev u_curr u_next ↔
      M ((1 / τ) • (u_next - u_curr)) + A₁ ((1 / 2 : ℝ) • u_next + (1 / 2 : ℝ) • u_curr) +
        A₂ ((3 / 2 : ℝ) • u_curr - (1 / 2 : ℝ) • u_prev) = F := by rfl
/-- At `σ = 0`, `IsCnabFamilyStep` specializes to `IsCnabStep`. -/
theorem isCnabFamilyStep_zero_iff (M A₁ A₂ : V →L[ℝ] V) (τ : ℝ) (F u_prev u_curr u_next : V) :
    IsCnabFamilyStep M A₁ A₂ τ 0 F u_prev u_curr u_next ↔
      IsCnabStep M A₁ A₂ τ F u_prev u_curr u_next := by
  rw [isCnabFamilyStep_iff, isCnabStep_iff, show (0 + 1 / 2 : ℝ) = 1 / 2 by ring, zero_smul,
    add_zero, sub_eq_add_neg (a := (1 / 2 : ℝ) • u_next), ← neg_smul,
    show -(2 * (0 : ℝ) - 1 / 2) = 1 / 2 by ring]
/-- Semi-implicit Backward Differentiation Formula (`SBDF`) three-level ImEx family (`μ = 3 / 2`).
-/
def IsSbdfFamilyStep (M A₁ A₂ : V →L[ℝ] V) (τ σ : ℝ) (F u_prev u_curr u_next : V) : Prop :=
  M ((1 / (2 * τ)) • ((3 : ℝ) • u_next - (4 : ℝ) • u_curr + u_prev)) +
    A₁ ((σ + 1) • u_next - (2 * σ) • u_curr + σ • u_prev) + A₂ ((2 : ℝ) • u_curr - u_prev) = F
@[simp, grind =] theorem isSbdfFamilyStep_iff (M A₁ A₂ : V →L[ℝ] V) (τ σ : ℝ)
    (F u_prev u_curr u_next : V) : IsSbdfFamilyStep M A₁ A₂ τ σ F u_prev u_curr u_next ↔
      M ((1 / (2 * τ)) • ((3 : ℝ) • u_next - (4 : ℝ) • u_curr + u_prev)) +
        A₁ ((σ + 1) • u_next - (2 * σ) • u_curr + σ • u_prev) +
        A₂ ((2 : ℝ) • u_curr - u_prev) = F := by rfl
/-- At `μ = 3 / 2`, `IsThreeLevelImExStep` specializes to `IsSbdfFamilyStep`. -/
theorem isThreeLevelImExStep_threeHalves_iff (M A₁ A₂ : V →L[ℝ] V) (τ σ : ℝ)
    (F u_prev u_curr u_next : V) : IsThreeLevelImExStep M A₁ A₂ τ (3 / 2) σ F u_prev u_curr u_next ↔
      IsSbdfFamilyStep M A₁ A₂ τ σ F u_prev u_curr u_next := by
  rw [isThreeLevelImExStep_iff, isSbdfFamilyStep_iff]; refine eq_iff_eq_of_inner_eq fun w ↦ ?_
  simp only [map_add, map_sub, map_smul, inner_add_right, inner_sub_right,
    real_inner_smul_right]; ring
/-- At `μ = 3 / 2`, `imexThreeLevelS` equals `(1 / τ) • M + (σ + 1 / 4) • A₁ - (3 / 4) • A₂`. -/
@[grind =] theorem imexThreeLevelS_threeHalves (M A₁ A₂ : V →L[ℝ] V) (τ σ : ℝ) :
    imexThreeLevelS M A₁ A₂ τ (3 / 2) σ = (1 / τ) • M + (σ + 1 / 4) • A₁ - (3 / 4 : ℝ) • A₂ := by
  rw [imexThreeLevelS_def, show (1 / τ) * ((3 / 2 : ℝ) - 1 / 2) = 1 / τ by ring,
    show σ + ((3 / 2 : ℝ) - 1) / 2 = σ + 1 / 4 by ring, show ((3 / 2 : ℝ) / 2) = 3 / 4 by ring]
/-- Second-order Semi-Implicit BDF (`ImEx2-SBDF`) step (`μ = 3 / 2`, `σ = 0`). -/
def IsSbdfStep (M A₁ A₂ : V →L[ℝ] V) (τ : ℝ) (F u_prev u_curr u_next : V) : Prop :=
  M ((1 / (2 * τ)) • ((3 : ℝ) • u_next - (4 : ℝ) • u_curr + u_prev)) + A₁ u_next +
    A₂ ((2 : ℝ) • u_curr - u_prev) = F
@[simp, grind =] theorem isSbdfStep_iff (M A₁ A₂ : V →L[ℝ] V) (τ : ℝ) (F u_prev u_curr u_next : V) :
    IsSbdfStep M A₁ A₂ τ F u_prev u_curr u_next ↔
      M ((1 / (2 * τ)) • ((3 : ℝ) • u_next - (4 : ℝ) • u_curr + u_prev)) + A₁ u_next +
        A₂ ((2 : ℝ) • u_curr - u_prev) = F := by rfl
/-- At `σ = 0`, `IsSbdfFamilyStep` specializes to `IsSbdfStep`. -/
theorem isSbdfFamilyStep_zero_iff (M A₁ A₂ : V →L[ℝ] V) (τ : ℝ) (F u_prev u_curr u_next : V) :
    IsSbdfFamilyStep M A₁ A₂ τ 0 F u_prev u_curr u_next ↔
      IsSbdfStep M A₁ A₂ τ F u_prev u_curr u_next := by simp [isSbdfFamilyStep_iff, isSbdfStep_iff]

section StabilityCorollaries
variable [CompleteSpace V] {M A₁ A₂ : V →L[ℝ] V}
/-- Energy stability of `IsSymmetricImExStep` (`μ = 1 / 2`) under `A₂ ≤ (4 * σ - 1) • A₁`. -/
theorem symmetric_imex_stability {τ σ : ℝ} {F u_prev u_curr u_next : V} (hτ : 0 < τ)
    (hM : IsStrictlyPositive M) (hA : 0 ≤ A₁ + A₂) (hsplit : A₂ ≤ (4 * σ - 1) • A₁)
    (hstep : IsSymmetricImExStep M A₁ A₂ τ σ F u_prev u_curr u_next) :
    (1 / 4) * opSeminorm (A₁ + A₂) (u_next + u_curr) ^ 2 +
        opSeminorm ((σ - 1 / 4) • A₁ - (1 / 4 : ℝ) • A₂) (u_next - u_curr) ^ 2 ≤
      (1 / 4) * opSeminorm (A₁ + A₂) (u_curr + u_prev) ^ 2 +
        opSeminorm ((σ - 1 / 4) • A₁ - (1 / 4 : ℝ) • A₂) (u_curr - u_prev) ^ 2 +
        (τ / 2) * opSeminorm (Ring.inverse M) F ^ 2 := by
  have hq : (σ - 1 / 4) • A₁ - ((1 / 2 : ℝ) / 2) • A₂ = (1 / 4 : ℝ) • ((4 * σ - 1) • A₁ - A₂) := by
    ext x; simp only [_root_.sub_apply, _root_.smul_apply]; module
  have hsp : ((1 / 2 : ℝ) / 2) • A₂ ≤ (σ + ((1 / 2 : ℝ) - 1) / 2) • A₁ := by
    rw [show σ + ((1 / 2 : ℝ) - 1) / 2 = σ - 1 / 4 by ring, ← sub_nonneg, hq]
    exact smul_nonneg (by norm_num) (sub_nonneg.mpr hsplit)
  simpa only [imexThreeLevelS_half] using three_level_imex_stability hτ hM hA (le_refl (1 / 2 : ℝ))
    hsp ((isThreeLevelImExStep_half_iff M A₁ A₂ τ σ F u_prev u_curr u_next).mpr hstep)
/-- Energy stability of `CNLF` (`μ = 1 / 2`, `σ = 1 / 2`) under `A₂ ≤ A₁`. -/
theorem cnlf_stability {τ : ℝ} {F u_prev u_curr u_next : V} (hτ : 0 < τ)
    (hM : IsStrictlyPositive M) (hA : 0 ≤ A₁ + A₂) (hsplit : A₂ ≤ A₁)
    (hstep : IsCnlfStep M A₁ A₂ τ F u_prev u_curr u_next) :
    (1 / 4) * opSeminorm (A₁ + A₂) (u_next + u_curr) ^ 2 +
        opSeminorm ((1 / 4 : ℝ) • (A₁ - A₂)) (u_next - u_curr) ^ 2 ≤
      (1 / 4) * opSeminorm (A₁ + A₂) (u_curr + u_prev) ^ 2 +
        opSeminorm ((1 / 4 : ℝ) • (A₁ - A₂)) (u_curr - u_prev) ^ 2 +
        (τ / 2) * opSeminorm (Ring.inverse M) F ^ 2 := by
  have heq : ((1 / 2 : ℝ) - 1 / 4) • A₁ - (1 / 4 : ℝ) • A₂ = (1 / 4 : ℝ) • (A₁ - A₂) := by
    ext x; simp only [_root_.sub_apply, _root_.smul_apply]; module
  simpa only [heq] using symmetric_imex_stability hτ hM hA
    (by simpa only [show (4 * (1 / 2 : ℝ) - 1) = 1 by ring, one_smul] using hsplit)
    ((isSymmetricImExStep_half_iff M A₁ A₂ τ F u_prev u_curr u_next).mpr hstep)
/-- Energy stability of `IsCnabFamilyStep` (`μ = 1`) under `(1 / 2) • A₂ ≤ σ • A₁`. -/
theorem cnab_family_stability {τ σ : ℝ} {F u_prev u_curr u_next : V} (hτ : 0 < τ)
    (hM : IsStrictlyPositive M) (hA : 0 ≤ A₁ + A₂) (hsplit : (1 / 2 : ℝ) • A₂ ≤ σ • A₁)
    (hstep : IsCnabFamilyStep M A₁ A₂ τ σ F u_prev u_curr u_next) :
    (1 / 4) * opSeminorm (A₁ + A₂) (u_next + u_curr) ^ 2 +
        opSeminorm ((1 / (2 * τ)) • M + σ • A₁ - (1 / 2 : ℝ) • A₂) (u_next - u_curr) ^ 2 ≤
      (1 / 4) * opSeminorm (A₁ + A₂) (u_curr + u_prev) ^ 2 +
        opSeminorm ((1 / (2 * τ)) • M + σ • A₁ - (1 / 2 : ℝ) • A₂) (u_curr - u_prev) ^ 2 +
        (τ / 2) * opSeminorm (Ring.inverse M) F ^ 2 := by
  simpa only [imexThreeLevelS_one] using three_level_imex_stability hτ hM hA (by norm_num)
    (by simpa only [show σ + ((1 : ℝ) - 1) / 2 = σ by ring] using hsplit)
    ((isThreeLevelImExStep_one_iff M A₁ A₂ τ σ F u_prev u_curr u_next).mpr hstep)
/-- Energy stability of `IsSbdfFamilyStep` (`μ = 3 / 2`) under `(3 / 4) • A₂ ≤ (σ + 1 / 4) • A₁`. -/
theorem sbdf_family_stability {τ σ : ℝ} {F u_prev u_curr u_next : V} (hτ : 0 < τ)
    (hM : IsStrictlyPositive M) (hA : 0 ≤ A₁ + A₂) (hsplit : (3 / 4 : ℝ) • A₂ ≤ (σ + 1 / 4) • A₁)
    (hstep : IsSbdfFamilyStep M A₁ A₂ τ σ F u_prev u_curr u_next) :
    (1 / 4) * opSeminorm (A₁ + A₂) (u_next + u_curr) ^ 2 +
        opSeminorm ((1 / τ) • M + (σ + 1 / 4) • A₁ - (3 / 4 : ℝ) • A₂) (u_next - u_curr) ^ 2 ≤
      (1 / 4) * opSeminorm (A₁ + A₂) (u_curr + u_prev) ^ 2 +
        opSeminorm ((1 / τ) • M + (σ + 1 / 4) • A₁ - (3 / 4 : ℝ) • A₂) (u_curr - u_prev) ^ 2 +
        (τ / 2) * opSeminorm (Ring.inverse M) F ^ 2 := by
  have hsp : ((3 / 2 : ℝ) / 2) • A₂ ≤ (σ + ((3 / 2 : ℝ) - 1) / 2) • A₁ := by
    simpa only [show ((3 / 2 : ℝ) / 2) = 3 / 4 by ring,
      show σ + ((3 / 2 : ℝ) - 1) / 2 = σ + 1 / 4 by ring] using hsplit
  simpa only [imexThreeLevelS_threeHalves] using three_level_imex_stability hτ hM hA (by norm_num)
    hsp ((isThreeLevelImExStep_threeHalves_iff M A₁ A₂ τ σ F u_prev u_curr u_next).mpr hstep)
/-- Energy stability of `ImEx2-SBDF` (`μ = 3 / 2`, `σ = 0`) under `(3 : ℝ) • A₂ ≤ A₁`. -/
theorem sbdf_stability {τ : ℝ} {F u_prev u_curr u_next : V} (hτ : 0 < τ)
    (hM : IsStrictlyPositive M) (hA : 0 ≤ A₁ + A₂) (hsplit : (3 : ℝ) • A₂ ≤ A₁)
    (hstep : IsSbdfStep M A₁ A₂ τ F u_prev u_curr u_next) :
    (1 / 4) * opSeminorm (A₁ + A₂) (u_next + u_curr) ^ 2 +
        opSeminorm ((1 / τ) • M + (1 / 4 : ℝ) • A₁ - (3 / 4 : ℝ) • A₂) (u_next - u_curr) ^ 2 ≤
      (1 / 4) * opSeminorm (A₁ + A₂) (u_curr + u_prev) ^ 2 +
        opSeminorm ((1 / τ) • M + (1 / 4 : ℝ) • A₁ - (3 / 4 : ℝ) • A₂) (u_curr - u_prev) ^ 2 +
        (τ / 2) * opSeminorm (Ring.inverse M) F ^ 2 := by
  have hq : ((0 : ℝ) + 1 / 4) • A₁ - (3 / 4 : ℝ) • A₂ = (1 / 4 : ℝ) • (A₁ - (3 : ℝ) • A₂) := by
    ext x; simp only [_root_.sub_apply, _root_.smul_apply]; module
  have hsp : (3 / 4 : ℝ) • A₂ ≤ ((0 : ℝ) + 1 / 4) • A₁ := by
    rw [← sub_nonneg, hq]; exact smul_nonneg (by norm_num) (sub_nonneg.mpr hsplit)
  simpa only [zero_add] using sbdf_family_stability hτ hM hA hsp
    ((isSbdfFamilyStep_zero_iff M A₁ A₂ τ F u_prev u_curr u_next).mpr hstep)
end StabilityCorollaries
end NamedThreeLevelSpecializations
end ThreeLevelImEx

/-! ### 5. Non-Vacuity Witness on Coupled Two-Continuum Porous Media -/
/-- Non-vacuity witness on `twoContinuumSampleMesh` for two-level `L`- and three-level `D`-ImEx. -/
theorem exists_twoContinuum_imex_witness (F u₀ u₁ : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 2)) :
    let mesh := twoContinuumSampleMesh
    let M := matrixToCLM (fvmMass mesh); let A := fvmStiffness mesh
    (∃! u₂, IsTwoLevelImExStep M (matrixToCLM (imexLowerImplicit A))
      (matrixToCLM (imexLowerExplicit A)) 1 1 F u₁ u₂) ∧
    (∃! u₂, IsThreeLevelImExStep M (matrixToCLM (imexDiagImplicit A))
      (matrixToCLM (imexDiagExplicit A)) 1 1 (1 / 2) F u₀ u₁ u₂) :=
  ⟨by simpa only [fvmMass_def] using existsUnique_twoLevelImExStep_matrix_L
        (M_blk := fvmMassBlock twoContinuumSampleMesh) (A := fvmStiffness twoContinuumSampleMesh)
        one_pos zero_le_one (fun a ↦ fvmMassBlock_posDef twoContinuumSampleMesh a)
        (fvmStiffness_posSemidef twoContinuumSampleMesh) F u₁,
   by simpa only [fvmMass_def] using existsUnique_threeLevelImExStep_matrix_D
        (M_blk := fvmMassBlock twoContinuumSampleMesh) (A := fvmStiffness twoContinuumSampleMesh)
        one_pos one_pos (by norm_num) (fun a ↦ fvmMassBlock_posDef twoContinuumSampleMesh a)
        (fvmStiffness_posSemidef twoContinuumSampleMesh) F u₀ u₁⟩

end Papers.arxiv_2404_16576
