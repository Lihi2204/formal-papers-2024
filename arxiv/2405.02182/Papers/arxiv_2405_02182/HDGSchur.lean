module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Ho, Uri Shumlak, "Hybridizable
   discontinuous Galerkin methods for solving the two-fluid plasma model", arXiv:2405.02182,
   https://arxiv.org/abs/2405.02182. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.BrokenPolynomial
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import PaperLib.NumericalAnalysis.SaddlePoint.HybridCondensation
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2405_02182.ModelDefs

import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Section 3 HDG Spaces, 3×3 Block Schur Complement, and Algorithm 1 Equivalence

Formalizes the hybridizable discontinuous Galerkin (HDG) finite element spaces, $3 \times 3$
block Newton Schur complement equivalence, element-block sparsity, and element-by-element
Algorithm 1 assembly equivalence from Section 3 of Ho and Shumlak (`arXiv:2405.02182`,
lines 373–563 and line 407 vs. line 121).
-/

namespace Papers.arxiv_2405_02182

open Matrix

public section

noncomputable section

/-! ### 1. HDG Broken & Skeleton Spaces, Jump Operator, and Damped Newton Step -/

section SpacesAndNewton

/-- Broken element-interior finite element space `W_h` on cells `cell : K → Set E` of degree
at most `k` (eqs. 375–378). -/
def hdgBrokenSpace {E K : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] (μ : MeasureTheory.Measure E) (k : ℕ) (cell : K → Set E) :
    Submodule ℝ (E → ℝ) :=
  FiniteElement.brokenPolySubmodule μ k cell

/-- Definitional unfolding of `hdgBrokenSpace`. -/
theorem hdgBrokenSpace_def {E K : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] (μ : MeasureTheory.Measure E) (k : ℕ) (cell : K → Set E) :
    hdgBrokenSpace μ k cell = FiniteElement.brokenPolySubmodule μ k cell := by rfl

/-- Membership characterization for `hdgBrokenSpace`. -/
@[simp]
theorem mem_hdgBrokenSpace_iff {E K : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] {μ : MeasureTheory.Measure E} {k : ℕ}
    {cell : K → Set E} {w : E → ℝ} : w ∈ hdgBrokenSpace μ k cell ↔
      ∀ κ : K, ∃ q ∈ Module.polyFunSubmodule E k, w =ᵐ[μ.restrict (cell κ)] q := by rfl

/-- Skeleton facet finite element space `M_h` of piecewise polynomials of degree at most `k` on
mesh faces `face : F → Set E` vanishing on the Dirichlet boundary `dirichletBdry`
(eqs. 379–382). -/
def hdgSkeletonSpace {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] (μF : MeasureTheory.Measure E) (k : ℕ) (face : F → Set E)
    (dirichletBdry : Set E) : Submodule ℝ (E → ℝ) where
  carrier := {m | m ∈ FiniteElement.brokenPolySubmodule μF k face ∧ ∀ x ∈ dirichletBdry, m x = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ ↦ rfl⟩
  add_mem' {m₁ m₂} hm₁ hm₂ :=
    ⟨Submodule.add_mem _ hm₁.1 hm₂.1, fun x hx ↦ by simp [hm₁.2 x hx, hm₂.2 x hx]⟩
  smul_mem' c {m} hm := ⟨Submodule.smul_mem _ c hm.1, fun x hx ↦ by simp [hm.2 x hx]⟩

/-- Definitional unfolding of `hdgSkeletonSpace`. -/
theorem hdgSkeletonSpace_def {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] (μF : MeasureTheory.Measure E) (k : ℕ) (face : F → Set E)
    (dirichletBdry : Set E) : (hdgSkeletonSpace μF k face dirichletBdry : Set (E → ℝ)) =
      {m | m ∈ FiniteElement.brokenPolySubmodule μF k face ∧ ∀ x ∈ dirichletBdry, m x = 0} := by
  rfl

/-- Membership characterization for `hdgSkeletonSpace`. -/
@[simp]
theorem mem_hdgSkeletonSpace_iff {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] {μF : MeasureTheory.Measure E} {k : ℕ}
    {face : F → Set E} {dirichletBdry : Set E} {m : E → ℝ} :
    m ∈ hdgSkeletonSpace μF k face dirichletBdry ↔
      (∀ e : F, ∃ q ∈ Module.polyFunSubmodule E k, m =ᵐ[μF.restrict (face e)] q) ∧
      ∀ x ∈ dirichletBdry, m x = 0 := by rfl

/-- Non-vacuity witness: nontrivial functions exist in `hdgBrokenSpace` and `hdgSkeletonSpace`. -/
theorem exists_nontrivial_hdgBroken_and_skeleton_witness :
    let cell : Fin 2 → Set ℝ := ![Set.Icc 0 1, Set.Icc 1 2]
    let face : Fin 3 → Set ℝ := ![{0}, {1}, {2}]
    let dirBdry : Set ℝ := {0, 2}
    (∃ w : ℝ → ℝ, w ∈ hdgBrokenSpace MeasureTheory.volume 0 cell ∧ w 0 ≠ w 2) ∧
    (∃ m : ℝ → ℝ, m ∈ hdgSkeletonSpace MeasureTheory.Measure.count 0 face dirBdry ∧ m 1 ≠ 0) := by
  intro cell face dirBdry
  refine ⟨⟨fun x ↦ if x ≤ 1 then 1 else 0, ?_, by norm_num⟩,
    ⟨fun x ↦ if x = 1 then 1 else 0, ?_, by norm_num⟩⟩
  · rw [mem_hdgBrokenSpace_iff]; intro κ; fin_cases κ
    · refine ⟨fun _ ↦ 1, FiniteElement.const_mem_polyFunSubmodule 0 1, ?_⟩
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with x hx; simp [hx.2]
    · refine ⟨fun _ ↦ 0, FiniteElement.const_mem_polyFunSubmodule 0 0, ?_⟩
      have hne : ∀ᵐ x ∂MeasureTheory.volume.restrict (cell 1), x ≠ 1 :=
        MeasureTheory.ae_iff.mpr (by simp [MeasureTheory.measure_singleton])
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc, hne] with x hx hx1
      simp [not_le.mpr (lt_of_le_of_ne hx.1 hx1.symm)]
  · rw [mem_hdgSkeletonSpace_iff]; refine ⟨fun e ↦ ?_, fun x hx ↦ ?_⟩
    · fin_cases e
      · refine ⟨fun _ ↦ 0, FiniteElement.const_mem_polyFunSubmodule 0 0, ?_⟩
        filter_upwards [MeasureTheory.ae_restrict_mem (MeasurableSet.singleton 0)] with x hx
        have hx0 : x = 0 := by simpa [face] using hx
        subst hx0; norm_num
      · refine ⟨fun _ ↦ 1, FiniteElement.const_mem_polyFunSubmodule 0 1, ?_⟩
        filter_upwards [MeasureTheory.ae_restrict_mem (MeasurableSet.singleton 1)] with x hx
        have hx1 : x = 1 := by simpa [face] using hx
        subst hx1; norm_num
      · refine ⟨fun _ ↦ 0, FiniteElement.const_mem_polyFunSubmodule 0 0, ?_⟩
        filter_upwards [MeasureTheory.ae_restrict_mem (MeasurableSet.singleton 2)] with x hx
        have hx2 : x = 2 := by simpa [face] using hx
        subst hx2; norm_num
    · rcases hx with rfl | rfl <;> norm_num

/-- Discontinuous Galerkin interface jump `⟦q⟧ = q⁻ - q⁺` (eqs. 431–433). -/
def dgJump {α : Type*} [Sub α] (qMinus qPlus : α) : α := qMinus - qPlus

/-- Definitional unfolding of `dgJump`. -/
theorem dgJump_def {α : Type*} [Sub α] (qMinus qPlus : α) :
    dgJump qMinus qPlus = qMinus - qPlus := by rfl

/-- Evaluation of `dgJump`. -/
@[simp]
theorem dgJump_apply {α : Type*} [Sub α] (qMinus qPlus : α) :
    dgJump qMinus qPlus = qMinus - qPlus := by rfl

/-- Zero jump for matching interior and exterior traces. -/
theorem dgJump_self {α : Type*} [AddGroup α] (q : α) : dgJump q q = 0 := sub_self q

/-- Antisymmetry of the DG jump across an interface. -/
theorem dgJump_antisymm {α : Type*} [AddGroup α] (qMinus qPlus : α) :
    dgJump qPlus qMinus = -dgJump qMinus qPlus := (neg_sub qMinus qPlus).symm

/-- Damped Newton-Raphson increment `Δx = α (x₁ - x₀)` (eqs. 440–442). -/
def newtonStep {R V : Type*} [SMul R V] [Sub V] (alpha : R) (x1 x0 : V) : V := alpha • (x1 - x0)

/-- Definitional unfolding of `newtonStep`. -/
theorem newtonStep_def {R V : Type*} [SMul R V] [Sub V] (alpha : R) (x1 x0 : V) :
    newtonStep alpha x1 x0 = alpha • (x1 - x0) := by rfl

/-- Evaluation of `newtonStep`. -/
@[simp]
theorem newtonStep_apply {R V : Type*} [SMul R V] [Sub V] (alpha : R) (x1 x0 : V) :
    newtonStep alpha x1 x0 = alpha • (x1 - x0) := by rfl

/-- Exact iterate recovery `x₀ + α⁻¹ • Δx = x₁` for any nonzero line-search step size `α ≠ 0`. -/
theorem add_inv_smul_newtonStep {R V : Type*} [DivisionRing R] [AddCommGroup V] [Module R V]
    {alpha : R} (ha : alpha ≠ 0) (x1 x0 : V) : x0 + alpha⁻¹ • newtonStep alpha x1 x0 = x1 := by
  rw [newtonStep_apply, smul_smul, inv_mul_cancel₀ ha, one_smul, add_sub_cancel]

/-- Fixing `α = 1` recovers the undamped Newton-Raphson increment `x₁ - x₀` (line 494). -/
theorem newtonStep_one {R V : Type*} [Monoid R] [MulAction R V] [Sub V] (x1 x0 : V) :
    newtonStep (1 : R) x1 x0 = x1 - x0 := by rw [newtonStep_apply, one_smul]

end SpacesAndNewton

/-! ### 2. 3×3 Block Newton Matrix and Schur Complement Equivalence -/

section BlockSchur

variable {n m l R : Type*}

/-- Full 3×3 block Newton-Raphson matrix `[[A, B, E], [C, D, F], [G, H, K]]` on
`(n ⊕ m) ⊕ l` (eqs. 447–451). -/
def hdgNewtonMatrix (A : Matrix n n R) (B : Matrix n m R) (E : Matrix n l R)
    (C : Matrix m n R) (D : Matrix m m R) (F : Matrix m l R)
    (G : Matrix l n R) (H : Matrix l m R) (K : Matrix l l R) :
    Matrix ((n ⊕ m) ⊕ l) ((n ⊕ m) ⊕ l) R := fromBlocks3 A B E C D F G H K

/-- Definitional unfolding of `hdgNewtonMatrix`. -/
theorem hdgNewtonMatrix_def (A : Matrix n n R) (B : Matrix n m R) (E : Matrix n l R)
    (C : Matrix m n R) (D : Matrix m m R) (F : Matrix m l R)
    (G : Matrix l n R) (H : Matrix l m R) (K : Matrix l l R) :
    hdgNewtonMatrix A B E C D F G H K = fromBlocks3 A B E C D F G H K := by rfl

/-- Block matrix-vector product for `hdgNewtonMatrix` with a 3-block vector `vec3 dq dlam du`. -/
theorem hdgNewtonMatrix_mulVec_vec3 [Fintype n] [Fintype m] [Fintype l]
    [NonUnitalNonAssocSemiring R] (A : Matrix n n R) (B : Matrix n m R) (E : Matrix n l R)
    (C : Matrix m n R) (D : Matrix m m R) (F : Matrix m l R)
    (G : Matrix l n R) (H : Matrix l m R) (K : Matrix l l R)
    (dq : n → R) (dlam : m → R) (du : l → R) :
    hdgNewtonMatrix A B E C D F G H K *ᵥ vec3 dq dlam du =
      vec3 (A *ᵥ dq + B *ᵥ dlam + E *ᵥ du)
        (C *ᵥ dq + D *ᵥ dlam + F *ᵥ du) (G *ᵥ dq + H *ᵥ dlam + K *ᵥ du) := by
  rw [hdgNewtonMatrix_def, fromBlocks3_mulVec_vec3]

/-- Condensed 2×2 block Schur complement matrix
`[[D - C A⁻¹ B, F - C A⁻¹ E], [H - G A⁻¹ B, K - G A⁻¹ E]]` on `m ⊕ l` (eqs. 471–474). -/
def hdgSchurMatrix [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (B : Matrix n m R) (E : Matrix n l R)
    (C : Matrix m n R) (D : Matrix m m R) (F : Matrix m l R)
    (G : Matrix l n R) (H : Matrix l m R) (K : Matrix l l R) : Matrix (m ⊕ l) (m ⊕ l) R :=
  Matrix.fromBlocks (D - C * A⁻¹ * B) (F - C * A⁻¹ * E) (H - G * A⁻¹ * B) (K - G * A⁻¹ * E)

/-- Definitional unfolding of `hdgSchurMatrix`. -/
theorem hdgSchurMatrix_def [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (B : Matrix n m R) (E : Matrix n l R)
    (C : Matrix m n R) (D : Matrix m m R) (F : Matrix m l R)
    (G : Matrix l n R) (H : Matrix l m R) (K : Matrix l l R) :
    hdgSchurMatrix A B E C D F G H K =
      Matrix.fromBlocks (D - C * A⁻¹ * B) (F - C * A⁻¹ * E)
        (H - G * A⁻¹ * B) (K - G * A⁻¹ * E) := by rfl

/-- Condensed Schur complement right-hand side `Sum.elim (-g + C A⁻¹ f) (-h + G A⁻¹ f)`
(eqs. 480–481). -/
def hdgSchurRhs [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (C : Matrix m n R) (G : Matrix l n R)
    (f : n → R) (g : m → R) (h : l → R) : m ⊕ l → R :=
  Sum.elim (-g + C *ᵥ (A⁻¹ *ᵥ f)) (-h + G *ᵥ (A⁻¹ *ᵥ f))

/-- Definitional unfolding of `hdgSchurRhs`. -/
theorem hdgSchurRhs_def [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (C : Matrix m n R) (G : Matrix l n R) (f : n → R) (g : m → R) (h : l → R) :
    hdgSchurRhs A C G f g h = Sum.elim (-g + C *ᵥ (A⁻¹ *ᵥ f)) (-h + G *ᵥ (A⁻¹ *ᵥ f)) := by rfl

/-- Skeleton component of `hdgSchurRhs`. -/
@[simp]
theorem hdgSchurRhs_inl [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (C : Matrix m n R) (G : Matrix l n R) (f : n → R) (g : m → R) (h : l → R)
    (j : m) : hdgSchurRhs A C G f g h (Sum.inl j) = (-g + C *ᵥ (A⁻¹ *ᵥ f)) j := by rfl

/-- Scalar coupling component of `hdgSchurRhs`. -/
@[simp]
theorem hdgSchurRhs_inr [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (C : Matrix m n R) (G : Matrix l n R) (f : n → R) (g : m → R) (h : l → R)
    (k : l) : hdgSchurRhs A C G f g h (Sum.inr k) = (-h + G *ᵥ (A⁻¹ *ᵥ f)) k := by rfl

/-- Element-interior Newton recovery `Δq = -A⁻¹ f - (A⁻¹ B) Δλ - (A⁻¹ E) Δu` (eq. 492). -/
def hdgInteriorRecovery [Fintype n] [Fintype m] [Fintype l] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (B : Matrix n m R) (E : Matrix n l R)
    (f : n → R) (dlam : m → R) (du : l → R) : n → R :=
  -(A⁻¹ *ᵥ f) - (A⁻¹ * B) *ᵥ dlam - (A⁻¹ * E) *ᵥ du

/-- Definitional unfolding of `hdgInteriorRecovery`. -/
theorem hdgInteriorRecovery_def [Fintype n] [Fintype m] [Fintype l] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (B : Matrix n m R) (E : Matrix n l R)
    (f : n → R) (dlam : m → R) (du : l → R) :
    hdgInteriorRecovery A B E f dlam du = -(A⁻¹ *ᵥ f) - (A⁻¹ * B) *ᵥ dlam - (A⁻¹ * E) *ᵥ du := by
  rfl

/-- Intermediate condensation operator `Γ = A⁻¹ B` (eq. 502). -/
def hdgGamma [Fintype n] [DecidableEq n] [CommRing R] (A : Matrix n n R) (B : Matrix n m R) :
    Matrix n m R := A⁻¹ * B

/-- Definitional unfolding of `hdgGamma`. -/
theorem hdgGamma_def [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (B : Matrix n m R) :
    hdgGamma A B = A⁻¹ * B := by rfl

/-- Intermediate condensation operator `Ω = A⁻¹ E` (eq. 503). -/
def hdgOmega [Fintype n] [DecidableEq n] [CommRing R] (A : Matrix n n R) (E : Matrix n l R) :
    Matrix n l R := A⁻¹ * E

/-- Definitional unfolding of `hdgOmega`. -/
theorem hdgOmega_def [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (E : Matrix n l R) :
    hdgOmega A E = A⁻¹ * E := by rfl

/-- Intermediate interior residual solve `ξ = A⁻¹ f` (eq. 504). -/
def hdgXi [Fintype n] [DecidableEq n] [CommRing R] (A : Matrix n n R) (f : n → R) : n → R :=
  A⁻¹ *ᵥ f

/-- Definitional unfolding of `hdgXi`. -/
theorem hdgXi_def [Fintype n] [DecidableEq n] [CommRing R] (A : Matrix n n R) (f : n → R) :
    hdgXi A f = A⁻¹ *ᵥ f := by rfl

/-- Recovery formula (eq. 510) written in terms of `hdgXi`, `hdgGamma`, and `hdgOmega`. -/
theorem hdgInteriorRecovery_eq_xi_gamma_omega [Fintype n] [Fintype m] [Fintype l]
    [DecidableEq n] [CommRing R] (A : Matrix n n R) (B : Matrix n m R) (E : Matrix n l R)
    (f : n → R) (dlam : m → R) (du : l → R) :
    hdgInteriorRecovery A B E f dlam du =
      -hdgXi A f - hdgGamma A B *ᵥ dlam - hdgOmega A E *ᵥ du := by rfl

private lemma mulVec_hdgInteriorRecovery {r : Type*} [Fintype n] [Fintype m] [Fintype l]
    [DecidableEq n] [CommRing R] (A : Matrix n n R) (B : Matrix n m R) (E : Matrix n l R)
    (X : Matrix r n R) (Y : Matrix r m R) (Z : Matrix r l R) (f : n → R)
    (dlam : m → R) (du : l → R) :
    X *ᵥ hdgInteriorRecovery A B E f dlam du + Y *ᵥ dlam + Z *ᵥ du =
      ((Y - X * A⁻¹ * B) *ᵥ dlam + (Z - X * A⁻¹ * E) *ᵥ du) - X *ᵥ (A⁻¹ *ᵥ f) := by
  rw [hdgInteriorRecovery_def]
  simp only [mulVec_sub, mulVec_neg, mulVec_mulVec, sub_mulVec, Matrix.mul_assoc]; abel

/-- **Exact 3×3 block Schur complement equivalence (eqs. 447–493)**: when `A` is invertible,
`(dq, dlam, du)` solves the full 3×3 HDG Newton system iff `(dlam, du)` solves the condensed
2×2 Schur system and `dq` equals `hdgInteriorRecovery A B E f dlam du`. -/
theorem hdgNewtonMatrix_mulVec_iff_schur
    [Fintype n] [Fintype m] [Fintype l] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) (B : Matrix n m R) (E : Matrix n l R)
    (C : Matrix m n R) (D : Matrix m m R) (F : Matrix m l R)
    (G : Matrix l n R) (H : Matrix l m R) (K : Matrix l l R)
    (f : n → R) (g : m → R) (h : l → R) (dq : n → R) (dlam : m → R) (du : l → R) :
    hdgNewtonMatrix A B E C D F G H K *ᵥ vec3 dq dlam du = vec3 (-f) (-g) (-h) ↔
      hdgSchurMatrix A B E C D F G H K *ᵥ Sum.elim dlam du = hdgSchurRhs A C G f g h ∧
        dq = hdgInteriorRecovery A B E f dlam du := by
  have hA_mul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA)
  have hA_inv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA)
  rw [hdgNewtonMatrix_mulVec_vec3, vec3_ext_iff, hdgSchurMatrix_def, Matrix.fromBlocks_mulVec,
    hdgSchurRhs_def]
  change A *ᵥ dq + B *ᵥ dlam + E *ᵥ du = -f ∧ C *ᵥ dq + D *ᵥ dlam + F *ᵥ du = -g ∧
      G *ᵥ dq + H *ᵥ dlam + K *ᵥ du = -h ↔
    Sum.elim ((D - C * A⁻¹ * B) *ᵥ dlam + (F - C * A⁻¹ * E) *ᵥ du)
        ((H - G * A⁻¹ * B) *ᵥ dlam + (K - G * A⁻¹ * E) *ᵥ du) =
      Sum.elim (-g + C *ᵥ (A⁻¹ *ᵥ f)) (-h + G *ᵥ (A⁻¹ *ᵥ f)) ∧
    dq = hdgInteriorRecovery A B E f dlam du
  have hsum_iff :
      Sum.elim ((D - C * A⁻¹ * B) *ᵥ dlam + (F - C * A⁻¹ * E) *ᵥ du)
          ((H - G * A⁻¹ * B) *ᵥ dlam + (K - G * A⁻¹ * E) *ᵥ du) =
        Sum.elim (-g + C *ᵥ (A⁻¹ *ᵥ f)) (-h + G *ᵥ (A⁻¹ *ᵥ f)) ↔
      ((D - C * A⁻¹ * B) *ᵥ dlam + (F - C * A⁻¹ * E) *ᵥ du = -g + C *ᵥ (A⁻¹ *ᵥ f)) ∧
      ((H - G * A⁻¹ * B) *ᵥ dlam + (K - G * A⁻¹ * E) *ᵥ du = -h + G *ᵥ (A⁻¹ *ᵥ f)) :=
    ⟨fun hEq ↦ ⟨funext fun j ↦ congrFun hEq (Sum.inl j), funext fun k ↦ congrFun hEq (Sum.inr k)⟩,
     fun ⟨h1, h2⟩ ↦ by ext (j | k) <;> simp [h1, h2]⟩
  have h1_iff :
      A *ᵥ dq + B *ᵥ dlam + E *ᵥ du = -f ↔ dq = hdgInteriorRecovery A B E f dlam du := by
    constructor
    · intro h1
      have hmul := congrArg (fun v ↦ A⁻¹ *ᵥ v) h1
      simp only [mulVec_add, mulVec_mulVec, hA_inv, one_mulVec, mulVec_neg] at hmul
      rw [hdgInteriorRecovery_def]
      calc dq = (dq + (A⁻¹ * B) *ᵥ dlam + (A⁻¹ * E) *ᵥ du) -
              (A⁻¹ * B) *ᵥ dlam - (A⁻¹ * E) *ᵥ du := by abel
        _ = -(A⁻¹ *ᵥ f) - (A⁻¹ * B) *ᵥ dlam - (A⁻¹ * E) *ᵥ du := by rw [hmul]
    · intro hdq; rw [hdq, hdgInteriorRecovery_def]
      simp only [mulVec_sub, mulVec_neg, mulVec_mulVec, hA_mul, one_mulVec, ← Matrix.mul_assoc,
        Matrix.one_mul]; abel
  rw [hsum_iff]; constructor
  · intro ⟨h1, h2, h3⟩; have hdq := h1_iff.mp h1; refine ⟨⟨?_, ?_⟩, hdq⟩
    · rw [hdq, mulVec_hdgInteriorRecovery, sub_eq_iff_eq_add] at h2; simpa [add_comm] using h2
    · rw [hdq, mulVec_hdgInteriorRecovery, sub_eq_iff_eq_add] at h3; simpa [add_comm] using h3
  · intro ⟨⟨h2, h3⟩, hdq⟩; refine ⟨h1_iff.mpr hdq, ?_, ?_⟩
    · rw [hdq, mulVec_hdgInteriorRecovery, sub_eq_iff_eq_add]; simpa [add_comm] using h2
    · rw [hdq, mulVec_hdgInteriorRecovery, sub_eq_iff_eq_add]; simpa [add_comm] using h3

/-- Reassociating `(n ⊕ m) ⊕ l ≃ n ⊕ (m ⊕ l)` turns `hdgNewtonMatrix` into the standard 2×2
block matrix `fromBlocks A (fromCols B E) (fromRows C G) (fromBlocks D F H K)`. -/
theorem hdgNewtonMatrix_reindex_sumAssoc
    (A : Matrix n n R) (B : Matrix n m R) (E : Matrix n l R)
    (C : Matrix m n R) (D : Matrix m m R) (F : Matrix m l R)
    (G : Matrix l n R) (H : Matrix l m R) (K : Matrix l l R) :
    Matrix.reindex (Equiv.sumAssoc n m l) (Equiv.sumAssoc n m l)
        (hdgNewtonMatrix A B E C D F G H K) =
      Matrix.fromBlocks A (Matrix.fromCols B E) (Matrix.fromRows C G)
        (Matrix.fromBlocks D F H K) := by
  rw [hdgNewtonMatrix_def]
  ext (i | (j | k)) (i' | (j' | k')) <;>
    simp [fromBlocks3_apply₁₁, fromBlocks3_apply₁₂, fromBlocks3_apply₁₃,
      fromBlocks3_apply₂₁, fromBlocks3_apply₂₂, fromBlocks3_apply₂₃,
      fromBlocks3_apply₃₁, fromBlocks3_apply₃₂, fromBlocks3_apply₃₃]

private lemma fromRows_mul_mul_fromCols [Fintype n] [CommRing R]
    (C : Matrix m n R) (G : Matrix l n R) (M : Matrix n n R)
    (B : Matrix n m R) (E : Matrix n l R) :
    Matrix.fromRows C G * M * Matrix.fromCols B E =
      Matrix.fromBlocks (C * M * B) (C * M * E) (G * M * B) (G * M * E) := by
  ext (j | k) (j' | k') <;>
    simp [Matrix.mul_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]

/-- **Determinant factorization for the 3×3 HDG Newton matrix**: when `A` is a unit,
`det(hdgNewtonMatrix) = det(A) * det(hdgSchurMatrix)`. -/
theorem det_hdgNewtonMatrix
    [Fintype n] [Fintype m] [Fintype l] [DecidableEq n] [DecidableEq m] [DecidableEq l]
    [CommRing R] {A : Matrix n n R} (hA : IsUnit A)
    (B : Matrix n m R) (E : Matrix n l R) (C : Matrix m n R) (D : Matrix m m R)
    (F : Matrix m l R) (G : Matrix l n R) (H : Matrix l m R) (K : Matrix l l R) :
    (hdgNewtonMatrix A B E C D F G H K).det = A.det * (hdgSchurMatrix A B E C D F G H K).det := by
  let : Invertible A := hA.invertible
  have hsub : Matrix.fromBlocks D F H K -
      Matrix.fromBlocks (C * A⁻¹ * B) (C * A⁻¹ * E) (G * A⁻¹ * B) (G * A⁻¹ * E) =
      hdgSchurMatrix A B E C D F G H K := by
    rw [hdgSchurMatrix_def]; ext (j | k) (j' | k') <;> simp
  rw [← Matrix.det_reindex_self (Equiv.sumAssoc n m l) (hdgNewtonMatrix A B E C D F G H K),
    hdgNewtonMatrix_reindex_sumAssoc,
    Matrix.det_fromBlocks₁₁ A (Matrix.fromCols B E) (Matrix.fromRows C G)
      (Matrix.fromBlocks D F H K),
    Matrix.invOf_eq_nonsing_inv, fromRows_mul_mul_fromCols, hsub]

/-- **Invertibility equivalence for the 3×3 HDG Newton matrix**: when `A` is a unit,
`hdgNewtonMatrix` is a unit if and only if `hdgSchurMatrix` is a unit. -/
theorem isUnit_hdgNewtonMatrix_iff
    [Fintype n] [Fintype m] [Fintype l] [DecidableEq n] [DecidableEq m] [DecidableEq l]
    [CommRing R] {A : Matrix n n R} (hA : IsUnit A)
    (B : Matrix n m R) (E : Matrix n l R) (C : Matrix m n R) (D : Matrix m m R)
    (F : Matrix m l R) (G : Matrix l n R) (H : Matrix l m R) (K : Matrix l l R) :
    IsUnit (hdgNewtonMatrix A B E C D F G H K) ↔ IsUnit (hdgSchurMatrix A B E C D F G H K) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
    det_hdgNewtonMatrix hA, IsUnit.mul_iff]
  simp [A.isUnit_iff_isUnit_det.mp hA]

end BlockSchur

/-! ### 3. Element-Block Condensation Sparsity -/

section Sparsity

variable {Elem Face : Type*} [DecidableEq Elem]
variable {Loc : Elem → Type*} {FaceDof : Face → Type*}
variable {R : Type*} [CommRing R]

/-- Inverse of a block-diagonal matrix over a commutative ring when every block is a unit. -/
theorem blockDiagonal'_inv_of_isUnit [Fintype Elem] [∀ e : Elem, Fintype (Loc e)]
    [∀ e : Elem, DecidableEq (Loc e)]
    {A_loc : ∀ e : Elem, Matrix (Loc e) (Loc e) R} (hA : ∀ e : Elem, IsUnit (A_loc e)) :
    (Matrix.blockDiagonal' A_loc)⁻¹ = Matrix.blockDiagonal' (fun e ↦ (A_loc e)⁻¹) := by
  apply Matrix.inv_eq_left_inv
  rw [← Matrix.blockDiagonal'_mul]
  have hid : (fun e : Elem ↦ (A_loc e)⁻¹ * A_loc e) = 1 := funext fun e ↦
    Matrix.nonsing_inv_mul (A_loc e) ((A_loc e).isUnit_iff_isUnit_det.mp (hA e))
  rw [hid, Matrix.blockDiagonal'_one]

/-- Block-diagonal element-interior invertibility: `blockDiagonal' A_loc` is a unit if every
element block `A_loc e` is a unit. -/
theorem isUnit_blockDiagonal' [Fintype Elem] [∀ e : Elem, Fintype (Loc e)]
    [∀ e : Elem, DecidableEq (Loc e)]
    {A_loc : ∀ e : Elem, Matrix (Loc e) (Loc e) R} (hA : ∀ e : Elem, IsUnit (A_loc e)) :
    IsUnit (Matrix.blockDiagonal' A_loc) := by
  refine ⟨⟨Matrix.blockDiagonal' A_loc, Matrix.blockDiagonal' (fun e ↦ (A_loc e)⁻¹), ?_, ?_⟩, rfl⟩
  · rw [← Matrix.blockDiagonal'_mul]
    have hid : (fun e : Elem ↦ A_loc e * (A_loc e)⁻¹) = 1 := funext fun e ↦
      Matrix.mul_nonsing_inv (A_loc e) ((A_loc e).isUnit_iff_isUnit_det.mp (hA e))
    rw [hid, Matrix.blockDiagonal'_one]
  · rw [← Matrix.blockDiagonal'_mul]
    have hid : (fun e : Elem ↦ (A_loc e)⁻¹ * A_loc e) = 1 := funext fun e ↦
      Matrix.nonsing_inv_mul (A_loc e) ((A_loc e).isUnit_iff_isUnit_det.mp (hA e))
    rw [hid, Matrix.blockDiagonal'_one]

/-- **Block sparsity of `Γ = A⁻¹ B` (lines 502, 506)**: when `A = blockDiagonal' A_loc` and `B`
only couples interior DOFs of element `e` to faces `f` satisfying `adj e f`, `(A⁻¹ B)` vanishes on
every `(e, f)` pair with `¬ adj e f`. -/
theorem hdgGamma_sparse [Fintype Elem] [∀ e : Elem, Fintype (Loc e)]
    [∀ e : Elem, DecidableEq (Loc e)]
    {A_loc : ∀ e : Elem, Matrix (Loc e) (Loc e) R} (hA : ∀ e : Elem, IsUnit (A_loc e))
    {B : Matrix (Σ e : Elem, Loc e) (Σ f : Face, FaceDof f) R} (adj : Elem → Face → Prop)
    (hB : ∀ e α f β, B ⟨e, α⟩ ⟨f, β⟩ ≠ 0 → adj e f)
    {e : Elem} {f : Face} (hnadj : ¬ adj e f) (α : Loc e) (β : FaceDof f) :
    hdgGamma (Matrix.blockDiagonal' A_loc) B ⟨e, α⟩ ⟨f, β⟩ = 0 := by
  rw [hdgGamma_def, blockDiagonal'_inv_of_isUnit hA, Matrix.mul_apply, Fintype.sum_sigma,
    Finset.sum_eq_single e]
  · refine Finset.sum_eq_zero fun α' _ ↦ ?_
    have hB0 : B ⟨e, α'⟩ ⟨f, β⟩ = 0 := by by_contra hne; exact hnadj (hB e α' f β hne)
    rw [hB0, mul_zero]
  · intro e' _ he'; exact Finset.sum_eq_zero fun α' _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne _ α α' he'.symm, zero_mul]
  · simp

/-- **Face-block sparsity of `C A⁻¹ B` (line 486)**: when `A` is element-block-diagonal and
`B`, `C` respect element-face incidence `adj`, `(C A⁻¹ B)` vanishes between any two faces
`f, f'` sharing no adjacent element. -/
theorem hdgSchurMatrix_faceBlock_sparse [Fintype Elem] [∀ e : Elem, Fintype (Loc e)]
    [∀ e : Elem, DecidableEq (Loc e)]
    {A_loc : ∀ e : Elem, Matrix (Loc e) (Loc e) R} (hA : ∀ e : Elem, IsUnit (A_loc e))
    {B : Matrix (Σ e : Elem, Loc e) (Σ f : Face, FaceDof f) R}
    {C : Matrix (Σ f : Face, FaceDof f) (Σ e : Elem, Loc e) R} (adj : Elem → Face → Prop)
    (hB : ∀ e α f β, B ⟨e, α⟩ ⟨f, β⟩ ≠ 0 → adj e f)
    (hC : ∀ f β e α, C ⟨f, β⟩ ⟨e, α⟩ ≠ 0 → adj e f)
    {f f' : Face} (hno : ¬ ∃ e : Elem, adj e f ∧ adj e f') (β : FaceDof f) (β' : FaceDof f') :
    (C * (Matrix.blockDiagonal' A_loc)⁻¹ * B) ⟨f, β⟩ ⟨f', β'⟩ = 0 := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_sigma]
  refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
  by_cases hf : adj e f
  · have hgam0 : ((Matrix.blockDiagonal' A_loc)⁻¹ * B) ⟨e, α⟩ ⟨f', β'⟩ = 0 := by
      simpa [hdgGamma_def] using hdgGamma_sparse hA adj hB (fun h ↦ hno ⟨e, hf, h⟩) α β'
    rw [hgam0, mul_zero]
  · have hC0 : C ⟨f, β⟩ ⟨e, α⟩ = 0 := by by_contra hne; exact hf (hC f β e α hne)
    rw [hC0, zero_mul]

/-- Full skeleton block `(D - C A⁻¹ B)` vanishes between faces `f, f'` sharing no element whenever
`D` also vanishes on non-element-sharing face pairs. -/
theorem hdgSchurMatrix_topLeft_sparse [Fintype Elem] [∀ e : Elem, Fintype (Loc e)]
    [∀ e : Elem, DecidableEq (Loc e)] {UIdx : Type*}
    {A_loc : ∀ e : Elem, Matrix (Loc e) (Loc e) R} (hA : ∀ e : Elem, IsUnit (A_loc e))
    {B : Matrix (Σ e : Elem, Loc e) (Σ f : Face, FaceDof f) R}
    {C : Matrix (Σ f : Face, FaceDof f) (Σ e : Elem, Loc e) R}
    {D : Matrix (Σ f : Face, FaceDof f) (Σ f : Face, FaceDof f) R}
    {F : Matrix (Σ f : Face, FaceDof f) UIdx R} {E : Matrix (Σ e : Elem, Loc e) UIdx R}
    {G : Matrix UIdx (Σ e : Elem, Loc e) R} {H : Matrix UIdx (Σ f : Face, FaceDof f) R}
    {K : Matrix UIdx UIdx R} (adj : Elem → Face → Prop)
    (hB : ∀ e α f β, B ⟨e, α⟩ ⟨f, β⟩ ≠ 0 → adj e f)
    (hC : ∀ f β e α, C ⟨f, β⟩ ⟨e, α⟩ ≠ 0 → adj e f)
    {f f' : Face} (hno : ¬ ∃ e : Elem, adj e f ∧ adj e f') (β : FaceDof f) (β' : FaceDof f')
    (hD : D ⟨f, β⟩ ⟨f', β'⟩ = 0) :
    hdgSchurMatrix (Matrix.blockDiagonal' A_loc) B E C D F G H K
        (Sum.inl ⟨f, β⟩) (Sum.inl ⟨f', β'⟩) = 0 := by
  rw [hdgSchurMatrix_def, Matrix.fromBlocks_apply₁₁, Matrix.sub_apply, hD,
    hdgSchurMatrix_faceBlock_sparse hA adj hB hC hno β β', sub_zero]

end Sparsity

/-! ### 4. Algorithm 1 Assembly Equivalence and Line 539 / Line 407 Errata -/

section Algorithm1

private lemma blockDiagonal'_mulVec_apply {Elem : Type*} [Fintype Elem] [DecidableEq Elem]
    {Loc : Elem → Type*} [∀ e : Elem, Fintype (Loc e)] {R : Type*} [Semiring R]
    (M : ∀ e : Elem, Matrix (Loc e) (Loc e) R) (v : (Σ e : Elem, Loc e) → R)
    (e : Elem) (α : Loc e) :
    (Matrix.blockDiagonal' M *ᵥ v) ⟨e, α⟩ = (M e *ᵥ fun α' ↦ v ⟨e, α'⟩) α := by
  simp only [mulVec, dotProduct, Fintype.sum_sigma]; rw [Finset.sum_eq_single e]
  · simp [Matrix.blockDiagonal'_apply_eq]
  · intro e' _ he'; exact Finset.sum_eq_zero fun α' _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne _ α α' he'.symm, zero_mul]
  · simp

private def embedFaceVec {Face : Type*} [DecidableEq Face] {FaceDof : Face → Type*}
    {R : Type*} [Zero R] (j : Face) (v : FaceDof j → R) : (Σ f : Face, FaceDof f) → R :=
  fun ⟨f, β⟩ ↦ if h : f = j then v (h ▸ β) else 0

private def embedFaceBlock {Face : Type*} [DecidableEq Face] {FaceDof : Face → Type*}
    {R : Type*} [Zero R] (j k : Face) (M : Matrix (FaceDof j) (FaceDof k) R) :
    Matrix (Σ f : Face, FaceDof f) (Σ f : Face, FaceDof f) R := Matrix.of fun ⟨f, β⟩ ⟨f', β'⟩ ↦
  if h : f = j then if h' : f' = k then M (h ▸ β) (h' ▸ β') else 0 else 0

private def embedFaceCols {Face UIdx : Type*} [DecidableEq Face] {FaceDof : Face → Type*}
    {R : Type*} [Zero R] (j : Face) (M : Matrix UIdx (FaceDof j) R) :
    Matrix UIdx (Σ f : Face, FaceDof f) R :=
  Matrix.of fun r ⟨f, β⟩ ↦ if h : f = j then M r (h ▸ β) else 0

private def embedFaceRows {Face UIdx : Type*} [DecidableEq Face] {FaceDof : Face → Type*}
    {R : Type*} [Zero R] (j : Face) (M : Matrix (FaceDof j) UIdx R) :
    Matrix (Σ f : Face, FaceDof f) UIdx R :=
  Matrix.of fun ⟨f, β⟩ r ↦ if h : f = j then M (h ▸ β) r else 0

private lemma sum_embedFaceVec {Face : Type*} [Fintype Face] [DecidableEq Face]
    {FaceDof : Face → Type*} {R : Type*} [AddCommMonoid R] (adjPred : Face → Prop)
    [DecidablePred adjPred] (v : ∀ j : Face, FaceDof j → R) (f : Face) (β : FaceDof f) :
    (∑ j ∈ Finset.univ.filter adjPred, embedFaceVec j (v j)) ⟨f, β⟩ =
      if adjPred f then v f β else 0 := by
  rw [Finset.sum_apply]; by_cases hf : adjPred f
  · simp only [hf, ↓reduceIte]; rw [Finset.sum_eq_single f]
    · simp [embedFaceVec]
    · intro j _ hj; simp [embedFaceVec, Ne.symm hj]
    · simp [hf]
  · simp only [hf, ↓reduceIte]; exact Finset.sum_eq_zero fun j hj ↦ by
      simp [embedFaceVec, show f ≠ j from fun heq ↦ hf (heq ▸ (Finset.mem_filter.mp hj).2)]

private lemma sum_embedFaceCols {Face UIdx : Type*} [Fintype Face] [DecidableEq Face]
    {FaceDof : Face → Type*} {R : Type*} [AddCommMonoid R] (adjPred : Face → Prop)
    [DecidablePred adjPred] (M : ∀ j : Face, Matrix UIdx (FaceDof j) R)
    (r : UIdx) (f : Face) (β : FaceDof f) :
    (∑ j ∈ Finset.univ.filter adjPred, embedFaceCols j (M j)) r ⟨f, β⟩ =
      if adjPred f then M f r β else 0 := by
  rw [Matrix.sum_apply]; by_cases hf : adjPred f
  · simp only [hf, ↓reduceIte]; rw [Finset.sum_eq_single f]
    · simp [embedFaceCols]
    · intro j _ hj; simp [embedFaceCols, Ne.symm hj]
    · simp [hf]
  · simp only [hf, ↓reduceIte]; exact Finset.sum_eq_zero fun j hj ↦ by
      simp [embedFaceCols, show f ≠ j from fun heq ↦ hf (heq ▸ (Finset.mem_filter.mp hj).2)]

private lemma sum_embedFaceRows {Face UIdx : Type*} [Fintype Face] [DecidableEq Face]
    {FaceDof : Face → Type*} {R : Type*} [AddCommMonoid R] (adjPred : Face → Prop)
    [DecidablePred adjPred] (M : ∀ j : Face, Matrix (FaceDof j) UIdx R)
    (f : Face) (β : FaceDof f) (r : UIdx) :
    (∑ j ∈ Finset.univ.filter adjPred, embedFaceRows j (M j)) ⟨f, β⟩ r =
      if adjPred f then M f β r else 0 := by
  rw [Matrix.sum_apply]; by_cases hf : adjPred f
  · simp only [hf, ↓reduceIte]; rw [Finset.sum_eq_single f]
    · simp [embedFaceRows]
    · intro j _ hj; simp [embedFaceRows, Ne.symm hj]
    · simp [hf]
  · simp only [hf, ↓reduceIte]; exact Finset.sum_eq_zero fun j hj ↦ by
      simp [embedFaceRows, show f ≠ j from fun heq ↦ hf (heq ▸ (Finset.mem_filter.mp hj).2)]

private lemma sum_embedFaceBlock {Face : Type*} [Fintype Face] [DecidableEq Face]
    {FaceDof : Face → Type*} {R : Type*} [AddCommMonoid R] (adjPred : Face → Prop)
    [DecidablePred adjPred] (M : ∀ j k : Face, Matrix (FaceDof j) (FaceDof k) R)
    (f f' : Face) (β : FaceDof f) (β' : FaceDof f') :
    (∑ j ∈ Finset.univ.filter adjPred, ∑ k ∈ Finset.univ.filter adjPred,
        embedFaceBlock j k (M j k)) ⟨f, β⟩ ⟨f', β'⟩ =
      if adjPred f ∧ adjPred f' then M f f' β β' else 0 := by
  simp only [Matrix.sum_apply]; by_cases hff' : adjPred f ∧ adjPred f'
  · simp only [hff']; rw [Finset.sum_eq_single f]
    · rw [Finset.sum_eq_single f']
      · simp [embedFaceBlock]
      · intro k _ hk; simp [embedFaceBlock, Ne.symm hk]
      · simp [hff'.2]
    · intro j _ hj; exact Finset.sum_eq_zero fun k _ ↦ by simp [embedFaceBlock, Ne.symm hj]
    · simp [hff'.1]
  · simp only [hff', ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun k hk ↦ ?_
    by_cases hf : f = j
    · subst hf; have hf' : f' ≠ k := fun heq ↦ hff' ⟨(Finset.mem_filter.mp hj).2,
        heq ▸ (Finset.mem_filter.mp hk).2⟩
      simp [embedFaceBlock, hf']
    · simp [embedFaceBlock, hf]

section AssemblyDefs

variable {Elem Face UIdx R : Type*} {Loc : Elem → Type*} {FaceDof : Face → Type*}

/-- Global interior block `A` assembled from element blocks `A_loc`. -/
def globalA [DecidableEq Elem] [Zero R] (A_loc : ∀ i : Elem, Matrix (Loc i) (Loc i) R) :
    Matrix (Σ i : Elem, Loc i) (Σ i : Elem, Loc i) R := Matrix.blockDiagonal' A_loc

/-- Definitional unfolding of `globalA`. -/
theorem globalA_def [DecidableEq Elem] [Zero R] (A_loc : ∀ i : Elem, Matrix (Loc i) (Loc i) R) :
    globalA A_loc = Matrix.blockDiagonal' A_loc := by rfl

/-- Global element-to-face block `B` assembled over element-face incidence `adj`. -/
def globalB [Zero R] (adj : Elem → Face → Prop) [∀ i, DecidablePred (adj i)]
    (B_loc : ∀ (i : Elem) (j : Face), Matrix (Loc i) (FaceDof j) R) :
    Matrix (Σ i : Elem, Loc i) (Σ j : Face, FaceDof j) R :=
  Matrix.of fun ⟨i, α⟩ ⟨j, β⟩ ↦ if adj i j then B_loc i j α β else 0

/-- Definitional unfolding of `globalB`. -/
theorem globalB_def [Zero R] (adj : Elem → Face → Prop) [∀ i, DecidablePred (adj i)]
    (B_loc : ∀ (i : Elem) (j : Face), Matrix (Loc i) (FaceDof j) R) :
    globalB adj B_loc =
      Matrix.of fun ⟨i, α⟩ ⟨j, β⟩ ↦ if adj i j then B_loc i j α β else 0 := by rfl

/-- Global face-to-element block `C` assembled over element-face incidence `adj`. -/
def globalC [Zero R] (adj : Elem → Face → Prop) [∀ i, DecidablePred (adj i)]
    (C_loc : ∀ (i : Elem) (j : Face), Matrix (FaceDof j) (Loc i) R) :
    Matrix (Σ j : Face, FaceDof j) (Σ i : Elem, Loc i) R :=
  Matrix.of fun ⟨j, β⟩ ⟨i, α⟩ ↦ if adj i j then C_loc i j β α else 0

/-- Definitional unfolding of `globalC`. -/
theorem globalC_def [Zero R] (adj : Elem → Face → Prop) [∀ i, DecidablePred (adj i)]
    (C_loc : ∀ (i : Elem) (j : Face), Matrix (FaceDof j) (Loc i) R) :
    globalC adj C_loc =
      Matrix.of fun ⟨j, β⟩ ⟨i, α⟩ ↦ if adj i j then C_loc i j β α else 0 := by rfl

/-- Global element-to-scalar block `E` assembled from element blocks `E_loc`. -/
def globalE (E_loc : ∀ i : Elem, Matrix (Loc i) UIdx R) : Matrix (Σ i : Elem, Loc i) UIdx R :=
  Matrix.of fun ⟨i, α⟩ r ↦ E_loc i α r

/-- Definitional unfolding of `globalE`. -/
theorem globalE_def (E_loc : ∀ i : Elem, Matrix (Loc i) UIdx R) :
    globalE E_loc = Matrix.of fun ⟨i, α⟩ r ↦ E_loc i α r := by rfl

/-- Global scalar-to-element block `G` assembled from element blocks `G_loc`. -/
def globalG (G_loc : ∀ i : Elem, Matrix UIdx (Loc i) R) : Matrix UIdx (Σ i : Elem, Loc i) R :=
  Matrix.of fun r ⟨i, α⟩ ↦ G_loc i r α

/-- Definitional unfolding of `globalG`. -/
theorem globalG_def (G_loc : ∀ i : Elem, Matrix UIdx (Loc i) R) :
    globalG G_loc = Matrix.of fun r ⟨i, α⟩ ↦ G_loc i r α := by rfl

/-- Algorithm 1 local condensation operator `Γ_{ij} = A_i⁻¹ B_{ij}` (line 525). -/
def alg1Gamma [∀ i, Fintype (Loc i)] [∀ i, DecidableEq (Loc i)] [CommRing R]
    (A_loc : ∀ i : Elem, Matrix (Loc i) (Loc i) R)
    (B_loc : ∀ (i : Elem) (j : Face), Matrix (Loc i) (FaceDof j) R)
    (i : Elem) (j : Face) : Matrix (Loc i) (FaceDof j) R := (A_loc i)⁻¹ * B_loc i j

/-- Definitional unfolding of `alg1Gamma`. -/
theorem alg1Gamma_def [∀ i, Fintype (Loc i)] [∀ i, DecidableEq (Loc i)] [CommRing R]
    (A_loc : ∀ i : Elem, Matrix (Loc i) (Loc i) R)
    (B_loc : ∀ (i : Elem) (j : Face), Matrix (Loc i) (FaceDof j) R) (i : Elem) (j : Face) :
    alg1Gamma A_loc B_loc i j = (A_loc i)⁻¹ * B_loc i j := by rfl

/-- Algorithm 1 local coupling operator `Ω_i = A_i⁻¹ E_i` (line 532). -/
def alg1Omega [∀ i, Fintype (Loc i)] [∀ i, DecidableEq (Loc i)] [CommRing R]
    (A_loc : ∀ i : Elem, Matrix (Loc i) (Loc i) R)
    (E_loc : ∀ i : Elem, Matrix (Loc i) UIdx R) (i : Elem) : Matrix (Loc i) UIdx R :=
  (A_loc i)⁻¹ * E_loc i

/-- Definitional unfolding of `alg1Omega`. -/
theorem alg1Omega_def [∀ i, Fintype (Loc i)] [∀ i, DecidableEq (Loc i)] [CommRing R]
    (A_loc : ∀ i : Elem, Matrix (Loc i) (Loc i) R)
    (E_loc : ∀ i : Elem, Matrix (Loc i) UIdx R) (i : Elem) :
    alg1Omega A_loc E_loc i = (A_loc i)⁻¹ * E_loc i := by rfl

/-- Algorithm 1 local interior residual solve `ξ_i = -A_i⁻¹ f_i` (line 531). -/
def alg1Xi [∀ i, Fintype (Loc i)] [∀ i, DecidableEq (Loc i)] [CommRing R]
    (A_loc : ∀ i : Elem, Matrix (Loc i) (Loc i) R) (f_loc : ∀ i : Elem, Loc i → R)
    (i : Elem) : Loc i → R := -((A_loc i)⁻¹ *ᵥ f_loc i)

/-- Definitional unfolding of `alg1Xi`. -/
theorem alg1Xi_def [∀ i, Fintype (Loc i)] [∀ i, DecidableEq (Loc i)] [CommRing R]
    (A_loc : ∀ i : Elem, Matrix (Loc i) (Loc i) R) (f_loc : ∀ i : Elem, Loc i → R) (i : Elem) :
    alg1Xi A_loc f_loc i = -((A_loc i)⁻¹ *ᵥ f_loc i) := by rfl

/-- Literal Algorithm 1 Schur matrix `S` (lines 519–540, omitting `- C_j Ω_i` in `(λ, u)`). -/
def alg1MatrixLiteral [Fintype Elem] [Fintype Face] [DecidableEq Face]
    [∀ i, Fintype (Loc i)] [∀ i, DecidableEq (Loc i)] [CommRing R]
    (adj : Elem → Face → Prop) [∀ i, DecidablePred (adj i)]
    (A_loc : ∀ i : Elem, Matrix (Loc i) (Loc i) R)
    (B_loc : ∀ (i : Elem) (j : Face), Matrix (Loc i) (FaceDof j) R)
    (E_loc : ∀ i : Elem, Matrix (Loc i) UIdx R)
    (C_loc : ∀ (i : Elem) (j : Face), Matrix (FaceDof j) (Loc i) R)
    (D_elem : Elem → Matrix (Σ j : Face, FaceDof j) (Σ j : Face, FaceDof j) R)
    (F_elem : Elem → Matrix (Σ j : Face, FaceDof j) UIdx R)
    (G_loc : ∀ i : Elem, Matrix UIdx (Loc i) R)
    (H_elem : Elem → Matrix UIdx (Σ j : Face, FaceDof j) R) (K : Matrix UIdx UIdx R) :
    Matrix ((Σ j : Face, FaceDof j) ⊕ UIdx) ((Σ j : Face, FaceDof j) ⊕ UIdx) R :=
  Matrix.fromBlocks
    ((∑ i : Elem, D_elem i) - ∑ i : Elem, ∑ j ∈ Finset.univ.filter (adj i),
      ∑ k ∈ Finset.univ.filter (adj i),
        embedFaceBlock j k (C_loc i j * alg1Gamma A_loc B_loc i k))
    (∑ i : Elem, F_elem i)
    ((∑ i : Elem, H_elem i) - ∑ i : Elem, ∑ j ∈ Finset.univ.filter (adj i),
      embedFaceCols j (G_loc i * alg1Gamma A_loc B_loc i j))
    (K - ∑ i : Elem, G_loc i * alg1Omega A_loc E_loc i)

/-- Repaired Algorithm 1 Schur matrix `S` adding `Subtract C_j Ω_i` to the `(λ, u)` block. -/
def alg1Matrix [Fintype Elem] [Fintype Face] [DecidableEq Face]
    [∀ i, Fintype (Loc i)] [∀ i, DecidableEq (Loc i)] [CommRing R]
    (adj : Elem → Face → Prop) [∀ i, DecidablePred (adj i)]
    (A_loc : ∀ i : Elem, Matrix (Loc i) (Loc i) R)
    (B_loc : ∀ (i : Elem) (j : Face), Matrix (Loc i) (FaceDof j) R)
    (E_loc : ∀ i : Elem, Matrix (Loc i) UIdx R)
    (C_loc : ∀ (i : Elem) (j : Face), Matrix (FaceDof j) (Loc i) R)
    (D_elem : Elem → Matrix (Σ j : Face, FaceDof j) (Σ j : Face, FaceDof j) R)
    (F_elem : Elem → Matrix (Σ j : Face, FaceDof j) UIdx R)
    (G_loc : ∀ i : Elem, Matrix UIdx (Loc i) R)
    (H_elem : Elem → Matrix UIdx (Σ j : Face, FaceDof j) R) (K : Matrix UIdx UIdx R) :
    Matrix ((Σ j : Face, FaceDof j) ⊕ UIdx) ((Σ j : Face, FaceDof j) ⊕ UIdx) R :=
  Matrix.fromBlocks
    ((∑ i : Elem, D_elem i) - ∑ i : Elem, ∑ j ∈ Finset.univ.filter (adj i),
      ∑ k ∈ Finset.univ.filter (adj i),
        embedFaceBlock j k (C_loc i j * alg1Gamma A_loc B_loc i k))
    ((∑ i : Elem, F_elem i) - ∑ i : Elem, ∑ j ∈ Finset.univ.filter (adj i),
      embedFaceRows j (C_loc i j * alg1Omega A_loc E_loc i))
    ((∑ i : Elem, H_elem i) - ∑ i : Elem, ∑ j ∈ Finset.univ.filter (adj i),
      embedFaceCols j (G_loc i * alg1Gamma A_loc B_loc i j))
    (K - ∑ i : Elem, G_loc i * alg1Omega A_loc E_loc i)

/-- Literal Algorithm 1 right-hand side `b` from lines 519–540 (omitting `- C_j *ᵥ ξ_i`). -/
def alg1RhsLiteral [Fintype Elem] [∀ i, Fintype (Loc i)] [∀ i, DecidableEq (Loc i)] [CommRing R]
    (A_loc : ∀ i : Elem, Matrix (Loc i) (Loc i) R) (G_loc : ∀ i : Elem, Matrix UIdx (Loc i) R)
    (f_loc : ∀ i : Elem, Loc i → R) (g_elem : Elem → (Σ j : Face, FaceDof j) → R)
    (hVec : UIdx → R) : (Σ j : Face, FaceDof j) ⊕ UIdx → R :=
  Sum.elim (-(∑ i : Elem, g_elem i)) (-hVec - ∑ i : Elem, G_loc i *ᵥ alg1Xi A_loc f_loc i)

/-- Definitional unfolding of `alg1RhsLiteral`. -/
theorem alg1RhsLiteral_def [Fintype Elem] [∀ i, Fintype (Loc i)] [∀ i, DecidableEq (Loc i)]
    [CommRing R] (A_loc : ∀ i : Elem, Matrix (Loc i) (Loc i) R)
    (G_loc : ∀ i : Elem, Matrix UIdx (Loc i) R) (f_loc : ∀ i : Elem, Loc i → R)
    (g_elem : Elem → (Σ j : Face, FaceDof j) → R) (hVec : UIdx → R) :
    alg1RhsLiteral A_loc G_loc f_loc g_elem hVec =
      Sum.elim (-(∑ i : Elem, g_elem i))
        (-hVec - ∑ i : Elem, G_loc i *ᵥ alg1Xi A_loc f_loc i) := by rfl

/-- Repaired Algorithm 1 right-hand side `b`, adding `Subtract C_j *ᵥ ξ_i` into skeleton rows. -/
def alg1RhsRepaired [Fintype Elem] [Fintype Face] [DecidableEq Face]
    [∀ i, Fintype (Loc i)] [∀ i, DecidableEq (Loc i)] [CommRing R]
    (adj : Elem → Face → Prop) [∀ i, DecidablePred (adj i)]
    (A_loc : ∀ i : Elem, Matrix (Loc i) (Loc i) R)
    (C_loc : ∀ (i : Elem) (j : Face), Matrix (FaceDof j) (Loc i) R)
    (G_loc : ∀ i : Elem, Matrix UIdx (Loc i) R) (f_loc : ∀ i : Elem, Loc i → R)
    (g_elem : Elem → (Σ j : Face, FaceDof j) → R) (hVec : UIdx → R) :
    (Σ j : Face, FaceDof j) ⊕ UIdx → R :=
  Sum.elim
    (-(∑ i : Elem, g_elem i) - ∑ i : Elem, ∑ j ∈ Finset.univ.filter (adj i),
      embedFaceVec j (C_loc i j *ᵥ alg1Xi A_loc f_loc i))
    (-hVec - ∑ i : Elem, G_loc i *ᵥ alg1Xi A_loc f_loc i)

/-- Algorithm 1 element-by-element interior recovery
`Δq_i = ξ_i - Ω_i Δu - ∑_{j : adj i j} Γ_{ij} Δλ_j` (lines 551–556). -/
def alg1Recovery [Fintype Face] [Fintype UIdx] [∀ i, Fintype (Loc i)] [∀ i, DecidableEq (Loc i)]
    [∀ j, Fintype (FaceDof j)] [CommRing R]
    (adj : Elem → Face → Prop) [∀ i, DecidablePred (adj i)]
    (A_loc : ∀ i : Elem, Matrix (Loc i) (Loc i) R)
    (B_loc : ∀ (i : Elem) (j : Face), Matrix (Loc i) (FaceDof j) R)
    (E_loc : ∀ i : Elem, Matrix (Loc i) UIdx R) (f_loc : ∀ i : Elem, Loc i → R)
    (dlam : (Σ j : Face, FaceDof j) → R) (du : UIdx → R) (i : Elem) : Loc i → R :=
  alg1Xi A_loc f_loc i - alg1Omega A_loc E_loc i *ᵥ du -
    ∑ j ∈ Finset.univ.filter (adj i), alg1Gamma A_loc B_loc i j *ᵥ (fun β ↦ dlam ⟨j, β⟩)

/-- Definitional unfolding of `alg1Recovery`. -/
theorem alg1Recovery_def [Fintype Face] [Fintype UIdx] [∀ i, Fintype (Loc i)]
    [∀ i, DecidableEq (Loc i)] [∀ j, Fintype (FaceDof j)] [CommRing R]
    (adj : Elem → Face → Prop) [∀ i, DecidablePred (adj i)]
    (A_loc : ∀ i : Elem, Matrix (Loc i) (Loc i) R)
    (B_loc : ∀ (i : Elem) (j : Face), Matrix (Loc i) (FaceDof j) R)
    (E_loc : ∀ i : Elem, Matrix (Loc i) UIdx R) (f_loc : ∀ i : Elem, Loc i → R)
    (dlam : (Σ j : Face, FaceDof j) → R) (du : UIdx → R) (i : Elem) :
    alg1Recovery adj A_loc B_loc E_loc f_loc dlam du i =
      alg1Xi A_loc f_loc i - alg1Omega A_loc E_loc i *ᵥ du -
        ∑ j ∈ Finset.univ.filter (adj i),
          alg1Gamma A_loc B_loc i j *ᵥ (fun β ↦ dlam ⟨j, β⟩) := by rfl

private lemma globalA_inv_mulVec [Fintype Elem] [DecidableEq Elem] [∀ i, Fintype (Loc i)]
    [∀ i, DecidableEq (Loc i)] [CommRing R] {A_loc : ∀ i : Elem, Matrix (Loc i) (Loc i) R}
    (hA : ∀ i : Elem, IsUnit (A_loc i)) (v : (Σ i : Elem, Loc i) → R) (i : Elem) (α : Loc i) :
    ((globalA A_loc)⁻¹ *ᵥ v) ⟨i, α⟩ = ((A_loc i)⁻¹ *ᵥ fun α' ↦ v ⟨i, α'⟩) α := by
  rw [globalA_def, blockDiagonal'_inv_of_isUnit hA, blockDiagonal'_mulVec_apply]

/-- **Algorithm 1 matrix assembly equivalence**: `alg1Matrix` equals `hdgSchurMatrix`. -/
theorem alg1Matrix_eq_hdgSchurMatrix [Fintype Elem] [DecidableEq Elem] [Fintype Face]
    [DecidableEq Face] [∀ i, Fintype (Loc i)] [∀ i, DecidableEq (Loc i)] [CommRing R]
    (adj : Elem → Face → Prop) [∀ i, DecidablePred (adj i)]
    {A_loc : ∀ i : Elem, Matrix (Loc i) (Loc i) R} (hA : ∀ i : Elem, IsUnit (A_loc i))
    (B_loc : ∀ (i : Elem) (j : Face), Matrix (Loc i) (FaceDof j) R)
    (E_loc : ∀ i : Elem, Matrix (Loc i) UIdx R)
    (C_loc : ∀ (i : Elem) (j : Face), Matrix (FaceDof j) (Loc i) R)
    (D_elem : Elem → Matrix (Σ j : Face, FaceDof j) (Σ j : Face, FaceDof j) R)
    (F_elem : Elem → Matrix (Σ j : Face, FaceDof j) UIdx R)
    (G_loc : ∀ i : Elem, Matrix UIdx (Loc i) R)
    (H_elem : Elem → Matrix UIdx (Σ j : Face, FaceDof j) R) (K : Matrix UIdx UIdx R) :
    alg1Matrix adj A_loc B_loc E_loc C_loc D_elem F_elem G_loc H_elem K =
      hdgSchurMatrix (globalA A_loc) (globalB adj B_loc) (globalE E_loc)
        (globalC adj C_loc) (∑ i : Elem, D_elem i) (∑ i : Elem, F_elem i)
        (globalG G_loc) (∑ i : Elem, H_elem i) K := by
  have hAinv : (globalA A_loc)⁻¹ = Matrix.blockDiagonal' (fun i ↦ (A_loc i)⁻¹) := by
    rw [globalA_def, blockDiagonal'_inv_of_isUnit hA]
  have hAB : ((globalA A_loc)⁻¹ * globalB adj B_loc) = Matrix.of fun ⟨i, α⟩ ⟨k, β'⟩ ↦
      if adj i k then (alg1Gamma A_loc B_loc i k) α β' else 0 := by
    ext ⟨i, α⟩ ⟨k, β'⟩; rw [hAinv, Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
    · simp only [Matrix.of_apply, globalB_def, Matrix.blockDiagonal'_apply_eq]
      by_cases hik : adj i k <;> simp [hik, alg1Gamma_def, Matrix.mul_apply]
    · intro i' _ hi'; exact Finset.sum_eq_zero fun α' _ ↦ by
        rw [Matrix.blockDiagonal'_apply_ne _ α α' hi'.symm, zero_mul]
    · simp
  have hAE : ((globalA A_loc)⁻¹ * globalE E_loc) =
      Matrix.of fun ⟨i, α⟩ r ↦ (alg1Omega A_loc E_loc i) α r := by
    ext ⟨i, α⟩ r; rw [hAinv, Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
    · simp [globalE_def, alg1Omega_def, Matrix.mul_apply, Matrix.blockDiagonal'_apply_eq]
    · intro i' _ hi'; exact Finset.sum_eq_zero fun α' _ ↦ by
        rw [Matrix.blockDiagonal'_apply_ne _ α α' hi'.symm, zero_mul]
    · simp
  rw [alg1Matrix, hdgSchurMatrix_def]; congr 1
  · congr 1; ext ⟨f, β⟩ ⟨f', β'⟩; rw [Matrix.sum_apply]
    simp_rw [sum_embedFaceBlock (adj _) (fun j k ↦ C_loc _ j * alg1Gamma A_loc B_loc _ k)
      f f' β β']
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_sigma, hAB]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hff' : adj i f ∧ adj i f'
    · simp [hff', globalC_def, Matrix.mul_apply]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hff']
      refine (Finset.sum_eq_zero fun α _ ↦ ?_).symm
      rcases not_and_or.mp hff' with h1 | h2
      · simp [globalC_def, h1]
      · simp [globalC_def, h2]
  · congr 1; ext ⟨f, β⟩ r; rw [Matrix.sum_apply]
    simp_rw [sum_embedFaceRows (adj _) (fun j ↦ C_loc _ j * alg1Omega A_loc E_loc _) f β r]
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_sigma, hAE]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hf : adj i f <;> simp [hf, globalC_def, Matrix.mul_apply]
  · congr 1; ext r ⟨f, β⟩; rw [Matrix.sum_apply]
    simp_rw [sum_embedFaceCols (adj _) (fun j ↦ G_loc _ * alg1Gamma A_loc B_loc _ j) r f β]
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_sigma, hAB]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hf : adj i f <;> simp [hf, globalG_def, Matrix.mul_apply]
  · congr 1; ext r r'
    rw [Matrix.sum_apply, Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_sigma, hAE]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [globalG_def, Matrix.mul_apply]

/-- When `E_loc = 0` (boundary-coupled multiphysics), literal Algorithm 1 matrix assembly
(lines 519–540) equals `alg1Matrix` and `hdgSchurMatrix`. -/
theorem alg1MatrixLiteral_eq_hdgSchurMatrix_of_E_zero [Fintype Elem] [DecidableEq Elem]
    [Fintype Face] [DecidableEq Face] [∀ i, Fintype (Loc i)] [∀ i, DecidableEq (Loc i)]
    [CommRing R] (adj : Elem → Face → Prop) [∀ i, DecidablePred (adj i)]
    {A_loc : ∀ i : Elem, Matrix (Loc i) (Loc i) R} (hA : ∀ i : Elem, IsUnit (A_loc i))
    (B_loc : ∀ (i : Elem) (j : Face), Matrix (Loc i) (FaceDof j) R)
    (C_loc : ∀ (i : Elem) (j : Face), Matrix (FaceDof j) (Loc i) R)
    (D_elem : Elem → Matrix (Σ j : Face, FaceDof j) (Σ j : Face, FaceDof j) R)
    (F_elem : Elem → Matrix (Σ j : Face, FaceDof j) UIdx R)
    (G_loc : ∀ i : Elem, Matrix UIdx (Loc i) R)
    (H_elem : Elem → Matrix UIdx (Σ j : Face, FaceDof j) R) (K : Matrix UIdx UIdx R) :
    alg1MatrixLiteral adj A_loc B_loc (fun _ ↦ 0) C_loc D_elem F_elem G_loc H_elem K =
      hdgSchurMatrix (globalA A_loc) (globalB adj B_loc) (globalE (fun _ ↦ 0))
        (globalC adj C_loc) (∑ i : Elem, D_elem i) (∑ i : Elem, F_elem i)
        (globalG G_loc) (∑ i : Elem, H_elem i) K := by
  have hzero : alg1MatrixLiteral adj A_loc B_loc (fun _ ↦ 0) C_loc D_elem F_elem G_loc H_elem K =
      alg1Matrix adj A_loc B_loc (fun _ ↦ 0) C_loc D_elem F_elem G_loc H_elem K := by
    have h0 : ∀ i : Elem, (∑ j ∈ Finset.univ.filter (adj i),
        embedFaceRows j (C_loc i j * alg1Omega (UIdx := UIdx) A_loc (fun _ ↦ 0) i)) = 0 :=
      fun i ↦ Finset.sum_eq_zero fun j _ ↦ by ext ⟨f, β⟩ r; simp [alg1Omega_def, embedFaceRows]
    have h1 : ∀ i : Elem, G_loc i * alg1Omega (UIdx := UIdx) A_loc (fun _ ↦ 0) i = 0 :=
      fun i ↦ by simp [alg1Omega_def]
    rw [alg1MatrixLiteral, alg1Matrix]; simp [h0, h1]
  rw [hzero]
  exact alg1Matrix_eq_hdgSchurMatrix adj hA B_loc (fun _ ↦ 0) C_loc D_elem F_elem G_loc H_elem K

/-- **Algorithm 1 interior recovery equivalence (lines 551–556)**: element-by-element recovery
`ξ_i - Ω_i Δu - ∑_{j : adj i j} Γ_{ij} Δλ_j` equals `hdgInteriorRecovery` on every element. -/
theorem alg1Recovery_eq_hdgInteriorRecovery [Fintype Elem] [DecidableEq Elem] [Fintype Face]
    [Fintype UIdx] [∀ i, Fintype (Loc i)] [∀ i, DecidableEq (Loc i)]
    [∀ j, Fintype (FaceDof j)] [CommRing R] (adj : Elem → Face → Prop)
    [∀ i, DecidablePred (adj i)] {A_loc : ∀ i : Elem, Matrix (Loc i) (Loc i) R}
    (hA : ∀ i : Elem, IsUnit (A_loc i))
    (B_loc : ∀ (i : Elem) (j : Face), Matrix (Loc i) (FaceDof j) R)
    (E_loc : ∀ i : Elem, Matrix (Loc i) UIdx R) (f_loc : ∀ i : Elem, Loc i → R)
    (dlam : (Σ j : Face, FaceDof j) → R) (du : UIdx → R) (i : Elem) (α : Loc i) :
    alg1Recovery adj A_loc B_loc E_loc f_loc dlam du i α =
      hdgInteriorRecovery (globalA A_loc) (globalB adj B_loc) (globalE E_loc)
        (fun ⟨i', α'⟩ ↦ f_loc i' α') dlam du ⟨i, α⟩ := by
  have hf_eq : ((globalA A_loc)⁻¹ *ᵥ (fun ⟨i', α'⟩ ↦ f_loc i' α')) ⟨i, α⟩ =
      ((A_loc i)⁻¹ *ᵥ f_loc i) α := globalA_inv_mulVec hA _ i α
  have hE_eq : (((globalA A_loc)⁻¹ * globalE E_loc) *ᵥ du) ⟨i, α⟩ =
      (alg1Omega A_loc E_loc i *ᵥ du) α := by
    have hE_loc : (fun α' : Loc i ↦ (globalE E_loc *ᵥ du) ⟨i, α'⟩) = E_loc i *ᵥ du := by
      ext α'; simp [mulVec, dotProduct, globalE_def]
    rw [← Matrix.mulVec_mulVec, globalA_inv_mulVec hA, hE_loc, alg1Omega_def,
      Matrix.mulVec_mulVec]
  have hB_eq : (((globalA A_loc)⁻¹ * globalB adj B_loc) *ᵥ dlam) ⟨i, α⟩ =
      (∑ j ∈ Finset.univ.filter (adj i),
        alg1Gamma A_loc B_loc i j *ᵥ (fun β ↦ dlam ⟨j, β⟩)) α := by
    have hB_loc : (fun α' : Loc i ↦ (globalB adj B_loc *ᵥ dlam) ⟨i, α'⟩) =
        ∑ j ∈ Finset.univ.filter (adj i), B_loc i j *ᵥ (fun β ↦ dlam ⟨j, β⟩) := by
      ext α'; simp only [mulVec, dotProduct, globalB_def, Matrix.of_apply, Fintype.sum_sigma,
        Finset.sum_apply, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> simp
    rw [← Matrix.mulVec_mulVec, globalA_inv_mulVec hA, hB_loc, Matrix.mulVec_sum]
    simp only [Finset.sum_apply, alg1Gamma_def, Matrix.mulVec_mulVec]
  rw [alg1Recovery_def, Pi.sub_apply, Pi.sub_apply, alg1Xi_def, Pi.neg_apply,
    hdgInteriorRecovery_def, Pi.sub_apply, Pi.sub_apply, Pi.neg_apply, hf_eq, hE_eq, hB_eq,
    sub_right_comm]

/-- **Repaired Algorithm 1 RHS equivalence**: adding `Subtract C_j *ᵥ ξ_i` to skeleton rows
makes `alg1RhsRepaired` equal to `hdgSchurRhs` identically. -/
theorem alg1Rhs_repaired_eq_hdgSchurRhs [Fintype Elem] [DecidableEq Elem] [Fintype Face]
    [DecidableEq Face] [∀ i, Fintype (Loc i)] [∀ i, DecidableEq (Loc i)] [CommRing R]
    (adj : Elem → Face → Prop) [∀ i, DecidablePred (adj i)]
    {A_loc : ∀ i : Elem, Matrix (Loc i) (Loc i) R} (hA : ∀ i : Elem, IsUnit (A_loc i))
    (C_loc : ∀ (i : Elem) (j : Face), Matrix (FaceDof j) (Loc i) R)
    (G_loc : ∀ i : Elem, Matrix UIdx (Loc i) R) (f_loc : ∀ i : Elem, Loc i → R)
    (g_elem : Elem → (Σ j : Face, FaceDof j) → R) (hVec : UIdx → R) :
    alg1RhsRepaired adj A_loc C_loc G_loc f_loc g_elem hVec =
      hdgSchurRhs (globalA A_loc) (globalC adj C_loc) (globalG G_loc)
        (fun ⟨i, α⟩ ↦ f_loc i α) (∑ i : Elem, g_elem i) hVec := by
  have hAf : ∀ i : Elem, ∀ α : Loc i,
      ((globalA A_loc)⁻¹ *ᵥ (fun ⟨i', α'⟩ ↦ f_loc i' α')) ⟨i, α⟩ =
        ((A_loc i)⁻¹ *ᵥ f_loc i) α := fun i α ↦ globalA_inv_mulVec hA _ i α
  ext (⟨f, β⟩ | r)
  · simp only [alg1RhsRepaired, hdgSchurRhs_inl, Sum.elim_inl, Pi.sub_apply, Pi.add_apply,
      Pi.neg_apply, Finset.sum_apply]
    have hC_sum : (∑ i : Elem, ∑ j ∈ Finset.univ.filter (adj i),
          embedFaceVec j (C_loc i j *ᵥ alg1Xi A_loc f_loc i) ⟨f, β⟩) =
        -(globalC adj C_loc *ᵥ ((globalA A_loc)⁻¹ *ᵥ fun ⟨i, α⟩ ↦ f_loc i α)) ⟨f, β⟩ := by
      have h1 : ∀ i : Elem, (∑ j ∈ Finset.univ.filter (adj i),
            embedFaceVec j (C_loc i j *ᵥ alg1Xi A_loc f_loc i) ⟨f, β⟩) =
          -(if adj i f then
            ∑ α : Loc i, C_loc i f β α * ((A_loc i)⁻¹ *ᵥ f_loc i) α else 0) := fun i ↦ by
        rw [← Finset.sum_apply, sum_embedFaceVec]
        by_cases hf : adj i f
        · simp only [hf, ↓reduceIte]
          rw [alg1Xi_def, mulVec_neg, Pi.neg_apply, mulVec, dotProduct]
        · simp [hf]
      simp_rw [h1, Finset.sum_neg_distrib]; rw [neg_inj, mulVec, dotProduct, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hf : adj i f
      · simp only [hf, ↓reduceIte]; exact Finset.sum_congr rfl fun α _ ↦ by
          simp [globalC_def, hf, hAf]
      · simp [hf, globalC_def]
    rw [hC_sum, sub_neg_eq_add]
  · simp only [alg1RhsRepaired, hdgSchurRhs_inr, Sum.elim_inr, Pi.sub_apply, Pi.add_apply,
      Pi.neg_apply, Finset.sum_apply]
    have hG_sum : (∑ i : Elem, (G_loc i *ᵥ alg1Xi A_loc f_loc i) r) =
        -(globalG G_loc *ᵥ ((globalA A_loc)⁻¹ *ᵥ fun ⟨i, α⟩ ↦ f_loc i α)) r := by
      have h1 : ∀ i : Elem, (G_loc i *ᵥ alg1Xi A_loc f_loc i) r =
          -∑ α : Loc i, G_loc i r α * ((A_loc i)⁻¹ *ᵥ f_loc i) α := fun i ↦ by
        rw [alg1Xi_def, mulVec_neg, Pi.neg_apply, mulVec, dotProduct]
      simp_rw [h1, Finset.sum_neg_distrib]; rw [neg_inj, mulVec, dotProduct, Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦ by
        simp [globalG_def, hAf]
    rw [hG_sum, sub_neg_eq_add]

end AssemblyDefs

/-- **Source Erratum (Algorithm 1, line 539)**: literal Algorithm 1 omits subtracting `C_j *ᵥ ξ_i`
from `b`. On a non-degenerate 1-element / 1-face system (`A = 1`, `B = 1`, `E = 0`, `C = 1`,
`D = 2 • 1`, `K = 1`, `f = 1`, `g = 0`, `hVec = 0`), the 3×3 Newton system is invertible and
`alg1MatrixLiteral = hdgSchurMatrix`, yet `alg1RhsLiteral ≠ hdgSchurRhs` and the literal
Algorithm 1 solve fails the 3×3 Newton system. -/
theorem erratum_alg1_missing_C_xi :
    let adj : Fin 1 → Fin 1 → Prop := fun _ _ ↦ True
    let A_loc : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let B_loc : Fin 1 → Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
    let E_loc : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let C_loc : Fin 1 → Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
    let D_elem : Fin 1 → Matrix (Σ _ : Fin 1, Fin 1) (Σ _ : Fin 1, Fin 1) ℝ :=
      fun _ ↦ (2 : ℝ) • 1
    let F_elem : Fin 1 → Matrix (Σ _ : Fin 1, Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let G_loc : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let H_elem : Fin 1 → Matrix (Fin 1) (Σ _ : Fin 1, Fin 1) ℝ := fun _ ↦ 0
    let K : Matrix (Fin 1) (Fin 1) ℝ := 1
    let f_loc : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let g_elem : Fin 1 → (Σ _ : Fin 1, Fin 1) → ℝ := fun _ _ ↦ 0
    let hVec : Fin 1 → ℝ := 0
    let A := globalA A_loc; let B := globalB adj B_loc; let E := globalE E_loc
    let C := globalC adj C_loc; let D := ∑ i : Fin 1, D_elem i; let F := ∑ i : Fin 1, F_elem i
    let G := globalG G_loc; let H := ∑ i : Fin 1, H_elem i
    let f : (Σ _ : Fin 1, Fin 1) → ℝ := fun ⟨i, α⟩ ↦ f_loc i α
    let g := ∑ i : Fin 1, g_elem i
    IsUnit (hdgNewtonMatrix A B E C D F G H K) ∧
      alg1RhsLiteral A_loc G_loc f_loc g_elem hVec ≠ hdgSchurRhs A C G f g hVec ∧
      ∃ (dlam : (Σ _ : Fin 1, Fin 1) → ℝ) (du : Fin 1 → ℝ),
        alg1MatrixLiteral adj A_loc B_loc E_loc C_loc D_elem F_elem G_loc H_elem K *ᵥ
            Sum.elim dlam du = alg1RhsLiteral A_loc G_loc f_loc g_elem hVec ∧
          hdgNewtonMatrix A B E C D F G H K *ᵥ
              vec3 (fun ⟨i, α⟩ ↦ alg1Recovery adj A_loc B_loc E_loc f_loc dlam du i α) dlam du ≠
            vec3 (-f) (-g) (-hVec) := by
  intro adj A_loc B_loc E_loc C_loc D_elem F_elem G_loc H_elem K f_loc g_elem hVec
    A B E C D F G H f g
  have hA1 : A = 1 := by
    ext ⟨i1, a1⟩ ⟨i2, a2⟩; fin_cases i1; fin_cases i2; fin_cases a1; fin_cases a2
    simp [A, globalA_def, A_loc]
  have hS : hdgSchurMatrix A B E C D F G H K = 1 := by
    rw [hdgSchurMatrix_def, hA1, inv_one]; ext (⟨f1, b1⟩ | r1) (⟨f2, b2⟩ | r2)
    · fin_cases f1; fin_cases b1; fin_cases f2; fin_cases b2
      simp [adj, B, C, D, globalB_def, globalC_def, B_loc, C_loc, D_elem, Matrix.mul_apply,
        Fintype.sum_sigma]; norm_num
    · simp [E, F, globalE_def, E_loc, F_elem, Matrix.mul_apply]
    · simp [G, H, globalG_def, G_loc, H_elem, Matrix.mul_apply]
    · fin_cases r1; fin_cases r2
      simp [G, E, K, globalG_def, globalE_def, G_loc, E_loc, Matrix.mul_apply]
  refine ⟨(isUnit_hdgNewtonMatrix_iff (by rw [hA1]; exact isUnit_one) B E C D F G H K).mpr
    (by rw [hS]; exact isUnit_one), ?_, 0, 0, ?_, ?_⟩
  · intro heq; have hc := congrFun heq (Sum.inl ⟨0, 0⟩)
    simp [alg1RhsLiteral, hdgSchurRhs_inl, hA1, adj, g, g_elem, C, globalC_def, C_loc, f, f_loc,
      Matrix.mulVec, dotProduct, Fintype.sum_sigma] at hc
  · ext (⟨j, β⟩ | r) <;> simp [alg1MatrixLiteral, alg1RhsLiteral, alg1Xi_def, alg1Omega_def,
      alg1Gamma_def, g_elem, hVec, G_loc, E_loc]
  · intro heq; have h2 := congrFun heq (Sum.inl (Sum.inr ⟨0, 0⟩))
    rw [hdgNewtonMatrix_mulVec_vec3, vec3_inl_inr, vec3_inl_inr] at h2
    simp [adj, C, globalC_def, C_loc, D, D_elem, F, F_elem, g, g_elem, alg1Recovery_def,
      alg1Xi_def, A_loc, f_loc, mulVec, dotProduct, Fintype.sum_sigma] at h2

/-- **Source Erratum (Algorithm 1, lines 519–540)**: literal Algorithm 1 omits subtracting
`C_j Ω_i` from the `(λ, u)` block of `S` when `E ≠ 0`, so `alg1MatrixLiteral ≠ hdgSchurMatrix` and
literal Algorithm 1 fails to solve the coupled 3×3 Newton system. -/
theorem erratum_alg1_missing_C_omega :
    let adj : Fin 1 → Fin 1 → Prop := fun _ _ ↦ True
    let A_loc : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let B_loc : Fin 1 → Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 0
    let E_loc : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let C_loc : Fin 1 → Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
    let D_elem : Fin 1 → Matrix (Σ _ : Fin 1, Fin 1) (Σ _ : Fin 1, Fin 1) ℝ := fun _ ↦ 1
    let F_elem : Fin 1 → Matrix (Σ _ : Fin 1, Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let G_loc : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let H_elem : Fin 1 → Matrix (Fin 1) (Σ _ : Fin 1, Fin 1) ℝ := fun _ ↦ 0
    let K : Matrix (Fin 1) (Fin 1) ℝ := 1
    let f_loc : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let g_elem : Fin 1 → (Σ _ : Fin 1, Fin 1) → ℝ := fun _ _ ↦ 0
    let hVec : Fin 1 → ℝ := fun _ ↦ 1
    let A := globalA A_loc; let B := globalB adj B_loc; let E := globalE E_loc
    let C := globalC adj C_loc; let D := ∑ i : Fin 1, D_elem i; let F := ∑ i : Fin 1, F_elem i
    let G := globalG G_loc; let H := ∑ i : Fin 1, H_elem i
    let f : (Σ _ : Fin 1, Fin 1) → ℝ := fun ⟨i, α⟩ ↦ f_loc i α
    let g := ∑ i : Fin 1, g_elem i
    alg1MatrixLiteral adj A_loc B_loc E_loc C_loc D_elem F_elem G_loc H_elem K ≠
        hdgSchurMatrix A B E C D F G H K ∧
      ∃ (dlam : (Σ _ : Fin 1, Fin 1) → ℝ) (du : Fin 1 → ℝ),
        alg1MatrixLiteral adj A_loc B_loc E_loc C_loc D_elem F_elem G_loc H_elem K *ᵥ
            Sum.elim dlam du = alg1RhsLiteral A_loc G_loc f_loc g_elem hVec ∧
          hdgNewtonMatrix A B E C D F G H K *ᵥ
              vec3 (fun ⟨i, α⟩ ↦ alg1Recovery adj A_loc B_loc E_loc f_loc dlam du i α) dlam du ≠
            vec3 (-f) (-g) (-hVec) := by
  intro adj A_loc B_loc E_loc C_loc D_elem F_elem G_loc H_elem K f_loc g_elem hVec
    A B E C D F G H f g
  have hA1 : A = 1 := by
    ext ⟨i1, a1⟩ ⟨i2, a2⟩; fin_cases i1; fin_cases i2; fin_cases a1; fin_cases a2
    simp [A, globalA_def, A_loc]
  refine ⟨?_, 0, fun _ ↦ -1, ?_, ?_⟩
  · intro heq; have hc := congrFun (congrFun heq (Sum.inl ⟨0, 0⟩)) (Sum.inr 0)
    simp [alg1MatrixLiteral, hdgSchurMatrix_def, hA1, adj, F_elem, F, C, globalC_def, C_loc, E,
      globalE_def, E_loc, Matrix.mul_apply, Fintype.sum_sigma] at hc
  · ext (⟨j, β⟩ | r)
    · rw [alg1MatrixLiteral, Matrix.fromBlocks_mulVec]; simp [alg1RhsLiteral, F_elem, g_elem]
    · fin_cases r; rw [alg1MatrixLiteral, Matrix.fromBlocks_mulVec]
      simp [alg1RhsLiteral, alg1Omega_def, alg1Xi_def, H_elem, G_loc, K, hVec, f_loc]
  · intro heq; have h2 := congrFun heq (Sum.inl (Sum.inr ⟨0, 0⟩))
    rw [hdgNewtonMatrix_mulVec_vec3, vec3_inl_inr, vec3_inl_inr] at h2
    simp [adj, C, globalC_def, C_loc, D, D_elem, F, F_elem, g, g_elem, alg1Recovery_def,
      alg1Xi_def, alg1Omega_def, A_loc, E_loc, f_loc, mulVec, dotProduct, Fintype.sum_sigma] at h2

/-- Line 121 `θ` divergence-cleaning source term `(c₀² L / (V_A² δ_p)) ρ_c`. -/
def thetaSourceLine121 (P : TwoFluidParameters) (rhoI rhoE : ℝ) : ℝ :=
  (P.lightSpeedRatio ^ 2 * P.invSkinDepth) * chargeDensity P rhoI rhoE

/-- Definitional unfolding of `thetaSourceLine121`. -/
theorem thetaSourceLine121_def (P : TwoFluidParameters) (rhoI rhoE : ℝ) :
    thetaSourceLine121 P rhoI rhoE =
      (P.lightSpeedRatio ^ 2 * P.invSkinDepth) * chargeDensity P rhoI rhoE := by rfl

/-- Literal line 407 `θ` source term `c₀² L / (V_A² δ_p)`, omitting the `ρ_c` factor. -/
def thetaSourceLine407 (P : TwoFluidParameters) : ℝ := P.lightSpeedRatio ^ 2 * P.invSkinDepth

/-- Definitional unfolding of `thetaSourceLine407`. -/
theorem thetaSourceLine407_def (P : TwoFluidParameters) :
    thetaSourceLine407 P = P.lightSpeedRatio ^ 2 * P.invSkinDepth := by rfl

/-- At any physical quasi-neutral state (`ρ_c = 0`), the exact line 121 `θ` source term vanishes
while literal line 407 remains strictly positive (`c₀² L / (V_A² δ_p) > 0`). -/
theorem thetaSourceLine121_eq_zero_of_chargeNeutral {P : TwoFluidParameters} (hP : P.IsPhysical)
    {rhoI rhoE : ℝ} (hneutral : chargeDensity P rhoI rhoE = 0) :
    thetaSourceLine121 P rhoI rhoE = 0 ∧ 0 < thetaSourceLine407 P ∧
      thetaSourceLine407 P ≠ thetaSourceLine121 P rhoI rhoE := by
  have hphys := (TwoFluidParameters.isPhysical_def P).mp hP
  have h407 : 0 < thetaSourceLine407 P := by
    rw [thetaSourceLine407_def]
    exact mul_pos (sq_pos_of_pos hphys.2.2.2.2.2) hphys.2.2.2.2.1
  have h121 : thetaSourceLine121 P rhoI rhoE = 0 := by
    rw [thetaSourceLine121_def, hneutral, mul_zero]
  exact ⟨h121, h407, by rw [h121]; exact h407.ne'⟩

/-- **Source Erratum (line 407 vs. line 121)**: at the physical quasi-neutral Section 2 benchmark
parameters (`m_i = 1`, `m_e = 1/1836`, `Z_i = -Z_e = 1`, `L/δ_p = 1`, `c₀/V_A = 1`, `ρ_i = 1`,
`ρ_e = 1/1836`), `chargeDensity = 0` so the exact line 121 `θ` source vanishes (`0`), whereas
literal line 407 evaluates to `1 ≠ 0`. -/
theorem erratum_line407_theta_source :
    let P : TwoFluidParameters :=
      { mI := 1, mE := 1 / 1836, zI := 1, zE := -1, gamma := 5 / 3,
        invSkinDepth := 1, lightSpeedRatio := 1 }
    P.IsPhysical ∧ chargeDensity P 1 (1 / 1836) = 0 ∧ thetaSourceLine121 P 1 (1 / 1836) = 0 ∧
      thetaSourceLine407 P = 1 ∧
      thetaSourceLine407 P ≠ thetaSourceLine121 P 1 (1 / 1836) := by
  intro P
  have hphys : P.IsPhysical := by rw [TwoFluidParameters.isPhysical_def]; norm_num [P]
  have hrho : chargeDensity P 1 (1 / 1836) = 0 := by
    rw [chargeDensity_def, TwoFluidParameters.alphaI_def, TwoFluidParameters.alphaE_def]
    norm_num [P]
  have hcmp := thetaSourceLine121_eq_zero_of_chargeNeutral hphys hrho
  exact ⟨hphys, hrho, hcmp.1, by rw [thetaSourceLine407_def]; norm_num [P], hcmp.2.2⟩

end Algorithm1

end

end

end Papers.arxiv_2405_02182
