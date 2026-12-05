module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sahel Vahedi Noori, Bin Hu, Geir Dullerud, Peter Seiler, "A Complete Set of Quadratic Constraints
for Repeated ReLU and Generalizations", arXiv:2407.06888 (v1), https://arxiv.org/abs/2407.06888.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.Optimization.Conic.StandardQuadratic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.Geometry.Neuromanifold.Activation

/-!
# Core Definitions for Quadratic Constraints of Repeated ReLU and Generalizations
(`arXiv:2407.06888v1`)

Defines the foundational objects and matrix classes for Sahel Vahedi Noori, Bin Hu,
Geir Dullerud, and Peter Seiler, *"A Complete Set of Quadratic Constraints for Repeated ReLU and
Generalizations"* (`arXiv:2407.06888v1`), stated on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers inside `Papers.arxiv_2407_06888`.

## Main declarations

- **Activations**: `repeatedRelu` (bridged to `TauCeti.Neuromanifold.reluActivation` and
  `Real.relu`), `flippedRelu`, `pwlSlopeScalar`, `pwlSlopeActivation`, and `householderActivation`
  (bridged to `Matrix.householder`).
- **Quadratic constraints**: `SatisfiesQC`, `SatisfiesQCSet`, `SatisfiesIncQC`, and
  `SatisfiesIncQCSet`.
- **Matrix classes**: `IsSignDiag` ($D_{\pm 1}^n$), `IsDoublyHyperdominant` ($DH^n$),
  `IsCopositiveRelaxed`, and `Matrix.IsCopositive` ($COP^n$).
- **QC & Incremental QC families**: `qcSet1` ($\mathcal{M}_1$), `qcSet2` ($\mathcal{M}_2$),
  `qcSet3` ($\mathcal{M}_3$), `completeQCSet` ($\mathcal{M}_c$), `incQcSet1`
  ($\mathcal{M}_1^{\mathrm{inc}}$), `completeIncQCSet` ($\mathcal{M}_c^{\mathrm{inc}}$),
  `incQcSet2` ($\mathcal{M}_2^{\mathrm{inc}}$), `pwlSlopeQCSet` ($\mathcal{M}_{\alpha\beta}$),
  and `householderQCSet` ($\mathcal{M}_h$).

## Source correspondence

- Section 2: `repeatedRelu`, `SatisfiesQC`, `SatisfiesQCSet`, `qcSet1`,
  `qcSet2`, `IsDoublyHyperdominant`, `qcSet3`, `SatisfiesIncQC`, `SatisfiesIncQCSet`, `incQcSet1`.
- Section 3: `IsSignDiag`, `completeQCLift`, `completeQCBlock`,
  `completeQCSet`, `flippedRelu`, `completeIncQCLift`, `completeIncQCBlock`, `completeIncQCSet`,
  `incQcSet2`.
- Section 4: `pwlSlopeScalar`, `pwlSlopeActivation`,
  `pwlSlopeLift`, `pwlSlopeQCSet`, `householderActivation`, `householderLift`, `householderQCSet`.
- Section 5.3: `IsCopositiveRelaxed`.
-/

namespace Papers.arxiv_2407_06888

open Matrix

@[expose] public section

/-! ### Repeated ReLU and Flipped ReLU -/

/-- Repeated ReLU activation $\Phi : \mathbb{R}^n \to \mathbb{R}^n$ acting coordinatewise by
`Real.relu`, defined via `TauCeti.Neuromanifold.reluActivation`. -/
def repeatedRelu (n : ℕ) : (Fin n → ℝ) → (Fin n → ℝ) :=
  TauCeti.Neuromanifold.reluActivation ()

/-- Definitional equation for `repeatedRelu`. -/
theorem repeatedRelu_def (n : ℕ) :
    repeatedRelu n = TauCeti.Neuromanifold.reluActivation () :=
  rfl

@[simp, grind =]
theorem repeatedRelu_apply (n : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    repeatedRelu n v i = Real.relu (v i) := by
  rw [repeatedRelu_def, TauCeti.Neuromanifold.reluActivation_apply, Real.relu_def]

theorem repeatedRelu_nonneg (n : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    0 ≤ repeatedRelu n v i := by
  rw [repeatedRelu_apply]
  exact Real.relu_nonneg (v i)

theorem le_repeatedRelu (n : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    v i ≤ repeatedRelu n v i := by
  rw [repeatedRelu_apply]
  exact Real.le_relu (v i)

theorem repeatedRelu_of_nonneg {n : ℕ} {v : Fin n → ℝ} {i : Fin n} (hv : 0 ≤ v i) :
    repeatedRelu n v i = v i := by
  rw [repeatedRelu_apply]
  exact Real.relu_of_nonneg hv

theorem repeatedRelu_of_nonpos {n : ℕ} {v : Fin n → ℝ} {i : Fin n} (hv : v i ≤ 0) :
    repeatedRelu n v i = 0 := by
  rw [repeatedRelu_apply]
  exact Real.relu_of_nonpos hv

theorem repeatedRelu_complementarity (n : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    repeatedRelu n v i * (v i - repeatedRelu n v i) = 0 := by
  rcases le_total 0 (v i) with hv | hv
  · rw [repeatedRelu_of_nonneg hv, sub_self, mul_zero]
  · rw [repeatedRelu_of_nonpos hv, zero_mul]

/-- Flipped ReLU activation $\Phi^{\mathrm{flip}}(v) := -\Phi(-v)$. -/
def flippedRelu (n : ℕ) (v : Fin n → ℝ) : Fin n → ℝ :=
  -repeatedRelu n (-v)

/-- Definitional equation for `flippedRelu`. -/
theorem flippedRelu_def (n : ℕ) :
    flippedRelu n = fun v ↦ -repeatedRelu n (-v) :=
  rfl

@[simp, grind =]
theorem flippedRelu_apply (n : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    flippedRelu n v i = -Real.relu (-v i) := by
  rw [flippedRelu_def]
  simp [repeatedRelu_apply]

theorem flippedRelu_nonpos (n : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    flippedRelu n v i ≤ 0 := by
  rw [flippedRelu_apply]
  exact neg_nonpos.mpr (Real.relu_nonneg (-v i))

theorem flippedRelu_le (n : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    flippedRelu n v i ≤ v i := by
  rw [flippedRelu_apply]
  linarith [Real.le_relu (-v i)]

theorem flippedRelu_of_nonpos {n : ℕ} {v : Fin n → ℝ} {i : Fin n} (hv : v i ≤ 0) :
    flippedRelu n v i = v i := by
  rw [flippedRelu_apply, Real.relu_of_nonneg (neg_nonneg.mpr hv), neg_neg]

theorem flippedRelu_of_nonneg {n : ℕ} {v : Fin n → ℝ} {i : Fin n} (hv : 0 ≤ v i) :
    flippedRelu n v i = 0 := by
  rw [flippedRelu_apply, Real.relu_of_nonpos (neg_nonpos.mpr hv), neg_zero]

/-! ### Quadratic Constraints and Incremental Quadratic Constraints -/

/-- A function $F : \mathbb{R}^n \to \mathbb{R}^m$ satisfies the quadratic constraint (QC) defined
by $M \in \mathbb{R}^{(n+m) \times (n+m)}$ if
$\begin{bmatrix} v \\ F(v) \end{bmatrix}^\top M \begin{bmatrix} v \\ F(v) \end{bmatrix} \ge 0$
for all $v \in \mathbb{R}^n$. -/
def SatisfiesQC {n m : ℕ} (M : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ)
    (F : (Fin n → ℝ) → (Fin m → ℝ)) : Prop :=
  ∀ v : Fin n → ℝ, 0 ≤ Sum.elim v (F v) ⬝ᵥ (M *ᵥ Sum.elim v (F v))

/-- Definitional equation for `SatisfiesQC`. -/
theorem satisfiesQC_def {n m : ℕ} (M : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ)
    (F : (Fin n → ℝ) → (Fin m → ℝ)) :
    SatisfiesQC M F = ∀ v : Fin n → ℝ, 0 ≤ Sum.elim v (F v) ⬝ᵥ (M *ᵥ Sum.elim v (F v)) :=
  rfl

@[simp, grind =]
theorem satisfiesQC_iff {n m : ℕ} {M : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ}
    {F : (Fin n → ℝ) → (Fin m → ℝ)} :
    SatisfiesQC M F ↔ ∀ v : Fin n → ℝ, 0 ≤ Sum.elim v (F v) ⬝ᵥ (M *ᵥ Sum.elim v (F v)) :=
  Iff.rfl

/-- A function $F : \mathbb{R}^n \to \mathbb{R}^m$ satisfies the family of quadratic constraints
$\mathcal{M}$ ($F \in QC(\mathcal{M})$) if it satisfies `SatisfiesQC M F` for every
$M \in \mathcal{M}$. -/
def SatisfiesQCSet {n m : ℕ} (ℳ : Set (Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ))
    (F : (Fin n → ℝ) → (Fin m → ℝ)) : Prop :=
  ∀ M ∈ ℳ, SatisfiesQC M F

/-- Definitional equation for `SatisfiesQCSet`. -/
theorem satisfiesQCSet_def {n m : ℕ} (ℳ : Set (Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ))
    (F : (Fin n → ℝ) → (Fin m → ℝ)) :
    SatisfiesQCSet ℳ F = ∀ M ∈ ℳ, SatisfiesQC M F :=
  rfl

@[simp, grind =]
theorem satisfiesQCSet_iff {n m : ℕ} {ℳ : Set (Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ)}
    {F : (Fin n → ℝ) → (Fin m → ℝ)} :
    SatisfiesQCSet ℳ F ↔ ∀ M ∈ ℳ, SatisfiesQC M F :=
  Iff.rfl

/-- A function $F : \mathbb{R}^n \to \mathbb{R}^m$ satisfies the incremental quadratic constraint
defined by $M \in \mathbb{R}^{(n+m) \times (n+m)}$ if
$\begin{bmatrix} \bar{v} - \hat{v} \\ F(\bar{v}) - F(\hat{v}) \end{bmatrix}^\top M
\begin{bmatrix} \bar{v} - \hat{v} \\ F(\bar{v}) - F(\hat{v}) \end{bmatrix} \ge 0$
for all $\bar{v}, \hat{v} \in \mathbb{R}^n$. -/
def SatisfiesIncQC {n m : ℕ} (M : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ)
    (F : (Fin n → ℝ) → (Fin m → ℝ)) : Prop :=
  ∀ v₁ v₂ : Fin n → ℝ,
    0 ≤ Sum.elim (v₁ - v₂) (F v₁ - F v₂) ⬝ᵥ (M *ᵥ Sum.elim (v₁ - v₂) (F v₁ - F v₂))

/-- Definitional equation for `SatisfiesIncQC`. -/
theorem satisfiesIncQC_def {n m : ℕ} (M : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ)
    (F : (Fin n → ℝ) → (Fin m → ℝ)) :
    SatisfiesIncQC M F = ∀ v₁ v₂ : Fin n → ℝ,
      0 ≤ Sum.elim (v₁ - v₂) (F v₁ - F v₂) ⬝ᵥ (M *ᵥ Sum.elim (v₁ - v₂) (F v₁ - F v₂)) :=
  rfl

@[simp, grind =]
theorem satisfiesIncQC_iff {n m : ℕ} {M : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ}
    {F : (Fin n → ℝ) → (Fin m → ℝ)} :
    SatisfiesIncQC M F ↔ ∀ v₁ v₂ : Fin n → ℝ,
      0 ≤ Sum.elim (v₁ - v₂) (F v₁ - F v₂) ⬝ᵥ (M *ᵥ Sum.elim (v₁ - v₂) (F v₁ - F v₂)) :=
  Iff.rfl

/-- A function $F : \mathbb{R}^n \to \mathbb{R}^m$ satisfies the family of incremental quadratic
constraints $\mathcal{M}$ ($F \in QC^{\mathrm{inc}}(\mathcal{M})$) if it satisfies
`SatisfiesIncQC M F` for every $M \in \mathcal{M}$. -/
def SatisfiesIncQCSet {n m : ℕ} (ℳ : Set (Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ))
    (F : (Fin n → ℝ) → (Fin m → ℝ)) : Prop :=
  ∀ M ∈ ℳ, SatisfiesIncQC M F

/-- Definitional equation for `SatisfiesIncQCSet`. -/
theorem satisfiesIncQCSet_def {n m : ℕ} (ℳ : Set (Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ))
    (F : (Fin n → ℝ) → (Fin m → ℝ)) :
    SatisfiesIncQCSet ℳ F = ∀ M ∈ ℳ, SatisfiesIncQC M F :=
  rfl

@[simp, grind =]
theorem satisfiesIncQCSet_iff {n m : ℕ} {ℳ : Set (Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ)}
    {F : (Fin n → ℝ) → (Fin m → ℝ)} :
    SatisfiesIncQCSet ℳ F ↔ ∀ M ∈ ℳ, SatisfiesIncQC M F :=
  Iff.rfl

/-! ### Matrix Classes: Sign-Diagonal, Doubly Hyperdominant, and Copositivity Relaxation -/

/-- The class $D_{\pm 1}^n$ of $n \times n$ real diagonal matrices whose diagonal entries lie in
$\{1, -1\}$. -/
def IsSignDiag {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ D = Matrix.diagonal s

/-- Definitional equation for `IsSignDiag`. -/
theorem isSignDiag_def {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    IsSignDiag D = ∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ D = Matrix.diagonal s :=
  rfl

@[simp, grind =]
theorem isSignDiag_iff {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} :
    IsSignDiag D ↔ ∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ D = Matrix.diagonal s :=
  Iff.rfl

theorem isSignDiag_diagonal {n : ℕ} {s : Fin n → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) :
    IsSignDiag (Matrix.diagonal s) :=
  ⟨s, hs, rfl⟩

theorem IsSignDiag.isDiag {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : IsSignDiag D) :
    Matrix.IsDiag D := by
  rcases hD with ⟨s, _, rfl⟩
  exact Matrix.isDiag_diagonal s

theorem IsSignDiag.isSymm {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : IsSignDiag D) :
    D.IsSymm :=
  hD.isDiag.isSymm

theorem IsSignDiag.transpose {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : IsSignDiag D) :
    Dᵀ = D :=
  hD.isSymm

theorem IsSignDiag.mul_self {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : IsSignDiag D) :
    D * D = 1 := by
  rcases hD with ⟨s, hs, rfl⟩
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    rcases hs i with h1 | h1 <;> simp [h1]
  · simp [hij]

/-- A real $n \times n$ matrix $Q$ is doubly hyperdominant ($Q \in DH^n$) if its off-diagonal
entries are nonpositive and all row sums and column sums are nonnegative. -/
def IsDoublyHyperdominant {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, i ≠ j → Q i j ≤ 0) ∧ (∀ i, 0 ≤ ∑ j, Q i j) ∧ (∀ j, 0 ≤ ∑ i, Q i j)

/-- Definitional equation for `IsDoublyHyperdominant`. -/
theorem isDoublyHyperdominant_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    IsDoublyHyperdominant Q =
      ((∀ i j, i ≠ j → Q i j ≤ 0) ∧ (∀ i, 0 ≤ ∑ j, Q i j) ∧ (∀ j, 0 ≤ ∑ i, Q i j)) :=
  rfl

@[simp, grind =]
theorem isDoublyHyperdominant_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} :
    IsDoublyHyperdominant Q ↔
      (∀ i j, i ≠ j → Q i j ≤ 0) ∧ (∀ i, 0 ≤ ∑ j, Q i j) ∧ (∀ j, 0 ≤ ∑ i, Q i j) :=
  Iff.rfl

theorem IsDoublyHyperdominant.offDiag_nonpos {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsDoublyHyperdominant Q) {i j : Fin n} (hij : i ≠ j) : Q i j ≤ 0 :=
  hQ.1 i j hij

theorem IsDoublyHyperdominant.rowSum_nonneg {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsDoublyHyperdominant Q) (i : Fin n) : 0 ≤ ∑ j, Q i j :=
  hQ.2.1 i

theorem IsDoublyHyperdominant.colSum_nonneg {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsDoublyHyperdominant Q) (j : Fin n) : 0 ≤ ∑ i, Q i j :=
  hQ.2.2 j

theorem IsDoublyHyperdominant.transpose {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsDoublyHyperdominant Q) : IsDoublyHyperdominant Qᵀ :=
  ⟨fun i j hij ↦ hQ.1 j i hij.symm, fun i ↦ by simpa using hQ.2.2 i,
    fun j ↦ by simpa using hQ.2.1 j⟩

theorem isDoublyHyperdominant_zero (n : ℕ) :
    IsDoublyHyperdominant (0 : Matrix (Fin n) (Fin n) ℝ) :=
  ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- Standard SDP copositivity relaxation: a real square matrix $Q$ satisfies the relaxed
copositivity condition if $Q - N \succeq 0$ for some symmetric entrywise nonnegative matrix $N$. -/
def IsCopositiveRelaxed {ι : Type*} (Q : Matrix ι ι ℝ) : Prop :=
  ∃ N : Matrix ι ι ℝ, N.IsSymm ∧ (∀ i j, 0 ≤ N i j) ∧ (Q - N).PosSemidef

/-- Definitional equation for `IsCopositiveRelaxed`. -/
theorem isCopositiveRelaxed_def {ι : Type*} (Q : Matrix ι ι ℝ) :
    IsCopositiveRelaxed Q =
      ∃ N : Matrix ι ι ℝ, N.IsSymm ∧ (∀ i j, 0 ≤ N i j) ∧ (Q - N).PosSemidef :=
  rfl

@[simp, grind =]
theorem isCopositiveRelaxed_iff {ι : Type*} {Q : Matrix ι ι ℝ} :
    IsCopositiveRelaxed Q ↔
      ∃ N : Matrix ι ι ℝ, N.IsSymm ∧ (∀ i j, 0 ≤ N i j) ∧ (Q - N).PosSemidef :=
  Iff.rfl

theorem IsCopositiveRelaxed.isSymm {ι : Type*} {Q : Matrix ι ι ℝ}
    (hQ : IsCopositiveRelaxed Q) : Q.IsSymm := by
  rcases hQ with ⟨N, hN, _, hPSD⟩
  have hSub : (Q - N).IsSymm := hPSD.isHermitian
  have hAdd : (Q - N + N).IsSymm := hSub.add hN
  simpa using hAdd

theorem IsCopositiveRelaxed.isCopositive {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ}
    (hQ : IsCopositiveRelaxed Q) : Q.IsCopositive := by
  rcases hQ with ⟨N, _, hN_nonneg, hPSD⟩
  intro x hx
  have h1 : 0 ≤ x ⬝ᵥ ((Q - N) *ᵥ x) := by
    simpa using hPSD.dotProduct_mulVec_nonneg x
  have h2 : 0 ≤ x ⬝ᵥ (N *ᵥ x) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hx i) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hN_nonneg i j) (hx j))
  have hEq : x ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ ((Q - N) *ᵥ x) + x ⬝ᵥ (N *ᵥ x) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, sub_add_cancel]
  rw [hEq]
  exact add_nonneg h1 h2

theorem isCopositiveRelaxed_of_nonneg_entries {ι : Type*} {Q : Matrix ι ι ℝ}
    (hSymm : Q.IsSymm) (hNonneg : ∀ i j, 0 ≤ Q i j) : IsCopositiveRelaxed Q :=
  ⟨Q, hSymm, hNonneg, by simpa using Matrix.PosSemidef.zero⟩

/-! ### QC and Incremental QC Matrix Families for ReLU -/

/-- Complementarity QC set $\mathcal{M}_1$ for repeated ReLU of dimension $n$. -/
def qcSet1 (n : ℕ) : Set (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :=
  { M | ∃ Q₁ : Matrix (Fin n) (Fin n) ℝ,
    Matrix.IsDiag Q₁ ∧ M = Matrix.fromBlocks 0 Q₁ Q₁ (-(2 : ℝ) • Q₁) }

/-- Definitional equation for `qcSet1`. -/
theorem qcSet1_def (n : ℕ) :
    qcSet1 n = { M | ∃ Q₁ : Matrix (Fin n) (Fin n) ℝ,
      Matrix.IsDiag Q₁ ∧ M = Matrix.fromBlocks 0 Q₁ Q₁ (-(2 : ℝ) • Q₁) } :=
  rfl

@[simp, grind =]
theorem mem_qcSet1_iff {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    M ∈ qcSet1 n ↔ ∃ Q₁ : Matrix (Fin n) (Fin n) ℝ,
      Matrix.IsDiag Q₁ ∧ M = Matrix.fromBlocks 0 Q₁ Q₁ (-(2 : ℝ) • Q₁) :=
  Iff.rfl

theorem isSymm_of_mem_qcSet1 {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M ∈ qcSet1 n) : M.IsSymm := by
  rcases hM with ⟨Q₁, hQ₁, rfl⟩
  rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.transpose_smul, hQ₁.isSymm]

/-- Lifting matrix $\begin{bmatrix} -I & I \\ 0 & I \end{bmatrix}$ defining $\mathcal{M}_2$. -/
def qcLiftMatrix (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (-1) 1 0 1

/-- Definitional equation for `qcLiftMatrix`. -/
theorem qcLiftMatrix_def (n : ℕ) :
    qcLiftMatrix n = Matrix.fromBlocks (-1) 1 0 1 :=
  rfl

/-- Copositivity QC set $\mathcal{M}_2$ for repeated ReLU of dimension $n$. -/
def qcSet2 (n : ℕ) : Set (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :=
  { M | ∃ Q₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
    Q₂.IsSymm ∧ Q₂.IsCopositive ∧ M = (qcLiftMatrix n)ᵀ * Q₂ * qcLiftMatrix n }

/-- Definitional equation for `qcSet2`. -/
theorem qcSet2_def (n : ℕ) :
    qcSet2 n = { M | ∃ Q₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
      Q₂.IsSymm ∧ Q₂.IsCopositive ∧ M = (qcLiftMatrix n)ᵀ * Q₂ * qcLiftMatrix n } :=
  rfl

@[simp, grind =]
theorem mem_qcSet2_iff {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    M ∈ qcSet2 n ↔ ∃ Q₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
      Q₂.IsSymm ∧ Q₂.IsCopositive ∧ M = (qcLiftMatrix n)ᵀ * Q₂ * qcLiftMatrix n :=
  Iff.rfl

theorem isSymm_of_mem_qcSet2 {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M ∈ qcSet2 n) : M.IsSymm := by
  rcases hM with ⟨Q₂, hQ₂, _, rfl⟩
  rw [Matrix.IsSymm, Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hQ₂, Matrix.mul_assoc]

/-- Zames–Falb doubly hyperdominant QC set $\mathcal{M}_3$ for repeated ReLU of dimension $n$. -/
def qcSet3 (n : ℕ) : Set (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :=
  { M | ∃ Q₃ : Matrix (Fin n) (Fin n) ℝ,
    IsDoublyHyperdominant Q₃ ∧ M = Matrix.fromBlocks 0 Q₃ᵀ Q₃ (-(Q₃ + Q₃ᵀ)) }

/-- Definitional equation for `qcSet3`. -/
theorem qcSet3_def (n : ℕ) :
    qcSet3 n = { M | ∃ Q₃ : Matrix (Fin n) (Fin n) ℝ,
      IsDoublyHyperdominant Q₃ ∧ M = Matrix.fromBlocks 0 Q₃ᵀ Q₃ (-(Q₃ + Q₃ᵀ)) } :=
  rfl

@[simp, grind =]
theorem mem_qcSet3_iff {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    M ∈ qcSet3 n ↔ ∃ Q₃ : Matrix (Fin n) (Fin n) ℝ,
      IsDoublyHyperdominant Q₃ ∧ M = Matrix.fromBlocks 0 Q₃ᵀ Q₃ (-(Q₃ + Q₃ᵀ)) :=
  Iff.rfl

theorem isSymm_of_mem_qcSet3 {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M ∈ qcSet3 n) : M.IsSymm := by
  rcases hM with ⟨Q₃, _, rfl⟩
  rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.transpose_transpose, Matrix.transpose_neg, Matrix.transpose_add,
    Matrix.transpose_transpose, add_comm]

/-- Sign-indexed lifting matrix
$\begin{bmatrix} D \\ \frac{1}{2}(I + D) \end{bmatrix}$ for $M_D$. -/
noncomputable def completeQCLift {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n) ℝ :=
  Matrix.fromRows D ((1 / 2 : ℝ) • (1 + D))

/-- Definitional equation for `completeQCLift`. -/
theorem completeQCLift_def {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    completeQCLift D = Matrix.fromRows D ((1 / 2 : ℝ) • (1 + D)) :=
  rfl

/-- Sign-indexed congruence block $M_D := \begin{bmatrix} D \\ \frac{1}{2}(I + D) \end{bmatrix}^\top
M \begin{bmatrix} D \\ \frac{1}{2}(I + D) \end{bmatrix}$. -/
noncomputable def completeQCBlock {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (completeQCLift D)ᵀ * M * completeQCLift D

/-- Definitional equation for `completeQCBlock`. -/
theorem completeQCBlock_def {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) :
    completeQCBlock M D = (completeQCLift D)ᵀ * M * completeQCLift D :=
  rfl

theorem isSymm_completeQCBlock {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M.IsSymm) (D : Matrix (Fin n) (Fin n) ℝ) :
    (completeQCBlock M D).IsSymm := by
  rw [completeQCBlock_def, Matrix.IsSymm, Matrix.mul_assoc, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hM, Matrix.mul_assoc]

/-- The complete set $\mathcal{M}_c$ of QCs for repeated ReLU of dimension $n$. -/
def completeQCSet (n : ℕ) : Set (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :=
  { M | M.IsSymm ∧ ∀ D : Matrix (Fin n) (Fin n) ℝ,
    IsSignDiag D → (completeQCBlock M D).IsCopositive }

/-- Definitional equation for `completeQCSet`. -/
theorem completeQCSet_def (n : ℕ) :
    completeQCSet n = { M | M.IsSymm ∧ ∀ D : Matrix (Fin n) (Fin n) ℝ,
      IsSignDiag D → (completeQCBlock M D).IsCopositive } :=
  rfl

@[simp, grind =]
theorem mem_completeQCSet_iff {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    M ∈ completeQCSet n ↔ M.IsSymm ∧ ∀ D : Matrix (Fin n) (Fin n) ℝ,
      IsSignDiag D → (completeQCBlock M D).IsCopositive :=
  Iff.rfl

/-- Standard diagonal incremental QC set $\mathcal{M}_1^{\mathrm{inc}}$ for repeated ReLU. -/
def incQcSet1 (n : ℕ) : Set (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :=
  { M | ∃ T₁ : Matrix (Fin n) (Fin n) ℝ,
    Matrix.IsDiag T₁ ∧ T₁.PosSemidef ∧ M = Matrix.fromBlocks 0 T₁ T₁ (-(2 : ℝ) • T₁) }

/-- Definitional equation for `incQcSet1`. -/
theorem incQcSet1_def (n : ℕ) :
    incQcSet1 n = { M | ∃ T₁ : Matrix (Fin n) (Fin n) ℝ,
      Matrix.IsDiag T₁ ∧ T₁.PosSemidef ∧ M = Matrix.fromBlocks 0 T₁ T₁ (-(2 : ℝ) • T₁) } :=
  rfl

@[simp, grind =]
theorem mem_incQcSet1_iff {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    M ∈ incQcSet1 n ↔ ∃ T₁ : Matrix (Fin n) (Fin n) ℝ,
      Matrix.IsDiag T₁ ∧ T₁.PosSemidef ∧ M = Matrix.fromBlocks 0 T₁ T₁ (-(2 : ℝ) • T₁) :=
  Iff.rfl

/-- Sign-pair lifting matrix
$\begin{bmatrix} D_1 & -D_2 \\ \frac{1}{2}(I + D_1) & -\frac{1}{2}(I + D_2) \end{bmatrix}$
defining $M_{D_1 D_2}$. -/
noncomputable def completeIncQCLift {n : ℕ} (D₁ D₂ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks D₁ (-D₂) ((1 / 2 : ℝ) • (1 + D₁)) (-((1 / 2 : ℝ) • (1 + D₂)))

/-- Definitional equation for `completeIncQCLift`. -/
theorem completeIncQCLift_def {n : ℕ} (D₁ D₂ : Matrix (Fin n) (Fin n) ℝ) :
    completeIncQCLift D₁ D₂ =
      Matrix.fromBlocks D₁ (-D₂) ((1 / 2 : ℝ) • (1 + D₁)) (-((1 / 2 : ℝ) • (1 + D₂))) :=
  rfl

/-- Sign-pair congruence block $M_{D_1 D_2}$ defining $\mathcal{M}_c^{\mathrm{inc}}$. -/
noncomputable def completeIncQCBlock {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (D₁ D₂ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  (completeIncQCLift D₁ D₂)ᵀ * M * completeIncQCLift D₁ D₂

/-- Definitional equation for `completeIncQCBlock`. -/
theorem completeIncQCBlock_def {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (D₁ D₂ : Matrix (Fin n) (Fin n) ℝ) :
    completeIncQCBlock M D₁ D₂ = (completeIncQCLift D₁ D₂)ᵀ * M * completeIncQCLift D₁ D₂ :=
  rfl

theorem isSymm_completeIncQCBlock {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M.IsSymm) (D₁ D₂ : Matrix (Fin n) (Fin n) ℝ) :
    (completeIncQCBlock M D₁ D₂).IsSymm := by
  rw [completeIncQCBlock_def, Matrix.IsSymm, Matrix.mul_assoc, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hM, Matrix.mul_assoc]

/-- The complete set $\mathcal{M}_c^{\mathrm{inc}}$ of incremental QCs for repeated ReLU. -/
def completeIncQCSet (n : ℕ) : Set (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :=
  { M | M.IsSymm ∧ ∀ D₁ D₂ : Matrix (Fin n) (Fin n) ℝ,
    IsSignDiag D₁ → IsSignDiag D₂ → (completeIncQCBlock M D₁ D₂).IsCopositive }

/-- Definitional equation for `completeIncQCSet`. -/
theorem completeIncQCSet_def (n : ℕ) :
    completeIncQCSet n = { M | M.IsSymm ∧ ∀ D₁ D₂ : Matrix (Fin n) (Fin n) ℝ,
      IsSignDiag D₁ → IsSignDiag D₂ → (completeIncQCBlock M D₁ D₂).IsCopositive } :=
  rfl

@[simp, grind =]
theorem mem_completeIncQCSet_iff {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    M ∈ completeIncQCSet n ↔ M.IsSymm ∧ ∀ D₁ D₂ : Matrix (Fin n) (Fin n) ℝ,
      IsSignDiag D₁ → IsSignDiag D₂ → (completeIncQCBlock M D₁ D₂).IsCopositive :=
  Iff.rfl

/-- New doubly hyperdominant incremental QC set $\mathcal{M}_2^{\mathrm{inc}}$ for repeated ReLU. -/
def incQcSet2 (n : ℕ) : Set (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :=
  { M | ∃ T₂ S₂ : Matrix (Fin n) (Fin n) ℝ,
    T₂.IsSymm ∧ IsDoublyHyperdominant T₂ ∧ Matrix.IsDiag S₂ ∧
    (∀ i, S₂ i i = T₂ i i) ∧ (∀ i, ∑ k, T₂ i k = 0) ∧
    M = Matrix.fromBlocks T₂ 0 0 (S₂ - T₂) }

/-- Definitional equation for `incQcSet2`. -/
theorem incQcSet2_def (n : ℕ) :
    incQcSet2 n = { M | ∃ T₂ S₂ : Matrix (Fin n) (Fin n) ℝ,
      T₂.IsSymm ∧ IsDoublyHyperdominant T₂ ∧ Matrix.IsDiag S₂ ∧
      (∀ i, S₂ i i = T₂ i i) ∧ (∀ i, ∑ k, T₂ i k = 0) ∧
      M = Matrix.fromBlocks T₂ 0 0 (S₂ - T₂) } :=
  rfl

@[simp, grind =]
theorem mem_incQcSet2_iff {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    M ∈ incQcSet2 n ↔ ∃ T₂ S₂ : Matrix (Fin n) (Fin n) ℝ,
      T₂.IsSymm ∧ IsDoublyHyperdominant T₂ ∧ Matrix.IsDiag S₂ ∧
      (∀ i, S₂ i i = T₂ i i) ∧ (∀ i, ∑ k, T₂ i k = 0) ∧
      M = Matrix.fromBlocks T₂ 0 0 (S₂ - T₂) :=
  Iff.rfl

/-! ### Piecewise-Linear Slope and Householder Activations -/

/-- Scalar two-slope piecewise-linear activation $g_{\alpha\beta}(v) = \alpha v$ for $v < 0$ and
$\beta v$ for $v \ge 0$ (including ReLU for $(\alpha, \beta) = (0, 1)$ and leaky ReLU for
$0 < \alpha < 1, \beta = 1$). -/
noncomputable def pwlSlopeScalar (α β v : ℝ) : ℝ :=
  if v < 0 then α * v else β * v

/-- Definitional equation for `pwlSlopeScalar`. -/
theorem pwlSlopeScalar_def (α β v : ℝ) :
    pwlSlopeScalar α β v = if v < 0 then α * v else β * v :=
  rfl

theorem pwlSlopeScalar_eq_affine_relu (α β v : ℝ) :
    pwlSlopeScalar α β v = α * v + (β - α) * Real.relu v := by
  rw [pwlSlopeScalar_def, Real.relu_def]
  split_ifs with hv
  · rw [max_eq_left hv.le]
    ring
  · rw [max_eq_right (not_lt.mp hv)]
    ring

/-- Repeated two-slope piecewise-linear activation
$G_{\alpha\beta} : \mathbb{R}^n \to \mathbb{R}^n$. -/
noncomputable def pwlSlopeActivation (α β : ℝ) (n : ℕ) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ pwlSlopeScalar α β (v i)

/-- Definitional equation for `pwlSlopeActivation`. -/
theorem pwlSlopeActivation_def (α β : ℝ) (n : ℕ) :
    pwlSlopeActivation α β n = fun v i ↦ pwlSlopeScalar α β (v i) :=
  rfl

@[simp, grind =]
theorem pwlSlopeActivation_apply (α β : ℝ) (n : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    pwlSlopeActivation α β n v i = pwlSlopeScalar α β (v i) :=
  rfl

/-- Sign-indexed lifting matrix
$\begin{bmatrix} D \\ \alpha D + \frac{\beta - \alpha}{2}(I + D) \end{bmatrix}$
defining $\mathcal{M}_{\alpha\beta}$. -/
noncomputable def pwlSlopeLift (α β : ℝ) {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n) ℝ :=
  Matrix.fromRows D (α • D + ((β - α) / 2) • (1 + D))

/-- Definitional equation for `pwlSlopeLift`. -/
theorem pwlSlopeLift_def (α β : ℝ) {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    pwlSlopeLift α β D = Matrix.fromRows D (α • D + ((β - α) / 2) • (1 + D)) :=
  rfl

/-- Complete QC set $\mathcal{M}_{\alpha\beta}$ for the repeated piecewise-linear activation
$G_{\alpha\beta}$. -/
def pwlSlopeQCSet (α β : ℝ) (n : ℕ) : Set (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :=
  { M | M.IsSymm ∧ ∀ D : Matrix (Fin n) (Fin n) ℝ,
    IsSignDiag D → ((pwlSlopeLift α β D)ᵀ * M * pwlSlopeLift α β D).IsCopositive }

/-- Definitional equation for `pwlSlopeQCSet`. -/
theorem pwlSlopeQCSet_def (α β : ℝ) (n : ℕ) :
    pwlSlopeQCSet α β n = { M | M.IsSymm ∧ ∀ D : Matrix (Fin n) (Fin n) ℝ,
      IsSignDiag D → ((pwlSlopeLift α β D)ᵀ * M * pwlSlopeLift α β D).IsCopositive } :=
  rfl

@[simp, grind =]
theorem mem_pwlSlopeQCSet_iff {α β : ℝ} {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    M ∈ pwlSlopeQCSet α β n ↔ M.IsSymm ∧ ∀ D : Matrix (Fin n) (Fin n) ℝ,
      IsSignDiag D → ((pwlSlopeLift α β D)ᵀ * M * pwlSlopeLift α β D).IsCopositive :=
  Iff.rfl

/-- Single-group Householder activation $G_h : \mathbb{R}^n \to \mathbb{R}^n$ associated to a vector
$h \in \mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`), returning $v$ when $h^\top v \ge 0$ and
$(I - 2 h h^\top) v$ when $h^\top v < 0$. -/
noncomputable def householderActivation {n : ℕ} (h : EuclideanSpace ℝ (Fin n)) (v : Fin n → ℝ) :
    Fin n → ℝ :=
  if 0 ≤ h.ofLp ⬝ᵥ v then v else (1 - (2 : ℝ) • Matrix.vecMulVec h.ofLp h.ofLp) *ᵥ v

/-- Definitional equation for `householderActivation`. -/
theorem householderActivation_def {n : ℕ} (h : EuclideanSpace ℝ (Fin n)) :
    householderActivation h = fun v ↦
      if 0 ≤ h.ofLp ⬝ᵥ v then v else (1 - (2 : ℝ) • Matrix.vecMulVec h.ofLp h.ofLp) *ᵥ v :=
  rfl

@[simp, grind =]
theorem householderActivation_apply {n : ℕ} (h : EuclideanSpace ℝ (Fin n)) (v : Fin n → ℝ) :
    householderActivation h v =
      if 0 ≤ h.ofLp ⬝ᵥ v then v else (1 - (2 : ℝ) • Matrix.vecMulVec h.ofLp h.ofLp) *ᵥ v :=
  rfl

/-- On unit-norm vectors `‖h‖ = 1`, the active branch `I - 2 h hᵀ` of `householderActivation`
agrees with the canonical Householder reflection `Matrix.householder h`. -/
theorem householderActivation_eq_householder_mulVec_of_lt {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n)} (hh : ‖h‖ = 1) {v : Fin n → ℝ} (hv : h.ofLp ⬝ᵥ v < 0) :
    householderActivation h v = (Matrix.householder h) *ᵥ v := by
  have hne : h ≠ 0 := fun h0 ↦ by simp [h0] at hh
  rw [householderActivation_apply, ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr hv)),
    Matrix.householder_of_ne_zero hne, hh, one_pow, div_one, star_trivial]

/-- Sign-indexed lifting matrix $\begin{bmatrix} I \\ I + (d - 1) h h^\top \end{bmatrix}$
defining $\mathcal{M}_h$. -/
def householderLift {n : ℕ} (h : EuclideanSpace ℝ (Fin n)) (d : ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n) ℝ :=
  Matrix.fromRows 1 (1 + (d - 1) • Matrix.vecMulVec h.ofLp h.ofLp)

/-- Definitional equation for `householderLift`. -/
theorem householderLift_def {n : ℕ} (h : EuclideanSpace ℝ (Fin n)) (d : ℝ) :
    householderLift h d = Matrix.fromRows 1 (1 + (d - 1) • Matrix.vecMulVec h.ofLp h.ofLp) :=
  rfl

/-- Complete QC set $\mathcal{M}_h$ for the Householder activation $G_h$. -/
def householderQCSet {n : ℕ} (h : EuclideanSpace ℝ (Fin n)) :
    Set (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :=
  { M | M.IsSymm ∧ ∀ d : ℝ, d = 1 ∨ d = -1 →
    ((householderLift h d)ᵀ * M * householderLift h d).PosSemidef }

/-- Definitional equation for `householderQCSet`. -/
theorem householderQCSet_def {n : ℕ} (h : EuclideanSpace ℝ (Fin n)) :
    householderQCSet h = { M | M.IsSymm ∧ ∀ d : ℝ, d = 1 ∨ d = -1 →
      ((householderLift h d)ᵀ * M * householderLift h d).PosSemidef } :=
  rfl

@[simp, grind =]
theorem mem_householderQCSet_iff {n : ℕ} {h : EuclideanSpace ℝ (Fin n)}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    M ∈ householderQCSet h ↔ M.IsSymm ∧ ∀ d : ℝ, d = 1 ∨ d = -1 →
      ((householderLift h d)ᵀ * M * householderLift h d).PosSemidef :=
  Iff.rfl

end

end Papers.arxiv_2407_06888
